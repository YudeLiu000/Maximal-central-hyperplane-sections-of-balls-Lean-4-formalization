import Mathlib.Data.Fin.Rev
import ExponentialRadii
import LowConvolution

/-! Independent copies and the normalized signed sum, initial lines 1829–1842. -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Low.AllDim
open Overlap (J)
variable {p : ℝ} {n j : ℕ}

abbrev samples (n : ℕ) := Measure.pi (fun _ : Fin n => exponential)

def signedSum (p : ℝ) (j : ℕ) (e : Fin n → ℝ) :=
  ∑ i, (if i.val < j then (-1:ℝ) else 1) * (e i)^(1/p)

def U (p : ℝ) (j : ℕ) (e : Fin n → ℝ) :=
  ∑ i, R p (e i) - 2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j), R p (e i))

theorem U_eq (p : ℝ) (j : ℕ) (e : Fin n → ℝ) :
    U p j e = signedSum p j e / J p := by
  rw [U,signedSum,Finset.sum_filter,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold R
  split <;> ring

theorem signedSum_step (p : ℝ) (j : ℕ) (t : ℝ) (e : Fin n → ℝ) :
    signedSum p j (Fin.cons t e) =
      (if 0 < j then (-1:ℝ) else 1)*t^(1/p) + signedSum p (j-1) e := by
  rw [signedSum,Fin.sum_univ_succ,signedSum]
  simp only [Fin.val_zero,Fin.cons_zero,Fin.cons_succ,Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [show i.val+1 < j ↔ i.val < j-1 by omega]

theorem sample_integral (hp : 2 < p) {k : ℕ} {f : ℝ → ℝ} (hc : Growth k f) (hf₀ : ∀ y, 0 ≤ f y)
    (hj : j ≤ n) (x : ℝ) :
    Integrable (fun e => f (x + signedSum p j e)) (samples n) ∧
    (∫ e, f (x + signedSum p j e) ∂samples n) = signed p (n-j) j (f) x := by
  have hf₁ := hc.cont
  induction n generalizing j x with
  | zero =>
    have hj' : j = 0 := by omega
    subst j
    simp [signedSum,signed]
  | succ n ih =>
    let a : ℝ := if 0 < j then -1 else 1
    let T := fun t : ℝ => x+a*t^(1/p)
    let h := fun e : Fin (n+1) → ℝ => f (x+signedSum p j e)
    let F := fun z : ℝ × (Fin n → ℝ) => f (T z.1 + signedSum p (j-1) z.2)
    let μ := fun _ : Fin (n+1) => exponential
    let M := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have hm : MeasurePreserving M (exponential.prod (samples n)) (samples (n+1)) :=
      (measurePreserving_piFinSuccAbove μ 0).symm
    have he : h ∘ M = F := by
      funext z
      simp only [M,Function.comp_apply,MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_zero,Fin.zero_succAbove,cast_eq,
        h,signedSum_step,F,T,a,add_assoc]
    have hi (t : ℝ) := ih (j := j-1) (by omega) (T t)
    have hpos : Integrable F (exponential.prod (samples n)) := by
      have hf : Measurable F := by unfold F T signedSum; fun_prop
      apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
      refine ⟨Eventually.of_forall fun t => (hi t).1,?_⟩
      have hv := (signed_growth hp hc (n-(j-1)) (j-1)).int hp a x
      rw [← exp_power_map hp] at hv
      have hvm := (integrable_map_measure hv.aestronglyMeasurable
        (by fun_prop : AEMeasurable (fun t : ℝ => t^(1/p)) exponential)).mp hv
      apply hvm.congr
      filter_upwards with t
      change signed p (n-(j-1)) (j-1) (f) (T t) = _
      rw [← (hi t).2]
      apply integral_congr_ae
      filter_upwards with e
      exact (Real.norm_of_nonneg (hf₀ _)).symm
    constructor
    · apply (hm.integrable_comp_emb M.measurableEmbedding (g := h)).mp
      rwa [he]
    refine (hm.integral_comp' h).symm.trans ?_
    change (∫ z, (h ∘ M) z ∂(exponential.prod (samples n))) = _
    rw [he,integral_prod _ hpos]
    have e : signed p (n+1-j) j (f) =
        move p a (signed p (n-(j-1)) (j-1) (f)) := by
      cases j with
      | zero =>
        simp only [a,lt_self_iff_false,if_false,Nat.sub_zero,Nat.zero_sub,move_pos]
      | succ j =>
        simp only [a,Nat.succ_pos,if_true,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
        rw [move_neg hp hc]
    rw [e,move,exponential_radii hp]
    exact integral_congr_ae (Eventually.of_forall fun t => (hi t).2)

theorem normalized_cut (hp : 2 < p) (k : ℕ) (hj : j ≤ n) :
    (∫ e, cut k (U p j e) ∂samples n) = signed p (n-j) j (cut k) 0 / (J p)^k := by
  have hjp := Jpos hp
  rw [← (sample_integral hp (cut_grows k le_rfl) (fun _ => by unfold cut; positivity) hj 0).2,← integral_div]
  apply integral_congr_ae
  filter_upwards with e
  rw [U_eq,zero_add,cut,cut,← div_pow]
  congr 1
  rcases le_total 0 (signedSum p j e) with h|h
  · rw [max_eq_left h,max_eq_left (div_nonneg h hjp.le)]
  rw [max_eq_right h,zero_div,max_eq_right (div_nonpos_of_nonpos_of_nonneg h hjp.le)]

theorem binomial_expectation (hp : 2 < p) (hj : 1 ≤ j) :
    F p j = ∑ i ∈ Finset.range (j+2),
      (-1:ℝ)^i * ((j+1).choose i:ℝ) * (∫ e, cut j (U p i e) ∂samples (j+1)) := by
  rw [F_binomial hp hj]
  apply Finset.sum_congr rfl
  intro i hi
  rw [normalized_cut hp j (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

/-- Reversing the coordinates preserves the product of the exponential laws. -/
def reversal (n : ℕ) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm

theorem reversal_preserves (n : ℕ) :
    MeasurePreserving (reversal n) (samples n) (samples n) :=
  measurePreserving_piCongrLeft (fun _ : Fin n => exponential) Fin.revPerm

theorem U_reversed (p : ℝ) (j : ℕ) (e : Fin n → ℝ) :
    U p (n-j) (reversal n e) = -U p j e := by
  rw [U_eq,U_eq,← neg_div]
  congr 1
  rw [signedSum,signedSum,← Finset.sum_neg_distrib]
  refine (Fintype.sum_equiv (Fin.revPerm (n:=n)) _ _ ?_).symm
  intro i
  have hi : reversal n e (Fin.revPerm i) = e i := by
    rw [reversal,MeasurableEquiv.piCongrLeft_apply_apply]
  rw [hi, Fin.revPerm_apply, Fin.val_rev]
  split_ifs <;> first | omega | ring

theorem U_measurable (p : ℝ) (n j : ℕ) : Measurable (U (n:=n) p j) := by
  rw [show U (n:=n) p j = (fun e => signedSum p j e / J p) from funext (U_eq p j)]
  unfold signedSum
  fun_prop

/-- The equality in distribution used to pair complementary indices. -/
theorem U_reflection (p : ℝ) (n j : ℕ) :
    (samples n).map (U p (n-j)) = (samples n).map (fun e => -U p j e) := by
  calc
    _ = ((samples n).map (reversal n)).map (U p (n-j)) := by
      rw [(reversal_preserves n).map_eq]
    _ = _ := by
      rw [Measure.map_map (U_measurable p n _) (reversal n).measurable]
      exact congrArg (fun f => (samples n).map f) (funext (U_reversed p j))

theorem U_reflected_integral (p : ℝ) (n j : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ e, f (U p (n-j) e) ∂samples n) = ∫ e, f (-U p j e) ∂samples n := by
  rw [← integral_map (U_measurable p n _).aemeasurable hf.aestronglyMeasurable,
    U_reflection, integral_map (U_measurable p n j).neg.aemeasurable hf.aestronglyMeasurable]

/-- The centered third moment involves a signed test function. Integrate
f + |f| and |f| separately to reduce to the nonnegative case. -/
theorem sample_signed (hp : 2 < p) {k : ℕ} {f : ℝ → ℝ} (hf : Growth k f)
    (hj : j ≤ n) (x : ℝ) :
    Integrable (fun e => f (x + signedSum p j e)) (samples n) ∧
    (∫ e, f (x + signedSum p j e) ∂samples n) = signed p (n-j) j f x := by
  let g := fun t => |f t|
  have hg : Growth k g := by
    obtain ⟨C,hC,h⟩ := hf.bound
    exact ⟨hf.cont.abs,C,hC,fun t => by simpa [g,Real.norm_eq_abs] using h t⟩
  obtain ⟨i₁,h₁⟩ := sample_integral hp (hf.add hg)
    (fun t => by change 0 ≤ f t + |f t|; linarith [neg_le_abs (f t)]) hj x
  obtain ⟨i₂,h₂⟩ := sample_integral hp hg (fun t => abs_nonneg _) hj x
  have hi := i₁.sub i₂
  have he := integral_sub i₁ i₂
  rw [h₁,h₂,signed_add hp hf hg] at he
  change Integrable (fun e => f (x + signedSum p j e) + g (x + signedSum p j e) - g (x + signedSum p j e)) (samples n) at hi
  simp only [Pi.add_apply,add_sub_cancel_right] at hi he
  exact ⟨hi,he⟩

theorem power_growth (k : ℕ) : Growth k (fun x => x^k) := by
  refine ⟨by fun_prop,1,le_of_lt one_pos,fun x => ?_⟩
  rw [Real.norm_eq_abs,abs_pow,one_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) _

/-- The moment on the original sample space, with arbitrary centering. -/
theorem U_power (hp : 2 < p) (hj : j ≤ n) (k : ℕ) (s : ℝ) :
    Integrable (fun e => (U p j e - s)^k) (samples n) ∧
    (∫ e, (U p j e - s)^k ∂samples n) =
      signed p (n-j) j (fun t => (t-s*J p)^k) 0 / (J p)^k := by
  have hh : Growth k (fun t => (t-s*J p)^k) := by
    obtain ⟨C,hC,h⟩ := (power_growth k).translate (-1)
    refine ⟨by fun_prop,C*(1+|s*J p|)^k,by positivity,fun x => ?_⟩
    rw [mul_right_comm C]
    simpa only [neg_one_mul,← sub_eq_add_neg] using h x (s*J p)
  obtain ⟨hi,he⟩ := sample_signed hp hh hj 0
  have hJ := Jpos hp
  have hw : (fun e : Fin n → ℝ => (U p j e - s)^k) =
      fun e => (0 + signedSum p j e - s*J p)^k / (J p)^k := by
    funext e
    rw [U_eq,zero_add,← div_pow,sub_div,mul_div_cancel_right₀ _ hJ.ne']
  rw [hw,integral_div,he]
  exact ⟨hi.div_const _,rfl⟩

theorem U_raw_moment (hp : 2 < p) (hj : j ≤ n) (k : ℕ) :
    (∫ e, (U p j e)^k ∂samples n) = signed p (n-j) j (fun t => t^k) 0 / (J p)^k := by
  simpa only [zero_mul,sub_zero] using (U_power hp hj k 0).2
end Lp.Low.AllDim
end
#print axioms Lp.Low.AllDim.binomial_expectation
