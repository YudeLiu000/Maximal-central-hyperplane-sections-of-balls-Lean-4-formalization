import NormalSlice
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A positive Gaussian approximation for the two background references
at 0 < p < 2. These auxiliary proofs do not enter the classification. -/
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Lp.Cited

inductive Mix : (ℝ → ℝ) → Prop
  | base (r : ℝ) (hr : 0 ≤ r) : Mix (fun x => exp (-r*x^2))
  | add {f g : ℝ → ℝ} (hf : Mix f) (hg : Mix g) : Mix (fun x => f x+g x)
  | scale (c : ℝ) (hc : 0 ≤ c) {f : ℝ → ℝ} (hf : Mix f) : Mix (fun x => c*f x)
  | lim (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) (C : ℝ)
      (hg : ∀ n, Mix (g n)) (hb : ∀ n x, ‖g n x‖ ≤ C)
      (ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) : Mix f

namespace Mix
variable {f g : ℝ → ℝ}

theorem regular (hf : Mix f) : Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  induction hf with
  | base r hr =>
    refine ⟨by fun_prop,1,fun x => ?_⟩
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (sq_nonneg _)
  | add _ _ ih ig =>
    obtain ⟨hm,B,hB⟩ := ih
    obtain ⟨hn,C,hC⟩ := ig
    exact ⟨hm.add hn,B+C,fun x => (norm_add_le _ _).trans (add_le_add (hB x) (hC x))⟩
  | scale c _ _ ih =>
    obtain ⟨hm,B,hB⟩ := ih
    exact ⟨measurable_const.mul hm,‖c‖*B,fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)⟩
  | lim f g C _ hb ht ih =>
    exact ⟨measurable_of_tendsto_metrizable (fun n => (ih n).1)
      (tendsto_pi_nhds.mpr ht),C,fun x => le_of_tendsto (ht x).norm
      (Eventually.of_forall fun n => hb n x)⟩

theorem mul_base (hf : Mix f) (s : ℝ) (hs : 0 ≤ s) :
    Mix (fun x => f x * exp (-s*x^2)) := by
  induction hf with
  | base r hr =>
    convert base (r+s) (add_nonneg hr hs) using 1
    ext x
    rw [← exp_add]
    congr 1
    ring
  | add _ _ ih ig => simpa only [add_mul] using ih.add ig
  | scale c hc _ ih => simpa only [mul_assoc] using scale c hc ih
  | lim f g C _ hb ht ih =>
    refine lim _ _ C ih (fun n x => ?_) (fun x => (ht x).mul_const _)
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact (mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sq_nonneg _)))).trans (hb n x)

theorem mul (hf : Mix f) (hg : Mix g) : Mix (fun x => f x * g x) := by
  induction hg with
  | base s hs => exact hf.mul_base s hs
  | add _ _ ih ig => simpa only [mul_add] using ih.add ig
  | scale c hc _ ih => simpa only [mul_left_comm c] using scale c hc ih
  | lim g h C _ hb ht ih =>
    obtain ⟨B,hB⟩ := hf.regular.2
    refine lim _ _ (B*C) ih (fun n x => ?_) (fun x => (ht x).const_mul _)
    rw [norm_mul]
    exact mul_le_mul (hB x) (hb n x) (norm_nonneg _) ((norm_nonneg _).trans (hB x))

theorem const (c : ℝ) (hc : 0 ≤ c) : Mix (fun _ => c) := by
  simpa using scale c hc (base 0 le_rfl)

theorem pow (hf : Mix f) (n : ℕ) : Mix (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using const 1 zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem exp_of (hf : Mix f) (hn : ∀ x, 0 ≤ f x) : Mix (fun x => exp (f x)) := by
  obtain ⟨B,hB⟩ := hf.regular.2
  refine lim _ (fun n x => ∑ i ∈ Finset.range n, f x^i / (i.factorial:ℝ)) (exp B) ?_ ?_ ?_
  · intro n
    induction n with
    | zero => simpa using const 0 le_rfl
    | succ n ih =>
      simp only [Finset.sum_range_succ,div_eq_inv_mul] at ih ⊢
      exact ih.add (scale _ (by positivity) (hf.pow _))
  · intro n x
    have := hn x
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    exact (Real.sum_le_exp_of_nonneg this _).trans
      (exp_le_exp.mpr ((le_abs_self _).trans (hB x)))
  rw [Real.exp_eq_exp_ℝ]
  exact fun x => (NormedSpace.expSeries_div_hasSum_exp ℝ (f x)).tendsto_sum_nat

end Mix

namespace Fractional
variable {r y : ℝ}

/-- The partial sums approximate 1 - (1-y)^r with nonnegative coefficients. -/
def P (r : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, y => P r n y + (r*(1-P r n 1)/((n:ℝ)+1))*y^(n+1)

theorem P_bound (hr : r ∈ Ioc (0:ℝ) 1) (n : ℕ) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ P r n y ∧ P r n y ≤ P r n 1 ∧ P r n 1 ≤ 1 := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have hq : 0 ≤ 1-P r n 1 := sub_nonneg.mpr ih.2.2
    have hr₀ := hr.1
    have hc : 0 ≤ r*(1-P r n 1)/((n:ℝ)+1) := by positivity
    rw [P,P,one_pow,mul_one]
    refine ⟨add_nonneg ih.1 (mul_nonneg hc (pow_nonneg hy.1 _)),
      add_le_add ih.2.1 (mul_le_of_le_one_right hc (pow_le_one₀ hy.1 hy.2)),?_⟩
    exact add_le_of_le_sub_left (by
      rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+1),mul_comm _ ((n:ℝ)+1)]
      exact mul_le_mul_of_nonneg_right (by linarith [hr.2,Nat.cast_nonneg (α := ℝ) n]) hq)

theorem P_mix (hr : r ∈ Ioc (0:ℝ) 1) {g : ℝ → ℝ} (hg : Mix g) (n : ℕ) :
    Mix (fun x => P r n (g x)) := by
  induction n with
  | zero => exact Mix.const 0 le_rfl
  | succ n ih =>
    have hc := (P_bound hr n (right_mem_Icc.mpr zero_le_one)).2.2
    exact ih.add (Mix.scale _ (div_nonneg (mul_nonneg hr.1.le (sub_nonneg.mpr hc))
      (by positivity)) (hg.pow (n+1)))

theorem P_zero (r : ℝ) (n : ℕ) : P r n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [P,ih]

theorem P_deriv (r : ℝ) (n : ℕ) (hy : y < 1) :
    HasDerivAt (P r n) ((r*(1-P r n y)-r*(1-P r n 1)*y^n)/(1-y)) y := by
  have h : 0 < 1-y := sub_pos.mpr hy
  induction n with
  | zero =>
    simpa [P,show P r 0 = fun _ => 0 from rfl] using (hasDerivAt_const y (0:ℝ))
  | succ n ih =>
    have hd := ih.add (((hasDerivAt_id' y).pow (n+1)).const_mul
      (r*(1-P r n 1)/((n:ℝ)+1)))
    apply hd.congr_deriv
    simp only [P,one_pow,Nat.cast_succ, Nat.add_sub_cancel,mul_one]
    field_simp
    ring

def H (r : ℝ) (n : ℕ) (y : ℝ) := (1-P r n y)/(1-y)^r

theorem H_deriv (r : ℝ) (n : ℕ) (hy : y < 1) :
    HasDerivAt (H r n)
      (r*(1-P r n 1)*y^n / ((1-y)*(1-y)^r)) y := by
  have h : 0 < 1-y := sub_pos.mpr hy
  have hd := ((P_deriv r n hy).const_sub 1).div
    (((hasDerivAt_id' y).const_sub 1).rpow_const (p := r) (Or.inl h.ne'))
    (ne_of_gt (Real.rpow_pos_of_pos h _))
  apply hd.congr_deriv
  rw [Real.rpow_sub h,Real.rpow_one]
  field_simp
  ring

theorem P_limit (hr : r ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => P r n y) atTop (𝓝 (1-(1-y)^r)) := by
  have h : 0 < 1-y := sub_pos.mpr hy.2
  have hd : 0 < (1-y)*(1-y)^r := by positivity
  have hlim : Tendsto (fun n => (H r n y - 1)/y) atTop (𝓝 0) := by
    have hb (n : ℕ) : 0 ≤ (H r n y - 1)/y ∧
        (H r n y - 1)/y ≤ r*y^n / ((1-y)*(1-y)^r) := by
      obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (H r n)
        (fun t => r*(1-P r n 1)*t^n / ((1-t)*(1-t)^r)) hy.1
        (fun _ hu => (H_deriv r n (hu.2.trans_lt hy.2)).continuousAt.continuousWithinAt)
        (fun _ hu => H_deriv r n (hu.2.trans hy.2))
      rw [show H r n 0 = 1 by simp [H,P_zero],sub_zero] at he
      rw [← he]
      have hr₀ := hr.1
      have hy₀ := hy.1
      have ht₀ := ht.1
      have ht₁ : 0 < 1-t := by linarith [ht.2]
      have hP := P_bound hr n (right_mem_Icc.mpr zero_le_one)
      have hP₀ : 0 ≤ 1-P r n 1 := sub_nonneg.mpr hP.2.2
      refine ⟨by positivity,div_le_div₀ (by positivity) ?_ hd ?_⟩
      · exact mul_le_mul (mul_le_of_le_one_right hr₀.le (by linarith [hP.1]))
          (pow_le_pow_left₀ ht₀.le ht.2.le _) (by positivity) hr₀.le
      · have ht' : 1-y ≤ 1-t := by linarith [ht.2]
        exact mul_le_mul ht' (Real.rpow_le_rpow h.le ht' hr₀.le) (by positivity) ht₁.le
    have h₀ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hy.1.le hy.2).const_mul r).div_const
      ((1-y)*(1-y)^r)
    rw [mul_zero,zero_div] at h₀
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀
      (fun n => (hb n).1) (fun n => (hb n).2)
  have ht := ((hlim.mul_const y).add_const 1).mul_const ((1-y)^r)
  have ht' := tendsto_const_nhds (x := (1:ℝ)) |>.sub ht
  simpa only [div_mul_cancel₀ _ hy.1.ne',sub_add_cancel,H,div_mul_cancel₀ _
    (Real.rpow_pos_of_pos h r).ne',sub_sub_cancel,zero_mul,zero_add,one_mul] using ht'

theorem outer_mix (hr : r ∈ Ioc (0:ℝ) 1) {g : ℝ → ℝ} (hg : Mix g)
    (hb : ∀ x, g x ∈ Ioo (0:ℝ) 1) (C : ℝ) (hC : 0 ≤ C) :
    Mix (fun x => exp (-C*(1-g x)^r)) := by
  have hP := Mix.lim (fun x => 1-(1-g x)^r) _ 1 (fun n => P_mix hr hg n)
    (fun n x => by
      obtain ⟨h₁,h₂,h₃⟩ := P_bound hr n (Ioo_subset_Icc_self (hb x))
      rw [Real.norm_of_nonneg h₁]
      exact h₂.trans h₃) (fun x => P_limit hr (hb x))
  have ht := (Mix.scale C hC hP).exp_of (fun x => mul_nonneg hC (sub_nonneg.mpr
    (Real.rpow_le_one (sub_nonneg.mpr (hb x).2.le) (sub_le_self _ (hb x).1.le) hr.1.le)))
  convert Mix.scale (exp (-C)) (exp_pos _).le ht using 1
  ext x
  rw [← exp_add]
  congr 1
  ring
end Fractional
end Lp.Cited
end

noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Lp.Cited.Fractional

def h (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem h_pos (n : ℕ) : 0 < h n := by unfold h; positivity
theorem h_lim : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem quotient {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => (1-exp (-(h n*s)))/h n) atTop (𝓝 s) := by
  have hd := (tendsto_const_nhds (x := s)).div ((h_lim.mul_const s).const_add 1)
    (by simp)
  rw [zero_mul,add_zero,div_one] at hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hd tendsto_const_nhds
  · intro n
    have hn := h_pos n
    change s/(1+h n*s) ≤ (1-exp (-(h n*s)))/h n
    rw [div_le_div_iff₀ (by positivity : 0 < 1+h n*s) hn,Real.exp_neg]
    have he := Real.add_one_le_exp (h n*s)
    have hm := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (exp_pos (h n * s)).le)
    rw [inv_mul_cancel₀ (exp_pos _).ne'] at hm
    linarith only [hm]
  intro n
  rw [div_le_iff₀ (h_pos n)]
  linarith only [Real.add_one_le_exp (-(h n*s))]

theorem offset {r d : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (hd : 0 < d) :
    Mix (fun x => exp (-((x^2+d)^r))) := by
  let g := fun n x => exp (-(h n*(x^2+d)))
  have hg (n : ℕ) : Mix (g n) := by
    convert Mix.scale (exp (-(h n*d))) (exp_pos _).le (Mix.base (h n) (h_pos n).le) using 1
    ext x
    rw [← exp_add]
    unfold g
    congr 1
    ring
  have hb (n : ℕ) (x : ℝ) : g n x ∈ Ioo (0:ℝ) 1 := by
    exact ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (h_pos n) (by positivity)))⟩
  refine Mix.lim _ (fun n x => exp (-((h n)⁻¹ ^ r)*(1-g n x)^r)) 1
    (fun n => outer_mix hr (hg n) (hb n) _ (Real.rpow_nonneg (inv_nonneg.mpr (h_pos n).le) _))
    (fun n x => ?_) (fun x => ?_)
  · rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Real.rpow_nonneg (inv_nonneg.mpr (h_pos n).le) _))
      (Real.rpow_nonneg (sub_nonneg.mpr (hb n x).2.le) _)
  have hs : 0 < x^2+d := by positivity
  refine ((Tendsto.rpow_const (quotient hs) (p := r) (Or.inl hs.ne')).neg.rexp).congr
    (fun n => ?_)
  dsimp only
  rw [Real.div_rpow (sub_nonneg.mpr (hb n x).2.le) (h_pos n).le,div_eq_inv_mul,
    Real.inv_rpow (h_pos n).le,neg_mul]

theorem kernel {p : ℝ} (hp : 0 < p) (hp' : p ≤ 2) :
    Mix (fun x => exp (-|x|^p)) := by
  have hr : p/2 ∈ Ioc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  refine Mix.lim _ _ 1 (fun n => offset hr (h_pos n)) (fun n x => ?_) (fun x => ?_)
  · rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
    exact neg_nonpos.mpr (Real.rpow_nonneg (add_nonneg (sq_nonneg _) (h_pos n).le) _)
  have he := ((h_lim.const_add (x^2)).rpow_const (p := p/2) (Or.inr hr.1.le)).neg.rexp
  rw [add_zero,show (x^2)^(p/2) = |x|^p by
    rw [← sq_abs,← Real.rpow_two,← Real.rpow_mul (abs_nonneg _),show 2*(p/2)=p by ring]] at he
  exact he
end Lp.Cited.Fractional
end
#print axioms Lp.Cited.Fractional.kernel
