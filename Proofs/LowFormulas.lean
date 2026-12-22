import LowPoly
import IndependentSums
import LowExpansion

/-! The three identities in the appendix, before numerical estimation. -/
noncomputable section
open Real Set MeasureTheory
namespace Lp.Low
open Overlap (J)
variable {p : ℝ} {f g : ℝ → ℝ}

def L (p : ℝ) (n j : ℕ) := signed p j (n-j) (cut (n-1)) 0 / J p^(n-1)

theorem L_expectation (hp : 2 < p) {n j : ℕ} (hj : j ≤ n) :
    L p n j = ∫ e, cut (n-1) (-AllDim.U p j e) ∂AllDim.samples n := by
  have ht := Jpos hp
  have hc := AllDim.cut_grows (n-1) le_rfl
  have he := (AllDim.sample_integral hp hc.flip (fun _ => by unfold cut; positivity) hj 0).2
  simp only [AllDim.signed_flip hp hc,neg_zero] at he
  rw [L,← he,← integral_div]
  apply integral_congr_ae
  filter_upwards with e
  rw [AllDim.U_eq,zero_add,cut,cut,← div_pow,← neg_div]
  congr 1
  rcases le_total 0 (-AllDim.signedSum p j e) with h|h
  · rw [max_eq_left h,max_eq_left (div_nonneg h ht.le)]
  rw [max_eq_right h,zero_div,max_eq_right (div_nonpos_of_nonpos_of_nonneg h ht.le)]

def V3 (p : ℝ) := signed p 2 2 (fun x => |x|^3) 0 / J p^3

theorem signed_add (hp : 2 < p) (hf : Growth f) (hg : Growth g) (i j : ℕ) :
    signed p i j (f+g) = signed p i j f + signed p i j g := by
  induction i with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← move_neg hp (hf.add hg),ih,move_add hp (signed_growth hp hf _ _)
        (signed_growth hp hg _ _),move_neg hp hf,move_neg hp hg]
  | succ i ih =>
    rw [← move_pos,ih,move_add hp (signed_growth hp hf _ _) (signed_growth hp hg _ _),
      move_pos,move_pos]

set_option maxHeartbeats 2000000

namespace Sample
open AllDim
variable {n j k : ℕ}

/-- The moments of any coordinate in the product are the same as in
the one-variable calculation of the centered moments. -/
theorem coordinate_moment (hp : 2 < p) (i : Fin n) (k : ℕ) :
    (∫ e, R p (e i)^k ∂samples n) = m p k ∧
    (∫ e, (R p (e i)-1)^4 ∂samples n) = d p := by
  have h (g : ℝ → ℝ) (hg : Measurable g) :
      (∫ e, g (e i) ∂samples n) = ∫ t, g t ∂exponential := by
    have hm := measurePreserving_eval (fun _ : Fin n => exponential) i
    exact (integral_map hm.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans
      (congrArg (fun μ => ∫ t, g t ∂μ) hm.map_eq)
  exact ⟨(h (fun t => R p t ^ k) (by unfold R; fun_prop)).trans (R_moment hp k),
    (h (fun t => (R p t-1)^4) (by unfold R; fun_prop)).trans (d_moment hp)⟩

/-- Appendix, lines 1844–1848, on the original exponential product. -/
def Y (p : ℝ) (j : ℕ) (e : Fin n → ℝ) := U p j e - ((n:ℝ)-2*j)

theorem Y_moment (hp : 2 < p) (hj : j ≤ n) (k : ℕ) :
    (∫ e, Y p j e ^ k ∂samples n) = centralMoment p (n-j) j k := by
  unfold Y centralMoment
  rw [(U_power hp hj k ((n:ℝ)-2*j)).2,Nat.cast_sub hj,
    show (n:ℝ)-j-j = n-2*(j:ℝ) by ring]

theorem sample_mean (hp : 2 < p) (hj : j ≤ n) :
    (∫ e, U p j e ∂samples n) = (n:ℝ)-2*j := by
  let S := Finset.univ.filter (fun i : Fin n => i.val < j)
  have hS : S.card = j := by
    suffices S.card = (Finset.range j).card by simpa using this
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro a _ b _ h
      exact Fin.ext h
    · intro a ha
      have h := Finset.mem_range.mp ha
      exact ⟨⟨a,h.trans_le hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  have hi (i : Fin n) : (∫ e, R p (e i) ∂samples n) = 1 := by
    simpa only [pow_one,m_one hp] using (coordinate_moment hp i 1).1
  have ht (i : Fin n) : Integrable (fun e => R p (e i)) (samples n) := by
    by_contra h
    exact one_ne_zero ((hi i).symm.trans (integral_undef h))
  have hsum (s : Finset (Fin n)) :
      Integrable (fun e => ∑ i ∈ s, R p (e i)) (samples n) :=
    integrable_finset_sum _ fun i _ => ht i
  unfold U
  rw [integral_sub (hsum _) ((hsum S).const_mul 2),integral_const_mul,
    integral_finset_sum _ (fun i _ => ht i),integral_finset_sum _ (fun i _ => ht i)]
  simp only [hi,Finset.sum_const, nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_fin]
  rw [hS]

theorem Y_centered (hp : 2 < p) (hj : j ≤ n) :
    (∫ e, Y p j e ∂samples n) = 0 ∧
    (∫ e, Y p j e ^ 2 ∂samples n) = (n:ℝ)*v p ∧
    (∫ e, Y p j e ^ 3 ∂samples n) = ((n:ℝ)-2*j)*(m p 3-3*v p-1) ∧
    (∫ e, Y p j e ^ 4 ∂samples n) = (n:ℝ)*d p + 3*(n:ℝ)*((n:ℝ)-1)*v p^2 := by
  rw [Y_moment hp hj 2,Y_moment hp hj 3,Y_moment hp hj 4]
  refine ⟨?_,centered_n hp hj⟩
  have ht := (U_power hp hj 1 0).1
  simp only [sub_zero,pow_one] at ht
  unfold Y
  rw [integral_sub ht (integrable_const _),sample_mean hp hj]
  simp

/-- Expand U = s + Y before taking the three moments used below. -/
theorem U_poly (hp : 2 < p) (hj : j ≤ n) (u b w y z : ℝ) :
    (∫ e, poly u b w y z (U p j e) ∂samples n) =
      let s := (n:ℝ)-2*j
      poly u b w y z s + (w+3*y*s+6*z*s^2)*((n:ℝ)*v p) +
      (y+4*z*s)*(s*(m p 3-3*v p-1)) + z*((n:ℝ)*d p+3*n*((n:ℝ)-1)*v p^2) := by
  let s := (n:ℝ)-2*j
  let a := poly u b w y z s
  let b' := b+2*w*s+3*y*s^2+4*z*s^3
  let w' := w+3*y*s+6*z*s^2
  let y' := y+4*z*s
  have hi (k : ℕ) (r : ℝ) : Integrable (fun e => r*Y p j e^k) (samples n) :=
    (U_power hp hj k s).1.const_mul _
  have h₁ : Integrable (fun e => b'*Y p j e) (samples n) := by
    simpa only [pow_one] using hi 1 b'
  have h₂ : Integrable (fun e => a+b'*Y p j e) (samples n) := (integrable_const _).add h₁
  have h₃ : Integrable (fun e => a+b'*Y p j e+w'*Y p j e^2) (samples n) :=
    h₂.add (hi _ _)
  have h₄ : Integrable (fun e => a+b'*Y p j e+w'*Y p j e^2+y'*Y p j e^3) (samples n) :=
    h₃.add (hi _ _)
  obtain ⟨e₁,e₂,e₃,e₄⟩ := Y_centered hp hj
  calc
    _ = ∫ e, a+b'*Y p j e+w'*Y p j e^2+y'*Y p j e^3+z*Y p j e^4 ∂samples n := by
      apply integral_congr_ae
      filter_upwards with e
      dsimp only [a,b',w',y',Y,s,poly]
      ring
    _ = _ := by
      rw [integral_add h₄ (hi _ _),integral_add h₃ (hi _ _),integral_add h₂ (hi _ _),
        integral_add (integrable_const _) h₁]
      simp [integral_const_mul,e₁,e₂,e₃,e₄,measureReal_def,a,w',y',s]

theorem moment2 (hp : 2 < p) (hj : j ≤ n) :
    (∫ e, U p j e ^ 2 ∂samples n) = ((n:ℝ)-2*j)^2 + (n:ℝ)*v p := by
  simpa [poly] using U_poly hp hj 0 0 1 0 0

theorem moment3 (hp : 2 < p) (hj : j ≤ n) :
    (∫ e, U p j e ^ 3 ∂samples n) =
      let s := (n:ℝ)-2*j
      s^3 + 3*s*((n:ℝ)*v p) + s*(m p 3-3*v p-1) := by
  simpa [poly] using U_poly hp hj 0 0 0 1 0

theorem moment4 (hp : 2 < p) (hj : j ≤ n) :
    (∫ e, U p j e ^ 4 ∂samples n) =
      let s := (n:ℝ)-2*j
      s^4 + 6*s^2*((n:ℝ)*v p) + (4*s)*(s*(m p 3-3*v p-1)) +
        ((n:ℝ)*d p+3*n*((n:ℝ)-1)*v p^2) := by
  simpa [poly] using U_poly hp hj 0 0 0 0 1

/-- The reflected positive part is precisely the original L. -/
theorem U_complement (hp : 2 < p) (hj : j ≤ n) :
    (∫ e, cut (n-1) (U p (n-j) e) ∂samples n) = L p n j := by
  rw [L_expectation hp hj,
    U_reflected_integral p n j (AllDim.cut_grows (n-1) le_rfl).cont.measurable]

theorem L_zero (hp : 2 < p) (hn : 2 ≤ n) : L p n 0 = 0 := by
  rw [L,negative_zero hp (by omega) (n-0) 0 le_rfl,zero_div]

/-- Pairing j with n-j in the binomial identity. -/
theorem U_paired (hp : 2 < p) (hj : j ≤ n) (hn : 2 ≤ n) :
    (∫ e, cut (n-1) (U p j e) ∂samples n) +
       (-1:ℝ)^n*(∫ e, cut (n-1) (U p (n-j) e) ∂samples n) =
    (∫ e, U p j e ^ (n-1) ∂samples n) + 2*(-1:ℝ)^n*L p n j := by
  have he := AllDim.pair_reflected hp (show n-1 ≠ 0 by omega) (n-j) j
  rw [show n-1+1 = n by omega] at he
  rw [U_complement hp hj, U_raw_moment hp hj, normalized_cut hp _ hj, L,
    ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, he]

theorem U_abs_moment (hp : 2 < p) (hj : j ≤ n) (k : ℕ) :
    (∫ e, |U p j e|^k ∂samples n) =
      signed p (n-j) j (fun x => |x|^k) 0 / (J p)^k := by
  have hf : AllDim.Growth k (fun x => |x|^k) := by
    refine ⟨by fun_prop,1,zero_le_one,fun t => ?_⟩
    rw [Real.norm_of_nonneg (by positivity),one_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) _
  have he := (sample_integral hp hf (fun _ => by positivity) hj 0).2
  rw [← he,← integral_div]
  apply integral_congr_ae
  filter_upwards with e
  rw [U_eq,abs_div,abs_of_pos (Jpos hp),div_pow,zero_add]

theorem U_middle (hp : 2 < p) (hj : n-j = j) (hk : k ≠ 0) :
    (∫ e, cut k (U p j e) ∂samples n) = (∫ e, |U p j e|^k ∂samples n) / 2 := by
  have h : j ≤ n := by omega
  rw [normalized_cut hp k h, U_abs_moment hp h, hj, AllDim.middle hp hk]
  ring

theorem V3_expectation (hp : 2 < p) :
    V3 p = ∫ e, |U p 2 e|^3 ∂samples 4 :=
  (U_abs_moment hp (show 2 ≤ (4:ℕ) by decide) 3).symm

theorem U_middle_four (hp : 2 < p) :
    (∫ e, cut 3 (U p 2 e) ∂samples 4) = V3 p / 2 := by
  rw [U_middle hp (by decide) (by decide),← V3_expectation hp]

end Sample
open Sample

theorem V3_eq (hp : 2 < p) : V3 p = 2 * signed p 2 2 (cut 3) 0 / J p^3 := by
  rw [V3,AllDim.middle hp (by decide : (3:ℕ) ≠ 0)]
  ring

theorem paired_term (hp : 2 < p) {k : ℕ} (hk : k ≠ 0) (i j : ℕ) :
    signed p i j (cut k) 0 = signed p i j (fun x => x^k) 0 +
       (-1:ℝ)^(k+1)*signed p j i (cut k) 0 := by
  linarith only [AllDim.pair_reflected hp hk i j]

theorem F3 (hp : 2 < p) : F p 2 = 6*(2-m p 2+L p 3 1) := by
  have h0 := U_paired hp (n:=3) (j:=0) (by decide) (by decide)
  have h1 := U_paired hp (n:=3) (j:=1) (by decide) (by decide)
  rw [show (3:ℕ)-1 = 2 by decide, moment2 hp (by decide),L_zero hp (by decide)] at h0
  rw [show (3:ℕ)-1 = 2 by decide, moment2 hp (by decide)] at h1
  rw [AllDim.binomial_expectation hp (by decide)]
  norm_num [Finset.sum_range_succ,Nat.choose,v] at h0 h1 ⊢
  linarith only [h0,h1]

theorem F4 (hp : 2 < p) :
    F p 3 = 36*(1-v p)-4*m p 3+3*V3 p-8*L p 4 1 := by
  have h0 := U_paired hp (n:=4) (j:=0) (by decide) (by decide)
  have h1 := U_paired hp (n:=4) (j:=1) (by decide) (by decide)
  rw [show (4:ℕ)-1 = 3 by decide, moment3 hp (by decide),L_zero hp (by decide)] at h0
  rw [show (4:ℕ)-1 = 3 by decide, moment3 hp (by decide)] at h1
  rw [AllDim.binomial_expectation hp (by decide)]
  norm_num [Finset.sum_range_succ,Nat.choose] at h0 h1 ⊢
  rw [U_middle_four hp]
  linarith only [h0,h1]

theorem F5 (hp : 2 < p) :
    F p 4 = 360+360*(v p)^2-160*m p 3+30*m p 4+10*L p 5 1-20*L p 5 2 := by
  have h0 := U_paired hp (n:=5) (j:=0) (by decide) (by decide)
  have h1 := U_paired hp (n:=5) (j:=1) (by decide) (by decide)
  have h2 := U_paired hp (n:=5) (j:=2) (by decide) (by decide)
  rw [show (5:ℕ)-1 = 4 by decide, moment4 hp (by decide),L_zero hp (by decide)] at h0
  rw [show (5:ℕ)-1 = 4 by decide, moment4 hp (by decide)] at h1
  rw [show (5:ℕ)-1 = 4 by decide, moment4 hp (by decide)] at h2
  rw [AllDim.binomial_expectation hp (by decide)]
  norm_num [Finset.sum_range_succ,Nat.choose,d] at h0 h1 h2 ⊢
  linarith only [h0,h1,h2]

end Lp.Low
end
#print axioms Lp.Low.F3
#print axioms Lp.Low.F4
#print axioms Lp.Low.F5
