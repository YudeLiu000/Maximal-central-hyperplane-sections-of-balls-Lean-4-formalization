import CurvKernel
import Mathlib.MeasureTheory.Integral.Gamma

/-! ### Differentiation of the symmetric two-dimensional integral -/
open Real Set MeasureTheory Filter Topology
noncomputable section
namespace Lp.Curv

abbrev posVol : Measure ℝ := volume.restrict (Ioi 0)
def quad : Measure (ℝ × ℝ) := posVol.prod posVol

theorem quad_ae : ∀ᵐ a ∂quad, 0 < a.1 ∧ 0 < a.2 := by
  rw [quad, posVol, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

theorem wt_integral {p b r : ℝ} (hp : 0 < p) (hb : 0 < b) (hr : -1 < r) :
    (∫ x, wt p b r x ∂posVol) = b^(-(r+1)/p)*(1/p)*Real.Gamma ((r+1)/p) :=
  integral_rpow_mul_exp_neg_mul_rpow hp hr hb

theorem wt_integral_pos {p b r : ℝ} (hp : 0 < p) (hb : 0 < b) (hr : -1 < r) :
    0 < ∫ x, wt p b r x ∂posVol := by
  rw [wt_integral hp hb hr]
  have := Real.Gamma_pos_of_pos (div_pos (show 0 < r+1 by linarith) hp)
  positivity

theorem wt_int {p b r : ℝ} (hp : 0 < p) (hb : 0 < b) (hr : -1 < r) :
    Integrable (wt p b r) posVol := by
  by_contra hn
  exact (wt_integral_pos hp hb hr).ne' (integral_undef hn)

theorem dom_int {p r : ℝ} (hp : 2 < p) (c : ℝ) (hr : -1 < r) :
    Integrable (dom p c r) quad := by
  have hp₀ : 0 < p := by linarith
  exact ((wt_int hp₀ (by norm_num : (0 : ℝ) < 1/2) neg_one_lt_zero).mul_prod
    (wt_int hp₀ one_pos hr)).const_mul c

def Z (p t : ℝ) := ∫ a, K p t a ∂quad
def Z₁ (p t : ℝ) := ∫ a, K₁ p t a ∂quad
def Z₂ (p t : ℝ) := ∫ a, K₂ p t a ∂quad

theorem K_meas (p t : ℝ) : AEStronglyMeasurable (K p t) quad := by
  apply Measurable.aestronglyMeasurable
  unfold K B
  fun_prop

theorem K₁_meas (p t : ℝ) : AEStronglyMeasurable (K₁ p t) quad := by
  apply Measurable.aestronglyMeasurable
  unfold K₁ K B₁ B D
  fun_prop

theorem K₂_meas (p t : ℝ) : AEStronglyMeasurable (K₂ p t) quad := by
  apply Measurable.aestronglyMeasurable
  unfold K₂ K B₁ B₂ B D DD
  fun_prop

theorem K_int {p : ℝ} (hp : 2 < p) (t : ℝ) : Integrable (K p t) quad := by
  refine (dom_int hp 1 neg_one_lt_zero).mono' (K_meas p t) ?_
  filter_upwards [quad_ae] with a ha
  exact K_bound hp t a ha.1.le

theorem Z_deriv {p : ℝ} (hp : 2 < p) (t : ℝ) :
    Integrable (K₁ p t) quad ∧ HasDerivAt (Z p) (Z₁ p t) t := by
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K p) (F' := K₁ p)
    (show (0 : ℝ) < 1 by norm_num) (Eventually.of_forall (K_meas p)) (K_int hp t)
    (K₁_meas p t) ?_ (dom_int hp (4*p) (by norm_num : (-1 : ℝ) < 1)) ?_
  · filter_upwards [quad_ae] with a ha
    exact fun r _ => K₁_bound hp r a ha.1.le ha.2.le
  · exact Eventually.of_forall fun a r _ => K_deriv hp r a

theorem Z₁_deriv {p : ℝ} (hp : 2 < p) (t : ℝ) :
    Integrable (K₂ p t) quad ∧ HasDerivAt (Z₁ p) (Z₂ p t) t := by
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K₁ p) (F' := K₂ p)
    (show (0 : ℝ) < 1 by norm_num) (Eventually.of_forall (K₁_meas p)) (Z_deriv hp t).1
    (K₂_meas p t) ?_ (dom_int hp (18*p^2) (by norm_num : (-1 : ℝ) < 2)) ?_
  · filter_upwards [quad_ae] with a ha
    exact fun r _ => K₂_bound hp r a ha.1.le ha.2.le
  · exact Eventually.of_forall fun a r _ => K₁_deriv hp r a

theorem Z_zero (p : ℝ) :
    Z p 0 = (∫ x, wt p 2 0 x ∂posVol) * ∫ z, wt p 1 0 z ∂posVol := by
  rw [Z, quad, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [quad_ae] with a ha
  simp only [wt, K, B, zero_mul, add_zero, sub_zero, abs_of_pos ha.1, Real.rpow_zero, one_mul,
    neg_mul, two_mul]

theorem Z_zero_pos {p : ℝ} (hp : 0 < p) : 0 < Z p 0 := by
  rw [Z_zero]
  exact mul_pos (wt_integral_pos hp two_pos neg_one_lt_zero)
    (wt_integral_pos hp one_pos neg_one_lt_zero)

theorem Z₁_zero (p : ℝ) : Z₁ p 0 = 0 := by
  simp [Z₁, K₁, B₁]

theorem Z₂_zero (p : ℝ) :
    Z₂ p 0 = -(p*(p-1)/2) * ((∫ x, wt p 2 (p-2) x ∂posVol) * ∫ z, wt p 1 2 z ∂posVol) := by
  rw [Z₂, quad, ← integral_prod_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [quad_ae] with a ha
  simp only [wt, K₂, K, B, B₁, B₂, zero_mul, add_zero, sub_zero, sub_self,
    abs_of_pos ha.1, Real.rpow_two, neg_mul, two_mul, one_mul, DD]
  ring

end Lp.Curv
end
