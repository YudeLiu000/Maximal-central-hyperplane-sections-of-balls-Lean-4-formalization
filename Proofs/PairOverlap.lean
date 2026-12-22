import PairGeometry
import LayerSlope
import WTestDerivative
import DerivativeTest

/-!
## The actual two-fold convolution and its derivative

Both the value and the derivative are represented by their layers.
The differentiated factor is bounded uniformly in the translation.
-/
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Lp.PairOverlap
open Curv Overlap Diagonal
variable {q x y : ℝ}

def kernel (q x y : ℝ) := exp (-energy q x y)
def kernel₁ (q x y : ℝ) := -(kernel q x y * D (1/q) (x-y))
def pair (q x : ℝ) := ∫ y, kernel q x y

theorem kernel_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (x y : ℝ) :
    HasDerivAt (fun r => kernel q r y) (kernel₁ q x y) x := by
  have h := (pow_deriv (q_domain hq) (x-y)).comp x ((hasDerivAt_id' x).sub_const y)
  convert (h.const_add (|y|^(1/q))).neg.exp using 1
  simp only [Function.comp_apply, Pi.neg_apply, kernel₁, kernel, energy]
  ring

theorem energy_meas (q x : ℝ) : Measurable (energy q x) := by unfold energy; fun_prop

theorem kernel_meas (q x : ℝ) : AEStronglyMeasurable (kernel q x) volume :=
  (energy_meas q x).neg.exp.aestronglyMeasurable

theorem kernel₁_meas (q x : ℝ) : AEStronglyMeasurable (kernel₁ q x) volume := by
  apply Measurable.aestronglyMeasurable
  unfold kernel₁ D kernel energy
  fun_prop

theorem base_integrable (hq : 0 < q) :
    Integrable (fun y : ℝ => exp (-|y|^(1/q))) := by
  apply Diagonal.integrate_abs (f := fun y => exp (-y^(1/q)))
  by_contra h
  have he := integral_exp_neg_rpow (one_div_pos.mpr hq)
  rw [integral_undef h] at he
  exact (Gamma_pos_of_pos (by positivity)).ne he

theorem kernel_int (hq : 0 < q) (x : ℝ) : Integrable (kernel q x) := by
  apply (base_integrable hq).mono' (kernel_meas q x)
  filter_upwards with y
  rw [kernel, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, energy]
  linarith [Real.rpow_nonneg (abs_nonneg (x-y)) (1/q)]

theorem D_exp_bound {p : ℝ} (hp : 2 < p) (t : ℝ) :
    |D p t| ≤ p * exp (|t|^p) := by
  have hp₀ : 0 < p := by linarith
  rw [D, abs_mul, abs_mul, abs_of_pos hp₀, abs_of_nonneg (by positivity : 0 ≤ |t|^(p-2)),
    mul_assoc, mul_comm |t|, ← Real.rpow_add_one' (abs_nonneg _) (by linarith : p-2+1 ≠ 0)]
  apply mul_le_mul_of_nonneg_left _ hp₀.le
  rcases le_total |t| 1 with h|h
  · exact (Real.rpow_le_one (abs_nonneg _) h (by linarith)).trans
      (Real.one_le_exp (by positivity))
  have he := Real.rpow_le_rpow_of_exponent_le h (show p-2+1 ≤ p by linarith)
  linarith [Real.add_one_le_exp (|t|^p)]

theorem kernel₁_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (x y : ℝ) :
    ‖kernel₁ q x y‖ ≤ exp (-|y|^(1/q)) * (1/q) := by
  rw [kernel₁, norm_neg, norm_mul, kernel, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_eq_abs]
  apply le_trans (mul_le_mul_of_nonneg_left
    (D_exp_bound (q_domain hq) (x-y)) (Real.exp_pos _).le)
  rw [mul_left_comm, ← Real.exp_add, energy]
  rw [show -(|y|^(1/q)+|x-y|^(1/q))+|x-y|^(1/q) = -|y|^(1/q) by ring, mul_comm]

theorem pair_deriv_raw (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    Integrable (kernel₁ q x) ∧ HasDerivAt (pair q) (∫ y, kernel₁ q x y) x := by
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := kernel q)
    (F' := kernel₁ q) (show (0:ℝ) < 1 by norm_num)
    (Eventually.of_forall (kernel_meas q)) (kernel_int hq.1 x) (kernel₁_meas q x)
    ?_ ((base_integrable hq.1).mul_const (1/q)) ?_
  · exact Eventually.of_forall fun y r _ => kernel₁_bound hq r y
  · exact Eventually.of_forall fun y r _ => kernel_deriv hq r y

theorem pair_layers (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) :
    pair q x = ∫ v in Ioi (0:ℝ), exp (-v) * (v^q * N q (x/v^q)) := by
  have hn : ∀ y, 0 ≤ energy q x y := by intro y; unfold energy; positivity
  have hi : Integrable (fun y => exp (-energy q x y) * 1) := by
    simp only [mul_one]
    exact kernel_int hq.1 x
  have h := signed_layers (energy_meas q x) hn measurable_const hi
  simp only [mul_one] at h
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact congrArg (exp (-v) * ·) (layer_integrals hq hv hx).1

theorem pair_deriv_layers (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) :
    HasDerivAt (pair q) (-(∫ v in Ioi (0:ℝ), exp (-v) * (v * L q (x/v^q)))) x := by
  obtain ⟨hi,hd⟩ := pair_deriv_raw hq x
  have he : (fun y => kernel₁ q x (x-y)) = fun y => -(exp (-energy q x y) * D (1/q) y) := by
    ext1 y
    rw [kernel₁, kernel, energy_symm, sub_sub_cancel]
  have hi' := hi.comp_sub_left x
  rw [he] at hi'
  have hi'' : Integrable (fun y => exp (-energy q x y) * D (1/q) y) := by
    exact hi'.neg.congr (Eventually.of_forall fun y => neg_neg (exp (-energy q x y) * D (1/q) y))
  have hn : ∀ y, 0 ≤ energy q x y := by intro y; unfold energy; positivity
  have hm : Measurable (D (1/q)) := by unfold D; fun_prop
  have h := signed_layers (energy_meas q x) hn hm hi''
  rw [← integral_sub_left_eq_self (kernel₁ q x) volume x, he, integral_neg, h] at hd
  convert hd using 2
  symm
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact congrArg (exp (-v) * ·) (layer_integrals hq hv hx).2

end Lp.PairOverlap
end

/-! Strict convexity of the two-fold convolution in the squared coordinate,
including the endpoint zero. -/
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Lp.PairOverlap
open Overlap Diagonal
variable {q x y : ℝ}

theorem pair_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 < x) :
    HasDerivAt (pair q) (-(x * mixedSlope q x)) x := by
  have h : x * mixedSlope q x =
      ∫ v in Ioi (0:ℝ), exp (-v) * (v * L q (x/v^q)) := by
    rw [mixedSlope, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [response_eq q hx hv]
    field_simp
  rw [h]
  exact pair_deriv_layers hq hx.le

theorem product_pair (hq : 0 < q) (x y : ℝ) :
    g q y * g q (x-y) = exp (logNormal q)^2 * kernel q (sigma q * x) (sigma q * y) := by
  have hs := Diagonal.sigma_pos hq
  unfold g powerCoord kernel energy
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, ← mul_sub, abs_mul, abs_mul,
    abs_of_pos hs, ← Real.exp_add, sq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem test_pair (hq : 0 < q) (y : ℝ) :
    Density.test 1 q y = (exp (logNormal q)^2 / sigma q) * pair q (sigma q * √y) := by
  have hs := Diagonal.sigma_pos hq
  have he : Density.test 1 q y = ∫ t : ℝ, g q t * g q (√y - t) := by
    rw [Density.test, ← (volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp']
    apply integral_congr_ae
    filter_upwards with t
    rw [Fin.prod_univ_one, Fin.sum_univ_one]
    rfl
  rw [he]
  simp_rw [product_pair hq]
  rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul, abs_of_pos (inv_pos.mpr hs),
    pair, div_eq_mul_inv, mul_assoc]

theorem test_pair_diff (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) :
    HasDerivAt (Density.test 1 q)
      (-(exp (logNormal q)^2 * sigma q / 2) * mixedSlope q (sigma q * √y)) y := by
  have hs := Diagonal.sigma_pos hq.1
  have hy' := Real.sqrt_pos.mpr hy
  have hd := (pair_deriv hq (mul_pos hs hy')).comp y
    (((hasDerivAt_id' y).sqrt hy.ne').const_mul (sigma q))
  rw [funext (test_pair hq.1)]
  convert hd.const_mul (exp (logNormal q)^2 / sigma q) using 1
  field_simp

theorem test_pair_convex (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictConvexOn ℝ (Ici 0) (Density.test 1 q) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ici _)
    (Density.test_continuous 1 hq).continuousOn
  rw [interior_Ici]
  intro u hu v hv huv
  have hu₀ : 0 < u := hu
  have hv₀ : 0 < v := hv
  have hs := Diagonal.sigma_pos hq.1
  have hr := mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hu₀.le huv) hs
  have ha := mixedSlope_anti hq.1 (by linarith [hq.2])
    (mul_pos hs (Real.sqrt_pos.mpr hu₀)) (mul_pos hs (Real.sqrt_pos.mpr hv₀)) hr
  rw [(test_pair_diff hq hu₀).deriv, (test_pair_diff hq hv₀).deriv]
  exact mul_lt_mul_of_neg_left ha (by exact neg_neg_of_pos (by positivity))

theorem W_three_deriv_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    0 < deriv (W 3) q := by
  rw [Density.W_test_deriv 1 hq]
  exact mul_pos (by positivity) (Density.test_positive hq (test_pair_convex hq))

end Lp.PairOverlap
end
#print axioms Lp.PairOverlap.pair_layers
#print axioms Lp.PairOverlap.pair_deriv_layers
#print axioms Lp.PairOverlap.test_pair_convex
#print axioms Lp.PairOverlap.W_three_deriv_pos
