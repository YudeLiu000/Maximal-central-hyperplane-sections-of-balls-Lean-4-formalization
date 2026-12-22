import S4SincAll
import ExactVariance
import MomentConvexity
import Restore4Root
import LobeEnvelope
import WidthLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The radial sinc representation for the characteristic function and tail bounds -/
noncomputable section
open MeasureTheory Set Filter Real Topology

namespace Lp.Arc.Fourier
open Lp.FourierTail

variable {q t s : ℝ}

def widthD (q : ℝ) := Layers.d (1/q) (1 / sigma q)

private theorem standard_eq (q : ℝ) :
    standard q = Layers.f (1/q) (1 / sigma q) :=
  Lp.FourierTail.standard_scale q

private theorem widthD_int (hq : q ∈ Ioo (0 : ℝ) (1/2)) : Integrable (widthD q) :=
  Layers.d_int (q_domain hq) (one_div_pos.mpr (sigma_positive hq.1))

private theorem widthD_nonneg (hq : q ∈ Ioo (0 : ℝ) (1/2)) (ht : 0 < t) :
    0 ≤ widthD q t := by
  have h := Layers.d_abs (q_domain hq) (one_div_pos.mpr (sigma_positive hq.1)) t
  rw [abs_of_pos ht] at h
  exact (abs_nonneg _).trans_eq h

private theorem widthD_tail (hq : q ∈ Ioo (0 : ℝ) (1/2)) (x : ℝ) :
    (∫ w in Ioi x, widthD q w) = standard q x := by
  rw [standard_eq]
  exact Layers.f_tail (q_domain hq) (one_div_pos.mpr (sigma_positive hq.1)) x

theorem widthD_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (w : ℝ) :
    widthD q w = -deriv (standard q) w := by
  rw [standard_eq,(Layers.f_deriv (q_domain hq) _ w).deriv, neg_neg]
  rfl

/-- The density of ‖X‖/σ is -2 w g'(w) on the positive ray. -/
theorem standardized_radius (hq : q ∈ Ioo (0:ℝ) (1/2)) (T : ℝ → ℝ) :
    (∫ z, Space.vector (1/q) 1 z * T (‖z‖/sigma q)) =
      ∫ w in Ioi (0:ℝ), -2*w*deriv (standard q) w * T w := by
  let b := 1/sigma q
  have hb : 0 < b := one_div_pos.mpr (sigma_positive hq.1)
  have hp := q_domain hq
  have he (z : E 3) : Space.vector (1/q) 1 z * T (‖z‖/sigma q) =
      b^3 * (Space.vector (1/q) b (b • z) * T ‖b • z‖) := by
    rw [←mul_assoc,Space.vector_scale hp hb,norm_smul,Real.norm_of_nonneg hb.le,
      show b * ‖z‖ = ‖z‖/sigma q by unfold b; ring]
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
    (fun z => Space.vector (1/q) b z * T ‖z‖) b (hR := hb.le),
    smul_eq_mul,show Module.finrank ℝ (E 3) = 3 by simp [E],
    mul_inv_cancel_left₀ (pow_ne_zero _ hb.ne'),radial_density hp hb T,
    ←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w _
  change 2 * (widthD q w * w * T w) = _
  rw [widthD_deriv hq]
  ring

theorem radius_width (hq : q ∈ Ioo (0:ℝ) (1/2)) (T : ℝ → ℝ) :
    (∫ z, Space.vector (1/q) 1 z * T (‖z‖/sigma q)) =
      2 * ∫ w in Ioi (0:ℝ), widthD q w * w * T w := by
  rw [standardized_radius hq,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w _
  dsimp only
  rw [widthD_deriv hq]
  ring

private theorem width_mass (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    IntegrableOn (fun w => widthD q w * w) (Ioi 0) ∧
    (∫ w in Ioi (0 : ℝ), widthD q w * w) = 1/2 := by
  have he := radius_width hq (fun _ => 1)
  simp only [mul_one,Space.vector_unit (q_domain hq) one_pos] at he
  refine ⟨?_,by linarith⟩
  by_contra hn
  rw [integral_undef hn,mul_zero] at he
  exact one_ne_zero he

private theorem sin_integrable (hq : q ∈ Ioo (0 : ℝ) (1/2)) (t : ℝ) :
    IntegrableOn (fun w => widthD q w * sin (t * w)) (Ioi 0) := by
  have hd : Continuous (widthD q) := Layers.d_cont (q_domain hq) _
  apply (widthD_int hq).norm.integrableOn.mono'
    (hd.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id'))).aestronglyMeasurable
  filter_upwards with w
  rw [norm_mul, Function.comp_apply, Real.norm_eq_abs (sin _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)

/-- The same uniform angular average as in Step 1, now for ‖X‖/σ.
The derivation applies at zero frequency as well. -/
theorem chi_sinc (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    IntegrableOn (fun w => widthD q w * w * sinc₀ (t*w)) (Ioi 0) ∧
    chi q t = 2 * ∫ w in Ioi (0:ℝ), widthD q w * w * sinc₀ (t*w) := by
  constructor
  · refine (width_mass hq).1.integrable.norm.mono' ?_ ?_
    · exact (width_mass hq).1.aestronglyMeasurable.mul
        (sinc_meas.comp (by fun_prop : Measurable (fun w : ℝ => t*w))).aestronglyMeasurable
    filter_upwards with w
    rw [norm_mul,Real.norm_eq_abs (sinc₀ _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (sinc₀_bound _)
  rw [←radius_width hq (fun w => sinc₀ (t*w)),chi_expectation hq.1]
  convert radial_characteristic (q_domain hq) one_pos (t/sigma q) using 1
  · congr 1
    ext y
    rw [div_mul_eq_mul_div,mul_div_assoc]
  · congr 1
    ext z
    rw [div_mul_eq_mul_div,mul_div_assoc]

private theorem chi_sin (hq : q ∈ Ioo (0 : ℝ) (1/2)) (t : ℝ) :
    t * chi q t = 2 * ∫ w in Ioi (0 : ℝ), widthD q w * sin (t*w) := by
  rw [(chi_sinc hq t).2,mul_left_comm t,←integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  rw [← sinc₀_mul (t*w)]
  ring

/-- The lower bound follows from the first positive root of tan u=u. -/
theorem sin_lower (ht : 0 ≤ t) : -lam * t ≤ sin t := Root.sin_lower ht

theorem sinc₀_lower (x : ℝ) : -lam < sinc₀ x := by
  have ha : sinc₀ |x| = sinc₀ x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,sinc₀_even]
  rw [← ha]
  rcases (abs_nonneg x).eq_or_lt with h|h
  · rw [← h,sinc₀,if_pos rfl]
    linarith [lam_pos]
  obtain ⟨u,hu⟩ := Root.exists_first
  rw [sinc₀,if_neg h.ne']
  exact hu.bound.trans_le (hu.minimum h)

/-- The bound holds for every real frequency, including zero. -/
theorem chi_lower (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) : -lam ≤ chi q t := by
  obtain ⟨hi,hm⟩ := width_mass hq
  obtain ⟨hj,he⟩ := chi_sinc hq t
  have h := integral_mono_ae (hi.mul_const (-lam)) hj (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw₀ : 0 < w := hw
    exact mul_le_mul_of_nonneg_left (sinc₀_lower (t*w)).le
      (mul_nonneg (widthD_nonneg hq hw₀) hw₀.le))
  rw [integral_mul_const,hm] at h
  rw [he]
  linarith

/-- The first derivative of the density gives a uniform estimate in frequency. -/
theorem chi_mul_bound (hq : q ∈ Ioo (0 : ℝ) (1/2)) (t : ℝ) :
    |t * chi q t| ≤ 2 * standard q 0 := by
  rw [chi_sin hq, abs_mul, abs_of_pos two_pos, ← widthD_tail hq]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  apply le_trans abs_integral_le_integral_abs
  apply integral_mono_ae (sin_integrable hq t).abs (widthD_int hq).integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  rw [abs_mul, abs_of_nonneg (widthD_nonneg hq hw)]
  exact mul_le_of_le_one_right (widthD_nonneg hq hw) (abs_sin_le_one _)


/-- The mass formula for −u g′(u) also dominates the differentiated sine integral. -/
private theorem width_cos_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) (hx : 0 < x)
    (t : ℝ) : ‖widthD q x * x * cos (t*x)‖ ≤ widthD q x * x := by
  have h := mul_nonneg (widthD_nonneg hq hx) hx.le
  rw [norm_mul, Real.norm_of_nonneg h, Real.norm_eq_abs]
  exact mul_le_of_le_one_right h (abs_cos_le_one _)

theorem chi_mul_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    HasDerivAt (fun x => x * chi q x)
      (2 * ∫ w in Ioi (0:ℝ), widthD q w * w * cos (t*w)) t := by
  have hd : Continuous (widthD q) := Layers.d_cont (q_domain hq) _
  have hf : (fun x => x * chi q x) = fun x =>
      2 * ∫ w in Ioi (0:ℝ), widthD q w * sin (x*w) := funext (chi_sin hq)
  rw [hf]
  apply HasDerivAt.const_mul
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x w => widthD q w * sin (x*w))
    (F' := fun x w => widthD q w * w * cos (x*w))
    (x₀ := t) zero_lt_one (Eventually.of_forall fun x => (sin_integrable hq x).aestronglyMeasurable)
    (sin_integrable hq t) ?_ ?_ (width_mass hq).1 ?_).2
  · exact ((hd.mul continuous_id').mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id'))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact fun x _ => width_cos_bound hq w hw x
  · filter_upwards with w
    intro x _
    apply (((hasDerivAt_id' x).mul_const w).sin.const_mul (widthD q w)).congr_deriv
    ring

theorem chi_mul_differentiable (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Differentiable ℝ (fun t => t*chi q t) :=
  fun t => (chi_mul_deriv hq t).differentiableAt

theorem chi_mul_deriv_le (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    |deriv (fun x => x*chi q x) t| ≤ 1 := by
  obtain ⟨hi,hm⟩ := width_mass hq
  rw [(chi_mul_deriv hq t).deriv,abs_mul,abs_of_pos two_pos,← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le
    (f := fun w => widthD q w * w * cos (t*w)) hi.integrable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw using width_cos_bound hq w hw t)
  exact (mul_le_mul_of_nonneg_left h zero_le_two).trans_eq (by rw [hm]; norm_num)

/-- The difference bound is a consequence of the preceding derivative estimate. -/
theorem chi_mul_lipschitz (hq : q ∈ Ioo (0:ℝ) (1/2)) (t s : ℝ) :
    |t * chi q t - s * chi q s| ≤ |t-s| := by
  let f := fun x => x * chi q x
  have hd : Differentiable ℝ f := chi_mul_differentiable hq
  have step (x y : ℝ) (h : x < y) : |f y - f x| ≤ |y-x| := by
    obtain ⟨u,_,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) h hd.continuous.continuousOn
      (fun u _ => (hd u).hasDerivAt)
    have hb : |deriv f u| ≤ 1 := chi_mul_deriv_le hq u
    rw [he,abs_div,div_le_iff₀ (abs_pos.mpr (sub_pos.mpr h).ne'),one_mul] at hb
    exact hb
  rcases lt_trichotomy s t with h|h|h
  · exact step s t h
  · simp [h]
  rw [abs_sub_comm,abs_sub_comm t s]
  exact step t s h

theorem standard_zero_C (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    2 * standard q 0 = Lp.Moments.C q := by
  rw [origin_density hq.1,Lp.Moments.C_eq hq.1,Overlap.J,one_div_one_div]

theorem standard_zero_bound (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    2 * standard q 0 < 4/5 := by
  rw [standard_zero_C hq]
  refine (Lp.Moments.C_strict (Ioo_subset_Icc_self hq)
    (right_mem_Icc.mpr (by norm_num)) hq.2).trans ?_
  rw [Lp.Moments.endpoints.2.1,Real.sqrt_lt' (by norm_num : (0:ℝ) < 4/5),div_lt_iff₀ Real.pi_pos]
  linarith [Real.pi_gt_d2]

theorem chi_beyond (hq : q ∈ Ioo (0 : ℝ) (1/2)) (ht : rho q ≤ t) :
    t * |chi q t| ≤ min (2 * standard q 0) (t - rho q) := by
  have h := chi_mul_lipschitz hq t (rho q)
  rw [(first_zero hq).2.1, mul_zero, sub_zero, abs_of_nonneg (sub_nonneg.mpr ht)] at h
  have ht₀ := (first_zero hq).1.trans_le ht
  have hh := le_min (chi_mul_bound hq t) h
  rw [abs_mul, abs_of_pos ht₀] at hh
  exact hh

/-- The remaining conditions for the chord argument after bounding all tail lobes. -/
structure ShapeEstimates (m : ℕ) (q : ℝ) : Prop where
  potential_convex : ConvexOn ℝ (Ioo 0 (rho q ^ 2)) (potential q)
  strict : StrictConvexOn ℝ (Icc (coord m (theta q) 1) (coord m (theta q) 0))
    (major q (rho q) (theta q))
  boundary : Boundary q
  mgf : ∀ u : ℝ, 0 < u → expectation q (rho q)
    (fun t => exp (-u * Y (rho q) t)) ≤ mgfBound (theta q) u

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.chi_beyond

