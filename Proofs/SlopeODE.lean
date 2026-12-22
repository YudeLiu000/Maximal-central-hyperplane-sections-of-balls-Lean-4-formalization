import HazardConvex

/-! # The scale equation for the derivative of the squared-frequency profile -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x u : ℝ}

theorem profileSlope_bound (hq : q ∈ Ioo (0 : ℝ) (1/2)) (x : ℝ) :
    |profileSlope q x| ≤ 1/2 := by
  haveI := scale_finite hq
  rw [← profileSlope_zero hq, profileSlope, profileSlope, abs_mul,
    abs_of_pos (intensity_pos hq)]
  apply mul_le_mul_of_nonneg_left _ (intensity_pos hq).le
  refine abs_integral_le_integral_abs.trans ?_
  simp only [mul_zero, profile_zero hq.1]
  refine integral_mono (profile_int hq x).abs (integrable_const _) (fun v => ?_)
  unfold profile
  rcases le_total (v^2*x) 0 with h | h
  · rw [Real.sqrt_eq_zero_of_nonpos h, chi, (standard_density hq.1).transform_zero, abs_one]
  rcases h.eq_or_lt with h | h
  · rw [← h, Real.sqrt_zero, chi, (standard_density hq.1).transform_zero, abs_one]
  exact ((standard_density hq.1).strict (Real.sqrt_pos.mpr h)).le

theorem profileSlope_pos (hq : q ∈ Ioo (0 : ℝ) (1/2))
    (hx : x ∈ Icc 0 (rho q ^ 2)) : 0 < profileSlope q x := by
  have hv (v : ℝ) (h : v ∈ Ioo (0:ℝ) 1) : 0 < profile q (v^2*x) := by
    refine profile_pos hq ⟨mul_nonneg (sq_nonneg v) hx.1, ?_⟩
    refine (mul_le_mul_of_nonneg_left hx.2 (sq_nonneg v)).trans_lt ?_
    exact mul_lt_of_lt_one_left (sq_pos_of_pos (first_zero hq).1)
      (pow_lt_one₀ h.1.le h.2 (by decide))
  apply mul_pos (intensity_pos hq)
  have hn : 0 ≤ᵐ[mix (1/q)] (fun v => profile q (v^2*x)) :=
    (mix_range (q_domain hq)).mono fun v hv' => (hv v hv').le
  apply (integral_pos_iff_support_of_nonneg_ae hn (profile_int hq x)).mpr
  exact (mix_mass (q_domain hq)).trans_le (measure_mono fun v hv' => (hv v hv').ne')

def slopeTerm (q x v : ℝ) := v^2 * profileSlope q (v^2*x)
def slopeMean (q x : ℝ) := intensity q * ∫ v, slopeTerm q x v ∂mix (1/q)
def slopeRate (q x : ℝ) := slopeMean q x / profileSlope q x

private theorem term_meas (hq : q ∈ Ioo (0 : ℝ) (1/2)) (x : ℝ) :
    Continuous (slopeTerm q x) := by
  have h := profileSlope_cont hq
  unfold slopeTerm
  fun_prop

private theorem term_bound (hq : q ∈ Ioo (0 : ℝ) (1/2)) (x : ℝ)
    (hu : u ∈ Ioo (0:ℝ) 1) : ‖slopeTerm q x u‖ ≤ 1/2 := by
  rw [slopeTerm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hu.1.le hu.2.le)).trans
    (profileSlope_bound hq _)

theorem term_int (hq : q ∈ Ioo (0 : ℝ) (1/2)) (x : ℝ) :
    Integrable (slopeTerm q x) (mix (1/q)) := by
  haveI := scale_finite hq
  exact (integrable_const (1/2:ℝ)).mono' (term_meas hq x).aestronglyMeasurable
    ((mix_range (q_domain hq)).mono fun _ hu => term_bound hq x hu)

theorem slopeMean_cont (hq : q ∈ Ioo (0 : ℝ) (1/2)) : Continuous (slopeMean q) := by
  haveI := scale_finite hq
  unfold slopeMean
  apply continuous_const.mul
  refine continuous_of_dominated (fun x => (term_meas hq x).aestronglyMeasurable)
    (fun x => (mix_range (q_domain hq)).mono fun _ hu => term_bound hq x hu)
    (integrable_const (1/2:ℝ)) (Eventually.of_forall fun u => ?_)
  have h := profileSlope_cont hq
  unfold slopeTerm
  fun_prop

theorem profileSlope_deriv (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hx : 0 < x) :
    HasDerivAt (profileSlope q) (-slopeMean q x) x := by
  haveI := scale_finite hq
  have he : HasDerivAt (fun r => ∫ v, profile q (v^2*r) ∂mix (1/q))
      (∫ v, -slopeTerm q x v ∂mix (1/q)) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r v => profile q (v^2*r)) (F' := fun r v => -slopeTerm q r v)
      (x₀ := x) hx (Eventually.of_forall fun r => (profile_int hq r).aestronglyMeasurable)
      (profile_int hq x) (term_meas hq x).neg.aestronglyMeasurable ?_
      (integrable_const (1/2:ℝ)) ?_).2
    · filter_upwards [mix_range (q_domain hq)] with v hv
      intro r _
      rw [norm_neg]
      exact term_bound hq r hv
    · filter_upwards [mix_range (q_domain hq)] with v hv
      intro r hr
      rw [Metric.mem_ball, Real.dist_eq] at hr
      have hr₀ : 0 < r := by linarith [(abs_lt.mp hr).1]
      have hv₀ := hv.1
      convert (profile_deriv hq (show 0 < v^2*r by positivity)).comp r
        ((hasDerivAt_id' r).const_mul (v^2)) using 1
      unfold slopeTerm
      ring
  rw [integral_neg] at he
  unfold slopeMean
  rw [← mul_neg]
  exact he.const_mul (intensity q)

theorem slopeRate_cont (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    ContinuousOn (slopeRate q) (Icc 0 (rho q ^ 2)) :=
  (slopeMean_cont hq).continuousOn.div (profileSlope_cont hq).continuousOn
    fun _ hx => (profileSlope_pos hq hx).ne'

theorem scaled_Icc (hx : x ∈ Icc 0 (rho q ^ 2)) (hu : u ∈ Ioo (0:ℝ) 1) :
    u^2*x ∈ Icc 0 (rho q ^ 2) :=
  ⟨mul_nonneg (sq_nonneg u) hx.1, (mul_le_of_le_one_left hx.1
    (pow_le_one₀ hu.1.le hu.2.le)).trans hx.2⟩

theorem rate_nonneg (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hx : x ∈ Icc 0 (rho q ^ 2)) :
    0 ≤ slopeRate q x := by
  apply div_nonneg _ (profileSlope_pos hq hx).le
  apply mul_nonneg (intensity_pos hq).le
  apply integral_nonneg_of_ae
  filter_upwards [mix_range (q_domain hq)] with v hv
  exact mul_nonneg (sq_nonneg v) (profileSlope_pos hq (scaled_Icc hx hv)).le

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.profileSlope_zero
#print axioms Lp.Arc.Fourier.profileSlope_deriv



