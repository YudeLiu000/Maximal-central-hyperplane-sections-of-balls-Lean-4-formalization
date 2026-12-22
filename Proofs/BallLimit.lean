import RampGrid

/-! Smooth radial approximations to the first-coordinate density of
a ball. Uniform control of the marginal follows from the same
integrable Gaussian majorant for every exponent. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Ramps
open Width
variable {R x : ℝ}

def exponent (n : ℕ) := 2*(n+1)
theorem exponent_ge (n : ℕ) : 2 ≤ exponent n := by unfold exponent; omega
theorem exponent_even (n : ℕ) : Even (exponent n) := even_two.mul_right _
theorem exponent_limit : Tendsto exponent atTop atTop :=
  tendsto_atTop_mono (fun n => by change n ≤ 2*(n+1); omega) tendsto_id

def kernel (R : ℝ) (n : ℕ) (u : ℝ) := u * exp (-(u/R)^exponent n)
def major (R : ℝ) (u : ℝ) := exp 1 * integrand 2 (R^2)⁻¹ u

theorem major_int (hR : 0 < R) (x : ℝ) : IntegrableOn (major R) (Ioi |x|) :=
  ((integrable_radial (show 0 < (R^2)⁻¹ by positivity) le_rfl).mono_set
    (Ioi_subset_Ioi (abs_nonneg x))).const_mul _

theorem kernel_bound (hR : 0 < R) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    ‖kernel R n u‖ ≤ major R u := by
  have he : (u/R)^2 ≤ 1 + (u/R)^exponent n := by
    rcases le_total (u/R) 1 with hl|hl
    · exact (pow_le_one₀ (by positivity) hl).trans (le_add_of_nonneg_right (by positivity))
    exact (pow_le_pow_right₀ hl (exponent_ge n)).trans (le_add_of_nonneg_left zero_le_one)
  rw [kernel,Real.norm_of_nonneg (by positivity),major,integrand,decay,mul_left_comm, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hu.le
  rw [exp_le_exp,show -(R^2)⁻¹*u^2 = -(u/R)^2 by ring]
  linarith

theorem kernel_limit (hR : 0 < R) {u : ℝ} (hu : 0 < u) (hu' : u ≠ R) :
    Tendsto (fun n => kernel R n u) atTop (𝓝 ((Iio R).indicator id u)) := by
  unfold kernel
  rcases lt_or_gt_of_ne hu' with hl|hl
  · rw [Set.indicator_of_mem (show u ∈ Iio R from hl),id_eq]
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hu hR).le
      ((div_lt_one hR).mpr hl)).comp exponent_limit
    simpa only [Function.comp_def,neg_zero,exp_zero,mul_one] using h.neg.rexp.const_mul u
  rw [Set.indicator_of_notMem (show u ∉ Iio R from not_lt.mpr hl.le)]
  have h := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hR).mpr hl)).comp exponent_limit
  simpa only [Function.comp_def,mul_zero] using
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)).const_mul u

theorem ramp_integral (hR : 0 < R) (x : ℝ) :
    2 * (∫ u in Ioi |x|, (Iio R).indicator id u) = ramp (R^2) (x^2) := by
  rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    inter_comm,Ioi_inter_Iio]
  rcases le_total |x| R with hx|hx
  · have h : x^2 ≤ R^2 := by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [ramp,max_eq_left (sub_nonneg.mpr h), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx]
    change 2*(∫ u in |x|..R,u) = _
    rw [integral_id,sq_abs]
    ring
  have h : R^2 ≤ x^2 := by simpa using pow_le_pow_left₀ hR.le hx 2
  rw [ramp,max_eq_right (sub_nonpos.mpr h),Ioo_eq_empty_of_le hx]
  simp

theorem ball_limit (hR : 0 < R) (x : ℝ) :
    Tendsto (fun n => radialMarginal R 2 (exponent n) x) atTop (𝓝 (ramp (R^2) (x^2))) := by
  rw [← ramp_integral hR x]
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence (major R)
  · intro n
    exact (show Continuous (kernel R n) by unfold kernel; fun_prop).aestronglyMeasurable
  · exact major_int hR x
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact kernel_bound hR n ((abs_nonneg x).trans_lt hu)
  have hne : ∀ᵐ u ∂volume.restrict (Ioi |x|), u ≠ R := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hne]
    with u hu hu'
  exact kernel_limit hR ((abs_nonneg x).trans_lt hu) hu'

theorem ball_bound (hR : 0 < R) (n : ℕ) (x : ℝ) :
    ‖radialMarginal R 2 (exponent n) x‖ ≤ 2 * ∫ u in Ioi |(0:ℝ)|, major R u := by
  have h : DecreasingProfile (radialMarginal R 2 (exponent n)) :=
    radial_profile (ts := []) hR two_pos (exponent_ge n) (exponent_even n) (by simp)
  rw [Real.norm_of_nonneg (h.nonneg _), ← h.abs_eq x]
  apply (h.strict.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr (abs_nonneg x))
    (abs_nonneg x)).trans
  rw [radialMarginal]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (major_int hR 0)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact kernel_bound hR n ((abs_nonneg 0).trans_lt hu)

end Lp.Ramps
end
