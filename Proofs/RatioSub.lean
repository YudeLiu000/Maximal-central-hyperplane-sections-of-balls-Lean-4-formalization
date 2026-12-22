import OverlapIntegrals

/-! The last change of variables in the three-dimensional arc formula. -/
noncomputable section
open MeasureTheory Set Real
namespace Lp.Overlap

theorem ratio_sub {p t : ℝ} (hp : 2 < p) (ht : 0 < t) (S T : ℝ → ℝ) :
    (∫ x in Ioi (0:ℝ), 2*x^(1/p)/(1+x)^3 * (S (t*x^(1/p)) - T (t*x^(1/p)))) =
      2*p*t^(2*p-1) * Arc.weighted p S T 3 t := by
  have hp₀ : 0 < p := by linarith
  have he : t^(2*p) = (t^p)^2 := by
    rw [mul_comm (2:ℝ) p, Real.rpow_mul ht.le, Real.rpow_two]
  rw [← integral_comp_rpow_Ioi_of_pos hp₀]
  calc
    _ = 2*p*t^(2*p) * ∫ r in Ioi (0:ℝ), Arc.moment p t S T 3 (t*r) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr₀ : 0 < r := hr
      rw [smul_eq_mul, ← Real.rpow_mul hr₀.le, mul_one_div_cancel hp₀.ne', Real.rpow_one,
        Real.rpow_sub hr₀, Real.rpow_one, he, Arc.moment, Arc.kernel, Arc.density,
        Real.mul_rpow ht.le hr₀.le, show t^p + t^p*r^p = t^p*(1+r^p) by ring]
      field_simp
    _ = _ := by
      rw [integral_comp_mul_left_Ioi _ _ ht, mul_zero, smul_eq_mul,
        Real.rpow_sub ht, Real.rpow_one, Arc.weighted]
      ring

end Lp.Overlap
end
#print axioms Lp.Overlap.ratio_sub
