import CapSlope
noncomputable section
open Set Real MeasureTheory
namespace Lp.Radial
variable {G : ℝ → ℝ} {a t : ℝ}

theorem cap_integral (hc : Continuous G) (a : ℝ) (ht : 0 < t) :
    (∫ s in (-a)..a, s / t * G ((t-s)^2)) = cap G a t := by
  have he : (∫ s in (-a)..a, s / t * G ((t-s)^2)) =
      ∫ x in (t-a)..(t+a), (t-x) / t * G (x^2) := by
    have h := intervalIntegral.integral_comp_sub_left
      (a := -a) (b := a) (fun x => (t-x)/t * G (x^2)) t
    simpa only [sub_sub_cancel,sub_neg_eq_add] using h
  have hsub : (∫ x in (t-a)..(t+a), G (x^2)*(2*x)) = ∫ u in (t-a)^2..(t+a)^2, G u := by
    apply intervalIntegral.integral_comp_mul_deriv (f := fun x : ℝ => x^2) (f' := fun x => 2*x) (g := G)
    · intro x _
      simpa using (hasDerivAt_id' x).pow 2
    · fun_prop
    · exact hc
  rw [he,cap,← hsub,← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub ((show Continuous (fun x => G (x^2)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => G (x^2)*(2*x)/(2*t)) by fun_prop).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  field_simp

end Lp.Radial
end
