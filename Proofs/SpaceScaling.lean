import SpaceBlocks

/-! Scaling of the independent vector law. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Space
variable {p a : ℝ}

theorem vector_scale (hp : 2 < p) (ha : 0 < a) (z : E 3) :
    a^3 * vector p a (a • z) = vector p 1 z := by
  rw [vector_formula,vector_formula,norm_smul,Real.norm_of_nonneg ha.le,
    mul_div_cancel_left₀ _ ha.ne',div_one]
  have hp₀ : 0 < p := by linarith
  have h : 0 < Overlap.J p := Real.Gamma_pos_of_pos (by positivity)
  field_simp

theorem preimage_scale {s : Set (E 3)} (hs : MeasurableSet s) (hp : 2 < p) (ha : 0 < a) :
    (∫ x in s, vector p a x) = ∫ x in (fun x => a • x) ⁻¹' s, vector p 1 x := by
  have hm : Measurable (fun x : E 3 => a • x) := by fun_prop
  rw [← integral_indicator hs,← integral_indicator (hm hs)]
  have he (x : E 3) :
      ((fun x => a • x) ⁻¹' s).indicator (vector p 1) x =
        a^3 * s.indicator (vector p a) (a • x) := by
    by_cases hx : a • x ∈ s
    · simp [indicator,hx,vector_scale hp ha]
    simp [indicator,hx]
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume _ a (hR := ha.le),
    smul_eq_mul,show Module.finrank ℝ (E 3) = 3 by simp [E],
    mul_inv_cancel_left₀ (pow_ne_zero _ ha.ne')]

end Lp.Space
end
#print axioms Lp.Space.preimage_scale
