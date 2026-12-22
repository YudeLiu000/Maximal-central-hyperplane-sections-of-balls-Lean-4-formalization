import Restore5AC

/-! Tonelli identity in Section 5, Step 1. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace Lp.Overlap.Manuscript
variable {q r z t : ℝ}

def negNSlope (q z t : ℝ) := weight q 0 z * (-deriv (N q) (t/z^q))
def negAverage (q t : ℝ) := ∫ z in Ioo (0:ℝ) 1, negNSlope q z t

theorem negNSlope_nonneg (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hz : z ∈ Ioo (0:ℝ) 1) (ht : 0 < t) : 0 ≤ negNSlope q z t := by
  apply mul_nonneg (weight_pos hq.2 0 hz).le
  rw [neg_nonneg]
  have hq' : q < 1 := by linarith [hq.2]
  have hh := div_pos ht (Real.rpow_pos_of_pos hz.1 q)
  rcases lt_or_ge (t/z^q) (b q) with h|h
  · exact (N_deriv_neg hq ⟨hh,h⟩).le
  have hm : IsLocalMin (N q) (t/z^q) := by
    exact Eventually.of_forall fun u =>
      (vanish hq.1 hq' h).2.trans_le (N_bounds hq.1 hq' u).1
  exact hm.deriv_eq_zero.le

theorem negNSlope_integral (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hr : 0 ≤ r) (hz : z ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (negNSlope q z) (Ioc 0 r) ∧
      (∫ t in Ioc (0:ℝ) r, negNSlope q z t) = uTerm q 0 z - uTerm q r z := by
  have hp := Real.rpow_pos_of_pos hz.1 q
  have h := N_AC hq (div_nonneg (le_refl (0:ℝ)) hp.le) (div_nonneg hr hp.le)
  constructor
  · have hi := h.1.comp_mul_right (c := (z^q)⁻¹)
    simp only [zero_div,zero_mul,div_inv_eq_mul,div_mul_cancel₀ _ hp.ne'] at hi
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp
    simpa only [negNSlope,div_eq_mul_inv,Pi.neg_apply] using hi.neg.const_mul (weight q 0 z)
  rw [← intervalIntegral.integral_of_le hr]
  unfold negNSlope uTerm
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_div (deriv (N q)) hp.ne',h.2]
  simp only [weight,smul_eq_mul,Real.rpow_zero]
  ring

/-- In Tonelli the section integrals are measurable by absolute continuity
of N. Their Beta weight is integrable and N is bounded by b. -/
theorem u_from_absolute (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : 0 ≤ r) :
    IntegrableOn (uTerm q r) (Ioo 0 1) := by
  have hw := (weight_integrable hq.2 (show -1 < q by linarith [hq.1])).integrable
  have hc : ContinuousOn (fun z : ℝ => N q (r/z^q)) (Ioo 0 1) := by
    rcases hr.eq_or_lt with h|h
    · subst r; simp only [zero_div]; exact continuousOn_const
    intro z hz
    have hp := Real.rpow_pos_of_pos hz.1 q
    have hd : ContinuousAt (fun y : ℝ => r/y^q) z :=
      continuousAt_const.div (continuousAt_id.rpow_const (Or.inl hz.1.ne')) hp.ne'
    exact (((branches_absolute hq).1.continuousAt (div_pos h hp)).comp (f := fun y : ℝ => r/y^q) hd).continuousWithinAt
  apply (hw.mul_const (b q)).mono'
    (hw.aestronglyMeasurable.mul (hc.aestronglyMeasurable measurableSet_Ioo))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact u_bound hq.1 hq.2 r hz
theorem negNSlope_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : 0 ≤ r) :
    Integrable (Function.uncurry (negNSlope q))
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioc 0 r))) := by
  have hm : Measurable (deriv (N q)) := measurable_deriv _
  have hm' : Measurable (Function.uncurry (negNSlope q)) := by
    unfold Function.uncurry negNSlope weight
    fun_prop
  apply (integrable_prod_iff hm'.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact (negNSlope_integral hq hr hz).1
  · apply ((u_from_absolute hq le_rfl).integrable.sub (u_from_absolute hq hr).integrable).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    change uTerm q 0 z - uTerm q r z = ∫ t in Ioc 0 r, ‖negNSlope q z t‖
    rw [← (negNSlope_integral hq hr hz).2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (Real.norm_of_nonneg (negNSlope_nonneg hq hz ht.1)).symm

theorem U_tonelli (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : 0 ≤ r) :
    IntervalIntegrable (negAverage q) volume 0 r ∧
      U q 0 - U q r = ∫ t in (0:ℝ)..r, negAverage q t := by
  have hi := negNSlope_integrable hq hr
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr hi.integral_prod_right,?_⟩
  rw [intervalIntegral.integral_of_le hr]
  unfold negAverage U
  rw [← integral_integral_swap hi,← integral_sub (u_from_absolute hq le_rfl).integrable
    (u_from_absolute hq hr).integrable]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact (negNSlope_integral hq hr hz).2.symm

theorem scaled_L_derivative (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : 0 < r)
    (hz : 0 < z) (hne : r/z^q ≠ b q) :
    HasDerivAt (fun y => y*L q (r/y^q)) (-deriv (N q) (r/z^q)) z := by
  have hp := Real.rpow_pos_of_pos hz q
  have ht := div_pos hr hp
  have hd := (hasDerivAt_const z r).fun_div
    (Real.hasDerivAt_rpow_const (p := q) (Or.inl hz.ne')) hp.ne'
  apply ((hasDerivAt_id' z).mul ((L_extended_diff hq ht hne).hasDerivAt.comp z hd)).congr_deriv
  rw [(N_deriv hq ht hne).deriv,Real.rpow_sub hz,Real.rpow_one]
  simp only [Function.comp_apply]
  field_simp
  ring

end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.U_tonelli
