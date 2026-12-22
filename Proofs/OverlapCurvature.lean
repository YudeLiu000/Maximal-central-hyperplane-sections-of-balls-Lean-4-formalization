import Restore5Inputs

noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Lp.Overlap

variable {q r z s t : ℝ}


theorem twice_differentiable (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (deriv (U q)) r ∧ DifferentiableAt ℝ (deriv (V q)) r := by
  exact Manuscript.twice_differentiable hq hr

/-- The critical point comparison in terms of the separate first and second derivatives. -/
theorem overlap_curvature (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (he : deriv (U q) r = deriv (V q) r) :
    deriv (deriv (U q)) r < deriv (deriv (V q)) r := by
  exact Manuscript.overlap_curvature hq hr he

end Lp.Overlap
end

#print axioms Lp.Overlap.twice_differentiable
#print axioms Lp.Overlap.overlap_curvature
