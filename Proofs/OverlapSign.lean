import ThreeMinimum
import ExactSign
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Lp.Overlap
variable {p : ℝ}

theorem overlap_sign_interval (hp : 2 < p) :
    ∃ c d : ℝ, 0 ≤ c ∧ c < d ∧ d < b (1/p) ∧
      {r : ℝ | 0 < r ∧ V (1/p) r < U (1/p) r} = Ioo c d := by
  have h := Arc.three_integral_data hp
  have ho := Manuscript.unconditionalOverlapData (reciprocal hp)
  exact Arc.positive_interval_exact ho.cutoff ho.pos ho.vanish ho.cont h.integrable
    (Arc.zero_moment h) (Arc.positive_ordConnected ho)

end Lp.Overlap
end

#print axioms Lp.Overlap.overlap_sign_interval

