import Restore3Endpoints
import ArcProjection
import Exact3Balance
import Transfer
noncomputable section
open Set Real Filter Topology MeasureTheory
namespace Lp
variable {n : ℕ} {p : ℝ}
end Lp
end

/- The physical derivative and value now occur before the uniform-ball
limit, in Exact3Smooth. -/

#print axioms Lp.average_normalized
#print axioms Lp.Space.physical_width_value
#print axioms Lp.Space.physical_width_derivative
#print axioms Lp.Width.barExt_separation
