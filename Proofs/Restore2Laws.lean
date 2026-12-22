import RadialBeta
import SpatialDensity

/-! Section 2, lines 251–262. Joint tests in both new coordinates,
and the law of the p-th power of the absolute value. -/
noncomputable section
open Real MeasureTheory Set Filter
namespace Lp.Mixing

theorem abs_power_gamma {p : ℝ} (hp : 2 < p) (F : ℝ → ℝ) :
    (∫ x, Layers.f p 1 x * F (|x|^p)) = gammaAvg (1/p) F := by
  exact abs_power_gamma_pos (by linarith) F
end Lp.Mixing
end
#print axioms Lp.Mixing.abs_power_gamma
#print axioms Lp.Mixing.joint_beta_gamma
