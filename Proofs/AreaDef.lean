import MaximalSections
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Introduction
variable {p : ℝ} {n : ℕ}
def A (p : ℝ) (a : E n) := sectionVol p a / (volume (ballP (n-1) p)).toReal

theorem normalization (hp : 2 < p) (a : E n) :
    A p a = sectionVol p a / scale n p * G p := by
  rw [A,scale,← div_div,div_mul_cancel₀ _ (G_pos hp).ne']

end Lp.Introduction
end