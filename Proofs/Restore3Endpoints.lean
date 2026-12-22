import Restore3Geometry

/-! Section 3, formula (3.6). The two widths on the path are exactly
α exp(-s) and β exp(s), including the case α = β. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Width
variable {p a b R C : ℝ} {k m : ℕ} {d : Fin m → ℝ}

theorem widthintegral_equal (hp : 2 < p) (ha : 0 < a)
    (hd : ∀ i, 0 < d i ∧ d i ≤ a)
    (hR : 0 < R) (hC : 0 < C) (hk : 2 ≤ k) (he : Even k) :
    HasDerivAt (widthPath p a a d (radialMarginal R C k)) 0 0 := by
  obtain ⟨hd',hz⟩ := widthintegral hp ha le_rfl hd hR hC hk he
  have hu (x : ℝ) : ratio p a a x = 1 := by
    simp [ratio,div_self ha.ne']
  simp [contribution,weight,psi,hu,Real.pi_ne_zero] at hz
  simpa only [hz] using hd'.hasDerivAt

end Lp.Width
end
#print axioms Lp.Width.widthPath_explicit
#print axioms Lp.Width.widthintegral
#print axioms Lp.Width.widthintegral_equal
