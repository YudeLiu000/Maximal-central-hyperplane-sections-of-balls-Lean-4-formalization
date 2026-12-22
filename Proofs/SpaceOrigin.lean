import SpaceAverage
import SpaceDifferentiation

/-! Origin formula after an arbitrary independent spherical displacement. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Space
open Layers
variable {ν : Measure (E 3)} [IsProbabilityMeasure ν] {F : E 3 → ℝ}
  {p a b : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem offset_act {f H : ℝ → ℝ} (hf : Integrable f) (hfc : Continuous f)
    (h : TestControl H) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    offset μ (act f H) = act f (offset μ H) := by
  funext t
  obtain ⟨B,hB⟩ := h.bounded
  have hi := line_rev μ hf hfc.measurable h.cont.measurable hB t
  unfold offset act
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := fun y s => f y * H (t-y+s)) hi]
  simp_rw [show ∀ x y : ℝ, t-x+y = t+y-x by intros; ring]

theorem add_marginal (hp : 2 < p) (ha : 0 < a) (hb : 0 < b)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    offset ν (pairMarginal p μ a b) = pairMarginal p (addLaw ν μ) a b := by
  have h : TestControl (f p b) := ⟨f_cont hp b,_,f_norm hp hb⟩
  change offset ν (act (f p a) (offset μ (f p b))) = _
  rw [offset_act (f_int hp ha) (f_cont hp a) (h.shifted _) ν]
  funext x
  unfold pairMarginal act
  simp_rw [offset_sum _ _ h]

theorem average_origin (hν : Spherical ν) (hf : Valid F)
    (hp : 2 < p) (ha : 0 < a) (hb : 0 < b)
    (he : marginal F = pairMarginal p μ a b) :
    average ν F 0 = originDensity p (addLaw (firstCoord ν) μ) a b := by
  have hm := marginal_second (average_valid hν hf)
  rw [average_marginal hν hf,he,add_marginal hp ha hb] at hm
  rw [originDensity,hm]
  have := Real.pi_pos
  field_simp

theorem average_kernel (hν : Spherical ν) (hf : Valid F)
    (hp : 2 < p) (ha : 0 < a) (hb : 0 < b)
    (he : marginal F = pairMarginal p μ a b) :
    average ν F 0 = K p (addLaw (firstCoord ν) μ) a b / (2*Real.pi) :=
  (average_origin hν hf hp ha hb he).trans (originDensity_eq hp ha hb)

end Lp.Space
end
#print axioms Lp.Space.average_origin
#print axioms Lp.Space.average_kernel
