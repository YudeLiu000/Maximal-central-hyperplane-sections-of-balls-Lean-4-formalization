import SpaceRemainder

/-! # Orthogonal invariance of decreasing radial laws -/
noncomputable section
open Set Real MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace Lp.Space
open Layers

variable {μ : Measure (E 3)}

theorem RadialRemainder.invariant (h : RadialRemainder μ) (e : E 3 ≃ₗᵢ[ℝ] E 3) :
    MeasurePreserving e μ μ := by
  have hm := e.continuous.measurable
  refine ⟨hm,?_⟩
  rcases h with h|⟨F,_,ha,he⟩
  · rw [h,Measure.map_dirac hm,map_zero]
  rw [he]
  ext s hs
  rw [Measure.map_apply hm hs,withDensity_apply _ (hm hs),withDensity_apply _ hs]
  have hp : MeasurePreserving e := e.measurePreserving
  have h₁ := hp.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun u => ENNReal.ofReal (F u)) s
  have h₂ (u : E 3) : F (e u) = F u := ha.radial (e u) u (e.norm_map u)
  simp only [h₂] at h₁
  exact h₁

end Lp.Space
end
#print axioms Lp.Space.RadialRemainder.invariant
