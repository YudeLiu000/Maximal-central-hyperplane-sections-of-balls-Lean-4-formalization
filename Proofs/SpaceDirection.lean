import SpaceSpherical

/-! # Projection onto an arbitrary line -/
noncomputable section
open Set Real MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace Lp.Space
open Layers

variable {F : E 3 → ℝ} {μ : Measure (E 3)} {a : E 3}

theorem RadialRemainder.unit_projection (h : RadialRemainder μ) (ha : ‖a‖ = 1) :
    μ.map (fun x => ⟪a,x⟫) = firstCoord μ := by
  let u : E 3 := EuclideanSpace.single 0 (1:ℝ)
  let e := flipPlane a u
  have he : e a = u := flip_normal (by simp [u,ha])
  have hm : (fun x : E 3 => ⟪a,x⟫) = (fun x : E 3 => x 0) ∘ e := by
    funext x
    rw [← e.inner_map_map,he]
    simp [u,EuclideanSpace.inner_single_left]
  rw [hm,← Measure.map_map (show Measurable (fun x : E 3 => x 0) by fun_prop) e.continuous.measurable,(h.invariant e).map_eq]
  rfl

theorem radial_projection [IsProbabilityMeasure μ] (hn : ∀ u, 0 ≤ F u) (ha : RadialAnti F)
    (he : μ = volume.withDensity (fun u => ENNReal.ofReal (F u))) (hu : ‖a‖ = 1) :
    RadialMarginal (μ.map (fun x => ⟪a,x⟫)) (tailProfile F) := by
  have h : RadialRemainder μ := Or.inr ⟨F,hn,ha,he⟩
  rw [h.unit_projection hu]
  exact represented_marginal hn ha he

/-- A radial representative can be arbitrary at the origin and nonnegative
only almost everywhere. The positive part represents exactly the same law. -/
theorem RadialRemainder.of_representative (ha : RadialAnti F)
    (he : μ = volume.withDensity (fun u => ENNReal.ofReal (F u))) :
    RadialRemainder μ := by
  let f := fun u => max (F u) 0
  refine Or.inr ⟨f,fun _ => le_max_right _ _,
    fun _ _ hx hxy => max_le_max (ha _ _ hx hxy) le_rfl,?_⟩
  rw [he]
  congr 1
  funext x
  simp [f]

theorem RadialRemainder.from_radii {f : ℝ → ℝ} (ha : AntitoneOn f (Ioi 0))
    (he : μ = volume.withDensity (fun u : E 3 => ENNReal.ofReal (f ‖u‖))) :
    RadialRemainder μ :=
  RadialRemainder.of_representative (F := fun u => f ‖u‖)
    (fun _ _ hu huv => ha hu (hu.trans_le huv) huv) he

end Lp.Space
end
#print axioms Lp.Space.radial_projection
#print axioms Lp.Space.RadialRemainder.from_radii
