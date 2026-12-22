import SpaceDensityLaw
import SpaceScaling

/-! An exact product-measure formulation of the fixed-product lemma. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Space
variable {p a b r : ℝ} {m : ℕ} {v : Fin m → ℝ}
    {l : List ℝ} {ν : Measure (E 3)} [IsProbabilityMeasure ν]

def scaledLaw (p a : ℝ) : Measure (E 3) :=
  (densityLaw (vector p 1)).map (fun x => a • x)

def groupLaw (p : ℝ) : List ℝ → ℝ → Measure (E 3)
  | [], a => scaledLaw p a
  | c::l, a => sumLaw (scaledLaw p a) (groupLaw p l c)

theorem scaledLaw_eq (hp : 2 < p) (ha : 0 < a) :
    densityLaw (vector p a) = scaledLaw p a := by
  ext s hs
  have hm : Measurable (fun x : E 3 => a • x) := by fun_prop
  rw [scaledLaw,Measure.map_apply hm hs,densityLaw_set (vector_valid hp ha) hs,
    densityLaw_set (vector_valid hp one_pos) (hm hs),preimage_scale hs hp ha]

theorem groupLaw_eq (hp : 2 < p) (ha : 0 < a) (hl : ∀ x ∈ l, 0 < x) :
    densityLaw (block p l a) = groupLaw p l a := by
  induction l generalizing a with
  | nil => exact scaledLaw_eq hp ha
  | cons c l ih =>
    rw [List.forall_mem_cons] at hl
    rw [block,groupLaw,convolve_law (vector_valid hp ha) (block_ok hp hl.1 hl.2).1
      (vector_unit hp ha),scaledLaw_eq hp ha,ih hl.1 hl.2]

def weightedSumLaw (p : ℝ) (ν : Measure (E 3)) (v : Fin m → ℝ) (a b : ℝ) :=
  sumLaw ν (groupLaw p (List.ofFn v ++ [b]) a)

theorem sumDensity_law_any (hp : 2 < p) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ i, 0 < v i) :
    densityLaw (sumDensity p ν v a b) = weightedSumLaw p ν v a b := by
  have hi := (small_pair hp ha hb hv).1
  have hl : ∀ t ∈ List.ofFn v ++ [b], 0 < t :=
    List.forall_mem_append.mpr ⟨pos_scales hv,by simp [hb]⟩
  rw [sumDensity,weightedSumLaw,average_law hi,groupLaw_eq hp ha hl]

theorem sumDensity_law (h : RotationInvariant ν) (hp : 2 < p) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ i, 0 < v i) :
    Valid (sumDensity p ν v a b) ∧ (∫ x, sumDensity p ν v a b x) = 1 ∧
      densityLaw (sumDensity p ν v a b) = weightedSumLaw p ν v a b := by
  obtain ⟨hi,hu⟩ := sumDensity_valid h hp ha hb hv
  exact ⟨hi,hu,sumDensity_law_any hp ha hb hv⟩

end Lp.Space
end
#print axioms Lp.Space.sumDensity_law
