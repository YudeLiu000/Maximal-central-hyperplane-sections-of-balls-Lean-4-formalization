import MomentConvexity

/-!
# Background statements in the original manuscript, lines 101–106 and 276–278

The Euclidean congruence and the monotonicity of θ are proved below.
The definitions below state four references in the paper. CitedCube,
CitedCoordinate and CitedConcavity provide independent proofs. The
classification uses none of these background theorems as assumptions.
-/

noncomputable section
open MeasureTheory Set Real
open scoped RealInnerProductSpace ENNReal

namespace Lp.Cited

variable {n : ℕ}

/-- At p = 2 the defining coordinate sum is the squared Euclidean norm. -/
theorem mem_slice_two (a : E n) (x : plane a) :
    x ∈ slice 2 a ↔ ‖x‖ ^ 2 ≤ 1 := by
  change (∑ i, |(x : E n) i| ^ (2 : ℝ)) ≤ 1 ↔ ‖(x : E n)‖ ^ 2 ≤ 1
  simp only [norm_sq, Real.rpow_two, sq_abs]

/-- Line 101. A linear isometry between the two central hyperplanes maps
one entire section onto the other. Any two nonzero normals are allowed. -/
theorem euclidean_sections_congruent {a b : E n} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ f : plane a ≃ₗᵢ[ℝ] plane b, f '' slice 2 a = slice 2 b := by
  let c := ‖a‖ / ‖b‖
  have hc : 0 < c := div_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
  have he : ‖a‖ = ‖c • b‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    exact (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hb)).symm
  let e := flipPlane a (c • b)
  have hp : plane (e a) = plane b := by
    rw [show e a = c • b from flip_normal he]
    ext x
    change ⟪c • b, x⟫ = 0 ↔ ⟪b, x⟫ = 0
    rw [real_inner_smul_left, mul_eq_zero, or_iff_right hc.ne']
  have h : Nonempty (plane a ≃ₗᵢ[ℝ] plane b) := by
    rw [← hp]
    exact ⟨planeMap e a⟩
  obtain ⟨f⟩ := h
  refine ⟨f, ?_⟩
  have hm (x : plane a) : f x ∈ slice 2 b ↔ x ∈ slice 2 a := by
    rw [mem_slice_two, mem_slice_two, f.norm_map]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hm x).mpr hx
  intro hy
  exact ⟨f.symm y, (hm _).mp (by simpa using hy), f.apply_symm_apply _⟩

/-- Equal volumes follow from the congruence and the Euclidean measures
on the hyperplanes. -/
theorem euclidean_section_volume_eq {a b : E n} (ha : a ≠ 0) (hb : b ≠ 0) :
    sectionVol 2 a = sectionVol 2 b := by
  obtain ⟨f, hf⟩ := euclidean_sections_congruent ha hb
  have hp : f.toMeasurableEquiv ⁻¹' slice 2 b = slice 2 a := by
    rw [← hf]
    exact Set.preimage_image_eq _ f.injective
  change (volume (slice 2 a)).toReal = (volume (slice 2 b)).toReal
  rw [← hp, ← f.toMeasurableEquiv.measurableEmbedding.map_apply,
    LinearIsometryEquiv.coe_toMeasurableEquiv, f.measurePreserving.map_eq]

/-- The cube at p = ∞ is defined directly by its coordinate inequalities. -/
def cube (n : ℕ) : Set (E n) := {x | ∀ i, |x i| ≤ 1}

/-- Intrinsic Euclidean volume of a central section of the cube. -/
def cubeSectionVol (a : E n) : ℝ≥0∞ :=
  volume {x : plane a | (x : E n) ∈ cube n}

/-- Lines 102–103, Ball. Proved in CitedCube. By Lp.perp_iff,
the plane of diag n 2 is exactly the hyperplane x₁ + x₂ = 0. -/
def BallCubeMaximal : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ a : E n, a ≠ 0 →
    cubeSectionVol a ≤ cubeSectionVol (diag n 2)

/-- The normal used for the i-th coordinate hyperplane cuts out xᵢ = 0. -/
theorem coordinate_plane_iff (i : Fin n) (x : E n) :
    x ∈ plane (EuclideanSpace.single i (1 : ℝ)) ↔ x i = 0 := by
  change ⟪EuclideanSpace.single i (1 : ℝ), x⟫ = 0 ↔ x i = 0
  simp [PiLp.inner_apply, EuclideanSpace.single_apply, RCLike.inner_apply]

/-- Every coordinate hyperplane gives a maximal section. The index i
ranges over all axes in every positive dimension. Maximizes compares
intrinsic section volumes over all unit normals. -/
def CoordinateSectionsMaximal (p : ℝ) : Prop :=
  ∀ (n : ℕ) (i : Fin n), Maximizes p (EuclideanSpace.single i (1 : ℝ))

/-- Lines 104–105, Meyer and Pajor. Proved in CitedCoordinate. -/
def MeyerPajor : Prop :=
  ∀ p ∈ Ico (1 : ℝ) 2, CoordinateSectionsMaximal p

/-- Lines 105–106, Caetano and Barthe. Proved in CitedCoordinate. -/
def CaetanoBarthe : Prop :=
  ∀ p ∈ Ioo (0 : ℝ) 1, CoordinateSectionsMaximal p

/-- Lines 276–278. The manuscript proves the stronger strict monotonicity
on the closed interval in its moment lemma. -/
theorem theta_decreasing :
    AntitoneOn Arc.Fourier.theta (Icc (0 : ℝ) (1/2)) :=
  Moments.theta_strict.antitoneOn

/-- Lines 276–278, Brazitikos and Eskenazis, Lemma 8. The concavity
claim in q is proved in CitedConcavity. The function is
the same θ as in the moment lemma, including both endpoint values. -/
def BrazitikosEskenazisConcavity : Prop :=
  ConcaveOn ℝ (Icc (0 : ℝ) (1/2)) Arc.Fourier.theta

end Lp.Cited
end

#print axioms Lp.Cited.euclidean_sections_congruent
#print axioms Lp.Cited.euclidean_section_volume_eq
#print axioms Lp.Cited.coordinate_plane_iff
#print axioms Lp.Cited.theta_decreasing

