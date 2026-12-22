import SpaceAverage

/-! In three dimensions half turns about lines act transitively on spheres.
Averaging small balls then identifies the Borel measure, atoms included. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace Lp.Space

def RotationInvariant (ν : Measure (E 3)) : Prop :=
  ∀ e : E 3 ≃ₗᵢ[ℝ] E 3, LinearMap.det e.toLinearMap = 1 → MeasurePreserving e ν ν

private theorem normal_dimension {x : E 3} (hx : x ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ {x})ᗮ = 2 := by
  have h := (Submodule.span ℝ {x}).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hx,finrank_euclideanSpace_fin] at h
  omega

private theorem half_turn_det {x : E 3} (hx : x ≠ 0) :
    LinearMap.det (Submodule.span ℝ {x}).reflection.toLinearMap = 1 := by
  rw [Submodule.det_reflection,normal_dimension hx]
  norm_num

theorem rotation_transitive {x y : E 3} (h : ‖x‖ = ‖y‖) :
    ∃ e : E 3 ≃ₗᵢ[ℝ] E 3, LinearMap.det e.toLinearMap = 1 ∧ e x = y := by
  by_cases hxy : x + y = 0
  · have hy : y = -x := eq_neg_of_add_eq_zero_left ((add_comm y x).trans hxy)
    by_cases hx : x = 0
    · refine ⟨LinearIsometryEquiv.refl ℝ (E 3),?_,?_⟩
      · change LinearMap.det (LinearMap.id : E 3 →ₗ[ℝ] E 3) = 1
        exact LinearMap.det_id
      simp [hx,hy]
    have hnb : (Submodule.span ℝ {x})ᗮ ≠ ⊥ := by
      intro he
      have hd := normal_dimension hx
      rw [he] at hd
      simp at hd
    obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnb
    refine ⟨(Submodule.span ℝ {u}).reflection,half_turn_det hne,?_⟩
    have hux : inner ℝ u x = 0 := by
      rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu
    simp [Submodule.reflection_singleton_apply,hux,hy]
  exact ⟨flipPlane x y,half_turn_det hxy,flip_normal h⟩

variable {μ ν : Measure (E 3)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem ball_average_swap (μ : Measure (E 3)) [IsFiniteMeasure μ]
    (V : Set (E 3)) (r : ℝ) :
    (∫⁻ x, volume (ball x r ∩ V) ∂μ) = ∫⁻ y in V, μ (ball y r) := by
  let D := {p : E 3 × E 3 | dist p.1 p.2 < r}
  have hd : MeasurableSet D :=
    (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  have hs (x : E 3) : Prod.mk x ⁻¹' D = ball x r := by
    ext y
    exact (show dist x y < r ↔ dist y x < r by rw [dist_comm])
  have ht (y : E 3) : (fun x => (x,y)) ⁻¹' D = ball y r := rfl
  have he := (Measure.prod_apply (μ := μ) (ν := volume.restrict V) hd).symm.trans
    (Measure.prod_apply_symm hd)
  simpa only [hs,ht,Measure.restrict_apply measurableSet_ball] using he

private theorem le_of_equal_balls (h : ∀ x r, μ (ball x r) = ν (ball x r)) :
    μ ≤ ν := by
  intro A
  rw [A.measure_eq_iInf_isOpen ν]
  simp only [le_iInf_iff]
  intro U ha ho
  apply (measure_mono (μ := μ) ha).trans
  rw [ho.measure_eq_iSup_isCompact μ]
  simp only [iSup_le_iff]
  intro K hku hk
  obtain ⟨δ,hδ,hsub⟩ := hk.exists_thickening_subset_open ho hku
  let r := δ/2
  have hr : 0 < r := half_pos hδ
  let V := thickening r K
  let B := volume (ball (0 : E 3) r)
  apply (ENNReal.mul_le_mul_left (measure_ball_pos volume (0 : E 3) hr).ne'
    measure_ball_lt_top.ne).mp
  calc
    B * μ K = ∫⁻ x, K.indicator (fun _ => B) x ∂μ := by
      rw [lintegral_indicator hk.measurableSet,setLIntegral_const]
    _ ≤ ∫⁻ x, volume (ball x r ∩ V) ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      by_cases hx : x ∈ K
      · have hs : ball x r ⊆ V := fun y hy => mem_thickening_iff.mpr ⟨x,hx,hy⟩
        rw [indicator_of_mem hx,inter_eq_left.mpr hs,Measure.addHaar_ball_center]
      rw [indicator_of_notMem hx]
      exact zero_le _
    _ = ∫⁻ x, volume (ball x r ∩ V) ∂ν := by
      rw [ball_average_swap,ball_average_swap]
      exact lintegral_congr fun y => h y r
    _ ≤ ∫⁻ x, U.indicator (fun _ => B) x ∂ν := by
      apply lintegral_mono
      intro x
      dsimp only
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact (measure_mono inter_subset_left).trans_eq (Measure.addHaar_ball_center volume x r)
      have hem : ball x r ∩ V = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro y ⟨hy,hv⟩
        obtain ⟨z,hz,hyz⟩ := mem_thickening_iff.mp hv
        have hxy : dist x y < r := by rw [dist_comm]; exact hy
        apply hx
        apply hsub
        exact mem_thickening_iff.mpr ⟨z,hz,(dist_triangle x y z).trans_lt
          ((add_lt_add hxy hyz).trans_eq (add_halves δ))⟩
      rw [indicator_of_notMem hx,hem,measure_empty]
    _ = B * ν U := by rw [lintegral_indicator ho.measurableSet,setLIntegral_const]

theorem RotationInvariant.spherical (h : RotationInvariant ν) : Spherical ν := by
  intro e
  have hm := e.continuous.measurable
  refine ⟨hm,?_⟩
  have he (x : E 3) (r : ℝ) : ν.map e (ball x r) = ν (ball x r) := by
    obtain ⟨g,hg,hgx⟩ := rotation_transitive (e.symm.norm_map x)
    rw [Measure.map_apply hm measurableSet_ball,
      show e ⁻¹' ball x r = ball (e.symm x) r from e.toIsometryEquiv.preimage_ball x r,
      ← (h g hg).measure_preimage (s := ball x r) measurableSet_ball.nullMeasurableSet,
      show g ⁻¹' ball x r = ball (g.symm x) r from g.toIsometryEquiv.preimage_ball x r,
      show g.symm x = e.symm x from g.symm_apply_eq.mpr hgx.symm]
  exact le_antisymm (le_of_equal_balls he) (le_of_equal_balls fun x r => (he x r).symm)

end Lp.Space
end
#print axioms Lp.Space.RotationInvariant.spherical
