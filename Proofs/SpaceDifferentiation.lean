import SpaceConv
import SpaceProjection

/-! First marginal of a continuous radial density on Euclidean three-space. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Space
variable {F : E 3 → ℝ}

def primitive (F : E 3 → ℝ) (x : ℝ) :=
  π * ((∫ u in Ioi (0:ℝ), kernel F u) - ∫ u in (0:ℝ)..x, kernel F u)

theorem prim_diff (hc : Continuous F) (x : ℝ) :
    HasDerivAt (primitive F) (-π*kernel F x) x := by
  have h := kernel_cont hc
  have hd := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable (0:ℝ) x)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  convert (hd.const_sub (∫ u in Ioi (0:ℝ), kernel F u)).const_mul π using 1
  ring

theorem primitive_from_radial (hc : Continuous F) (hr : IsRadial F) (h₁ : (∫ u, F u) = 1) (t : ℝ) :
    marginal F t = primitive F (t^2) := by
  have hi : IntegrableOn (kernel F) (Ioi 0) := by
    have h₀ : IntegrableOn (kernel F) (Icc 0 1) := (kernel_cont hc).integrableOn_Icc
    have h := h₀.union (tail_integrable (integrable_of_unit h₁) hr zero_lt_one)
    exact h.mono_set (by intro x hx; rcases le_or_gt x 1 with he|he; exact Or.inl ⟨le_of_lt hx,he⟩; exact Or.inr he)
  have h := setIntegral_union (μ := volume) (Ioc_disjoint_Ioi_same (a := (0:ℝ)) (b := t^2))
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi (sq_nonneg t)))
  rw [Ioc_union_Ioi_eq_Ioi (sq_nonneg t),← intervalIntegral.integral_of_le (sq_nonneg t)] at h
  rw [projection hr,primitive,h]
  ring

theorem diff_from_radial (hc : Continuous F) (hr : IsRadial F) (h₁ : (∫ u, F u) = 1) (t : ℝ) :
    HasDerivAt (marginal F) (t * (-2*π*kernel F (t^2))) t := by
  rw [funext (primitive_from_radial hc hr h₁)]
  convert (prim_diff hc (t^2)).comp t ((hasDerivAt_id' t).pow 2) using 1
  ring

theorem second_from_radial (hc : Continuous F) (hr : IsRadial F) (h₁ : (∫ u, F u) = 1) :
    HasDerivAt (deriv (marginal F)) (-2*π*F 0) 0 := by
  let f := fun t : ℝ => -2*π*kernel F (t^2)
  have hc' : Continuous f := continuous_const.mul ((kernel_cont hc).comp (continuous_id.pow 2))
  have he : deriv (marginal F) = fun t => t * f t :=
    funext fun t => (diff_from_radial hc hr h₁ t).deriv
  have hz : f 0 = -2*π*F 0 := by
    have hk := radial_kernel hr 0
    simpa only [f,norm_zero] using congrArg (fun y => -2*π*y) hk.symm
  rw [he,← hz]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply ((hc'.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h₀ : x ≠ 0 := hx
  rw [smul_eq_mul,zero_add,zero_mul,sub_zero,inv_mul_cancel_left₀ h₀]

theorem root_marginal_from_radial (hc : Continuous F) (hr : IsRadial F)
    (h₁ : (∫ u, F u) = 1) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivWithinAt (fun t => marginal F (√t))
      (-π * F (pt (√y) 0)) (Ici 0) y := by
  apply (prim_diff hc y).hasDerivWithinAt.congr
  · intro t ht
    exact (primitive_from_radial hc hr h₁ _).trans (congrArg (primitive F) (sq_sqrt ht))
  · exact (primitive_from_radial hc hr h₁ _).trans (congrArg (primitive F) (sq_sqrt hy))

theorem marginal_primitive (hf : Valid F) (t : ℝ) :
    marginal F t = primitive F (t^2) := by
  have hi := (projection_int hf.rad 0).mp (hf.slice 0)
  norm_num at hi
  have h := setIntegral_union (μ := volume) (Ioc_disjoint_Ioi_same (a := (0:ℝ)) (b := t^2))
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi (sq_nonneg t)))
  rw [Ioc_union_Ioi_eq_Ioi (sq_nonneg t),← intervalIntegral.integral_of_le (sq_nonneg t)] at h
  rw [projection hf.rad,primitive,h]
  ring

theorem marginal_diff (hf : Valid F) (t : ℝ) :
    HasDerivAt (marginal F) (t * (-2*π*kernel F (t^2))) t := by
  rw [funext (marginal_primitive hf)]
  convert (prim_diff hf.cont (t^2)).comp t ((hasDerivAt_id' t).pow 2) using 1
  ring

theorem marginal_second (hf : Valid F) :
    deriv (deriv (marginal F)) 0 = -2*π*F 0 := by
  let f := fun t : ℝ => -2*π*kernel F (t^2)
  have hc : Continuous f := continuous_const.mul ((kernel_cont hf.cont).comp (continuous_id.pow 2))
  have he : deriv (marginal F) = fun t => t * f t :=
    funext fun t => (marginal_diff hf t).deriv
  have hz : f 0 = -2*π*F 0 := by
    have hk := radial_kernel hf.rad 0
    simpa only [f,norm_zero] using congrArg (fun y => -2*π*y) hk.symm
  rw [he,← hz]
  apply HasDerivAt.deriv
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h₀ : x ≠ 0 := hx
  rw [smul_eq_mul,zero_add,zero_mul,sub_zero,inv_mul_cancel_left₀ h₀]

theorem radial_strict (hf : Valid F)
    (hv : StrictConvexOn ℝ (Ici 0) (fun y => marginal F (√y))) :
    ∀ x y : E 3, ‖x‖ < ‖y‖ → F y < F x := by
  have hv' : StrictConvexOn ℝ (Ici 0) (primitive F) := by
    apply hv.congr
    intro y hy
    change marginal F (√y) = primitive F y
    rw [marginal_primitive hf,Real.sq_sqrt (show 0 ≤ y from hy)]
  have hm := hv'.strictMonoOn_deriv (fun t _ => (prim_diff hf.cont t).differentiableAt)
  intro x y h
  have hh := hm (show ‖x‖^2 ∈ Ici (0:ℝ) from mem_Ici.mpr (sq_nonneg ‖x‖))
    (show ‖y‖^2 ∈ Ici (0:ℝ) from mem_Ici.mpr (sq_nonneg ‖y‖)) (by nlinarith [norm_nonneg x])
  rw [(prim_diff hf.cont _).deriv,(prim_diff hf.cont _).deriv,
    ← radial_kernel hf.rad,← radial_kernel hf.rad] at hh
  exact lt_of_mul_lt_mul_left (by linarith only [hh] : π*F y < π*F x) Real.pi_pos.le

end Lp.Space
end
#print axioms Lp.Space.marginal_second
#print axioms Lp.Space.radial_strict
