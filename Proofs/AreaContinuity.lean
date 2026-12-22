import SectionContinuity
import ExactArea

/-!
# Regularity of the normalized volume in the preliminaries

The normal is allowed to vary in an open neighborhood of the sphere.
This gives a continuous ambient differential, with the derivative on the
sphere obtained by restriction to tangent directions.
-/

noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Introduction
variable {n : ℕ} {p : ℝ}

theorem ball_volume_cont (k : ℕ) (hp : 0 < p) :
    ContinuousAt (fun t : ℝ => (volume (ballP k t)).toReal) p := by
  have hΓ {x : ℝ} (hx : 0 < x) : ContinuousAt Gamma x := by
    apply DifferentiableAt.continuousAt (𝕜 := ℝ)
    apply Real.differentiableAt_Gamma
    intro m
    exact ne_of_gt (lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg m)) hx)
  have hv : ContinuousAt (fun t : ℝ => 1/t) p :=
    continuousAt_const.div continuousAt_id hp.ne'
  have h₁ : 0 < 1/p+1 := by positivity
  have h₂ : 0 < 1+(k:ℝ)*(1/p) := by positivity
  have hr : ContinuousAt (fun t : ℝ => 1/t + 1) p := hv.add continuousAt_const
  have hs : ContinuousAt (fun t : ℝ => 1+(k:ℝ)*(1/t)) p :=
    continuousAt_const.add (continuousAt_const.mul hv)
  have hu : ContinuousAt (fun t : ℝ => 2 * Gamma (1/t+1)) p :=
    continuousAt_const.mul ((hΓ h₁).comp_of_eq hr rfl)
  have hw : ContinuousAt (fun t : ℝ => Gamma (1+(k:ℝ)*(1/t))) p :=
    (hΓ h₂).comp_of_eq hs rfl
  apply ((hu.pow k).div hw (Real.Gamma_pos_of_pos h₂).ne').congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hp] with r hr
  simpa only [one_div_one_div] using Density.ball_volume_formula k (one_div_pos.mpr hr)

/-- Joint continuity at all nonzero normals, for every positive exponent. -/
theorem A_joint {a : E n} (ha : a ≠ 0) (hp : 0 < p) :
    ContinuousAt (fun z : E n × ℝ => A z.2 z.1) (a,p) := by
  by_cases h : 2 < p
  · exact Layers.LocalArea.A_joint ha h
  have hb : ContinuousAt (fun z : E n × ℝ => (volume (ballP (n-1) z.2)).toReal) (a,p) :=
    (ball_volume_cont (n-1) hp).comp_of_eq continuousAt_snd rfl
  exact (SmoothVolume.section_joint ha hp).div hb (ballVolume_pos _ hp).ne'

/-- Continuous differentiability, with no condition on the individual coordinates. -/
theorem A_C1 {a : E n} (ha : a ≠ 0) (hp : 2 ≤ p) :
    ContDiffAt ℝ 1 (A p) a := by
  rcases hp.eq_or_lt with _ | he
  · exact (SmoothVolume.section_C1 ha hp).div_const (volume (ballP (n-1) p)).toReal
  exact Layers.LocalArea.A_C1 ha he

theorem A_derivative_cont {a : E n} (ha : a ≠ 0) (hp : 2 ≤ p) :
    ContinuousAt (fderiv ℝ (A p)) a := by
  have hd : ContDiffAt ℝ 0 (fderiv ℝ (A p)) a := (A_C1 ha hp).fderiv_right (by norm_num)
  exact hd.continuousAt

private theorem sphere_ne {a : E n} (ha : a ∈ Metric.sphere (0 : E n) 1) : a ≠ 0 := by
  rw [Metric.mem_sphere, dist_zero_right] at ha
  exact norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)

/-- The two-parameter assertion on the sphere in the preliminaries. -/
theorem A_continuous_sphere (n : ℕ) :
    ContinuousOn (fun z : E n × ℝ => A z.2 z.1)
      (Metric.sphere (0 : E n) 1 ×ˢ Ioi (2:ℝ)) := by
  intro z hz
  exact (Layers.LocalArea.A_joint (sphere_ne hz.1) hz.2).continuousWithinAt

theorem A_C1_sphere (n : ℕ) (hp : 2 ≤ p) :
    ContDiffOn ℝ 1 (A p) (Metric.sphere (0 : E n) 1) :=
  fun _ ha => (A_C1 (sphere_ne ha) hp).contDiffWithinAt

/-- Passing to squared coordinates on the positive orthant. -/
theorem A_C1_squared (hn : 0 < n) (hp : 2 ≤ p) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    ContDiffAt ℝ 1 (fun y => A p (roots y)) x := by
  have hne : roots x ≠ 0 := by
    let i : Fin n := ⟨0,hn⟩
    intro he
    have h : √(x i) = 0 := congrArg (fun v : E n => v i) he
    exact (Real.sqrt_pos.mpr (hx i)).ne' h
  exact (A_C1 hne hp).comp x (SmoothVolume.roots_C1 hx)

theorem A_derivative_cont_squared (hn : 0 < n) (hp : 2 ≤ p)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    ContinuousAt (fderiv ℝ (fun y => A p (roots y))) x := by
  have hd : ContDiffAt ℝ 0 (fderiv ℝ (fun y => A p (roots y))) x :=
    (A_C1_squared hn hp hx).fderiv_right (by norm_num)
  exact hd.continuousAt

end Lp.Introduction
end
#print axioms Lp.Introduction.A_continuous_sphere
#print axioms Lp.Introduction.A_C1_sphere
#print axioms Lp.Introduction.A_derivative_cont
#print axioms Lp.Introduction.A_derivative_cont_squared

