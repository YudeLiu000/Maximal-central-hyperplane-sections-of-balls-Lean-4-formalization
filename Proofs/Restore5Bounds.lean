import Restore5Barrier
import OverlapComplete

/-! Initial copy, §5. Feed the manuscript comparisons and the differentiated
overlap integral into the critical-point and overlap theorems. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap.Manuscript

variable {q r x : ℝ}

theorem phi_sub_anti (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    AntitoneOn (fun x => Phi q x - x) (Ioo 0 1) := by
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun t => Phi q t - t) (deriv (Phi q) x-1) x :=
    (phi_analytic_inside hq hx).differentiableAt.hasDerivAt.sub (hasDerivAt_id' _)
  apply StrictAntiOn.antitoneOn
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  rw [interior_Ioo]
  intro x hx
  rw [(hd x hx).deriv]
  exact sub_neg.mpr (phi_deriv_strict hq hx).2

theorem phi_mono (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : 0 < slope0 q) :
    MonotoneOn (Phi q) (Ioo 0 1) := by
  apply StrictMonoOn.monotoneOn
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun _ hx => (phi_analytic_inside hq hx).continuousAt.continuousWithinAt
  rw [interior_Ioo]
  exact fun _ hx => hs.trans (phi_deriv_strict hq hx).1

theorem phi_tangent (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    phi0 q + x*slope0 q ≤ Phi q x := by
  obtain ⟨F,hf,_,_,he⟩ := phi_full_exact hq
  have hc : ContinuousOn (Phi q) (Ico 0 1) :=
    hf.continuousOn.congr (fun _ hy => (he hy.1).symm)
  have hm : StrictMonoOn (fun t => Phi q t-t*slope0 q) (Ico 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (hc.sub (continuousOn_id.mul continuousOn_const))
    rw [interior_Ico]
    intro t ht
    have hd : HasDerivAt (fun u => Phi q u-u*slope0 q)
        (deriv (Phi q) t-1*slope0 q) t :=
      (phi_analytic_inside hq ht).differentiableAt.hasDerivAt.sub
        ((hasDerivAt_id' t).mul_const (slope0 q))
    simp only [id_eq]
    rw [hd.deriv,one_mul]
    exact sub_pos.mpr (phi_deriv_strict hq ht).1
  have hh := hm (left_mem_Ico.mpr zero_lt_one) (Ioo_subset_Ico_self hx) hx.1
  rw [← le_sub_iff_add_le]
  simpa only [show Phi q 0 = phi0 q by simp [Phi],zero_mul,sub_zero] using hh.le

theorem wStar_strict_lower (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    3*w q r < wStar q r := by
  have h₂ : r^2 ∈ Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos hr.1,by nlinarith [hr.1,hr.2]⟩
  have h₁ := mul_lt_mul_of_pos_right (phi_deriv_strict hq h₂).2 (delta_range hq hr).1
  have he := phi_delta_identity hq hr
  unfold delta at h₁ he
  linarith only [h₁,he]

theorem wStar_upper (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    (1+2*slope0 q)*delta q r ≤ 3-wStar q r := by
  have h₂ : r^2 ∈ Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos hr.1,by nlinarith [hr.1,hr.2]⟩
  rw [phi_delta_identity hq hr]
  exact (mul_lt_mul_of_pos_right (by linarith [(phi_deriv_strict hq h₂).1])
    (delta_range hq hr).1).le

theorem delta_strictMono (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictMonoOn (delta q) (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hr => (delta_deriv hq hr).continuousAt.continuousWithinAt) ?_
  intro r hr
  rw [interior_Ioo] at hr
  rw [(delta_deriv hq hr).deriv]
  have hw : w q r < wStar q r := by linarith [w_pos hq hr,wStar_strict_lower hq hr]
  exact div_pos (mul_pos (delta_range hq hr).1 (sub_pos.mpr hw)) hr.1

theorem delta_endpoints (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictMonoOn (delta q) (Ioo 0 1) ∧
    Tendsto (delta q) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (delta q) (𝓝[<] 1) (𝓝 1) :=
  ⟨delta_strictMono hq,delta_limit_exact hq,delta_tendsto hq⟩

/-- Bounds for the clipped argument, using the two one-sided limits
and strict increase. This controls the changes in the truncated integral. -/
theorem delta_between_limits (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioc (0:ℝ) 1) :
    delta q r ∈ Icc (0:ℝ) 1 := by
  rcases hr.2.eq_or_lt with he|hu
  · subst r
    rw [delta_one hq]
    exact right_mem_Icc.mpr zero_le_one
  obtain ⟨hm,h₀,h₁⟩ := delta_endpoints hq
  have ht : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1,hu⟩
  refine ⟨le_of_tendsto h₀ ?_,ge_of_tendsto h₁ ?_⟩
  · filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT hr.1)] with x hx
    exact (hm ⟨hx.1,hx.2.trans hu⟩ ht hx.2).le
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsLT hu)] with x hx
  exact (hm ht ⟨hr.1.trans hx.1,hx.2⟩ hx.1).le

theorem shifted_lower (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    MonotoneOn (shifted q (slope0 q)) (Ioo 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun _ hr => (shifted_deriv hq hr _).continuousAt.continuousWithinAt)
    (fun _ hr => (shifted_deriv hq (interior_subset hr) _).differentiableAt.differentiableWithinAt)
  intro x hx
  have h := interior_subset hx
  rw [(shifted_deriv hq h _).deriv]
  exact mul_nonneg (div_pos h.1 (delta_range hq h).1).le (sub_nonneg.mpr (wStar_upper hq h))

theorem assemble (h : AnalyticIdentities q)
    (hq : q ∈ Ioo (0:ℝ) (1/2)) : CriticalInputs q where
  regular := h.regular
  truncated r hr := ⟨phi_sub_anti hq,loss_integrable hq hr,h.gain_int r hr,
    tangent_integrable hq,tangent_parts hq,h.expansion r hr⟩
  lower_branch hs r hr := ⟨phi_tangent hq,star_mono hq,h.density hs r hr⟩
  upper_branch hs r hr := ⟨phi_mono hq hs,star_diff hq,fun _ hv => (wStar_pos hq hv).le,
    fun _ hv => (wStar_strict_sharp hq hs.le hv).le,h.log_derivative hs r hr,h.parts hs r hr⟩
end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.assemble
