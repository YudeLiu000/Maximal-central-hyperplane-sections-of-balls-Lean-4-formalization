import BlockCore

noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Layers
variable {F R : ℝ → ℝ}

theorem from_rate (hf : Nice F) (hd : ∀ t, HasDerivAt F (R t) t)
    (hc : Continuous R) {B : ℝ} (hb : ∀ t, ‖R t‖ ≤ B)
    (hm : StrictMonoOn (fun t => R t / t) (Ioi 0)) :
    ∃ w C, Radial.PairKernel F w C := by
  let w := fun t => -(R t / t)
  have ht : Tendsto w atTop (𝓝 0) := by
    have hv : Tendsto (fun x => ‖w x‖) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := B)).div_atTop tendsto_id)
      · exact Eventually.of_forall fun x => norm_nonneg _
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      rw [show w x = -(R x/x) from rfl,norm_neg,norm_div,Real.norm_of_nonneg hx.le]
      exact div_le_div_of_nonneg_right (hb _) hx.le
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hv
  have hw : StrictAntiOn w (Ioi 0) := fun _ hx _ hy h => neg_lt_neg (hm hx hy h)
  have he (s : ℝ) : -(w |s| * s) = R s := by
    have ho : R s = -R (-s) := by
      have h := (hd (-s)).comp (h := fun x : ℝ => -x) s (hasDerivAt_id' s).neg
      simp only [Function.comp_def,hf.even,mul_neg,mul_one] at h
      exact (hd s).unique h
    rcases lt_trichotomy s 0 with hs|rfl|hs
    · unfold w
      rw [abs_of_neg hs,div_neg,neg_neg,div_mul_cancel₀ _ hs.ne]
      exact ho.symm
    · rw [neg_zero] at ho
      rw [mul_zero,neg_zero]
      linarith
    · unfold w
      rw [abs_of_pos hs,neg_mul,neg_neg,div_mul_cancel₀ _ hs.ne']
  obtain ⟨A,hA⟩ := hf.bound
  refine ⟨w,max A B,hw,?_,ht,?_,?_,?_,?_,fun t => le_max_of_le_left (hA t)⟩
  · exact (hc.continuousOn.div continuousOn_id (fun _ hx => ne_of_gt hx)).neg
  · unfold w
    fun_prop
  · intro s
    rcases (abs_nonneg s).eq_or_lt with h|h
    · rw [← h]
      simp [w]
    by_contra! hneg
    obtain ⟨x,hx,hx'⟩ := ((eventually_gt_atTop |s|).and
      (ht.eventually (lt_mem_nhds hneg))).exists
    exact (hw h (h.trans hx) hx).not_ge (le_of_lt hx')
  · intro s
    rw [he]
    exact hd s
  · intro s
    rw [← norm_neg,he]
    exact le_max_of_le_right (hb s)

end Lp.Layers
end
