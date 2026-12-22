import OverlapRatio

/-! # Endpoint regularity of the two beta averages -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Overlap

variable {q x z : ℝ}

theorem minus_at_zero (q : ℝ) : HasDerivAt (minus q) (b q*q) 0 := by
  have hp := ((hasDerivAt_id' (0:ℝ)).const_add 1).rpow_const
    (p := q) (Or.inl (by norm_num))
  have hm := ((hasDerivAt_id' (0:ℝ)).const_sub 1).rpow_const
    (p := q) (Or.inl (by norm_num))
  apply ((hp.sub hm).const_mul ((2:ℝ)^(-q))).congr_deriv
  simp only [b,add_zero,sub_zero,one_rpow]
  rw [sub_eq_add_neg (1:ℝ) q,rpow_add (by norm_num : (0:ℝ) < 2),rpow_one]
  ring

theorem M_origin (hq : q ∈ Ioo (0:ℝ) (1/2)) : ContinuousWithinAt (M q) (Ici 0) 0 := by
  have hq₁ : q < 1 := by linarith [hq.2]
  have hp := mul_pos (zero_lt_one.trans (b_gt hq₁)) hq.1
  have he : L q 0 = 0 :=
    (minus_incr hq.1).injOn (lower hq.1 (left_mem_Icc.mpr zero_le_one)).1
      (left_mem_Icc.mpr zero_le_one) (by rw [minus_zero]; exact
        (lower hq.1 (left_mem_Icc.mpr zero_le_one)).2.1)
  have ht : Tendsto (L q) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hh := ((L_cont hq.1 hq₁).continuousAt (x := 0)).tendsto
      rw [he] at hh
      exact hh.mono_left nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (L_pos hq.1 hq₁ ⟨ht.1,ht.2.trans (b_gt hq₁)⟩).ne'
  rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt]
  have hh := ((hasDerivAt_iff_tendsto_slope.mp (minus_at_zero q)).comp ht).inv₀ hp.ne'
  rw [show M q 0 = (b q*q)⁻¹ by simp [M,one_div]]
  apply hh.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [Function.comp_apply,slope_def_field,minus_zero,sub_zero,sub_zero,
    (lower hq.1 (Ioo_subset_Icc_self ht)).2.1,inv_div,M,if_neg ht.1.ne']

theorem M_continuous (hq : q ∈ Ioo (0:ℝ) (1/2)) : ContinuousOn (M q) (Ici 0) := by
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with rfl|h
  · exact M_origin hq
  exact (M_cont hq.1 (by linarith [hq.2]) h).continuousWithinAt

theorem M_global_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ B : ℝ, ∀ t, 0 ≤ t → ‖M q t‖ ≤ B := by
  have hq₁ : q < 1 := by linarith [hq.2]
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((M_continuous hq).mono (Icc_subset_Ici_self (b := (1:ℝ))))
  refine ⟨max B 1,fun t ht => ?_⟩
  rcases le_or_gt t 1 with ht'|ht'
  · exact (hB t ⟨ht,ht'⟩).trans (le_max_left _ _)
  have h₁ := zero_lt_one.trans ht'
  have he := L_bounds hq.1 hq₁ t
  rw [M,if_neg h₁.ne',norm_div,Real.norm_eq_abs,abs_of_nonneg he.1,Real.norm_eq_abs,abs_of_pos h₁]
  exact ((div_le_one h₁).mpr (he.2.trans ht'.le)).trans (le_max_right _ _)

private theorem V_dominator (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioo 0 1) ∧
      ∀ r, 0 ≤ r → ∀ᵐ z ∂volume.restrict (Ioo 0 1), ‖vTerm q r z‖ ≤ g z := by
  obtain ⟨B,hB⟩ := M_global_bound hq
  have hw := (weight_integrable hq.2 (by linarith [hq.1] : -1 < 3*q-1)).integrable
  refine ⟨_,(hw.const_mul (2*q)).mul_const B,fun r hr => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have hp := mul_pos (mul_pos two_pos hq.1) (weight_pos hq.2 (3*q-1) hz)
  rw [vTerm,norm_mul,Real.norm_eq_abs,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (hB _ (mul_nonneg hr (pow_unit hq.1 hz).1.le)) hp.le

theorem V_continuous (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ContinuousOn (V q) (Ici 0) := by
  obtain ⟨g,hg,he⟩ := V_dominator hq
  have hw := (weight_integrable hq.2 (by linarith [hq.1] : -1 < 3*q-1)).integrable
  intro r hr
  refine continuousWithinAt_of_dominated (μ := volume.restrict (Ioo (0:ℝ) 1)) (F := vTerm q)
    ?_ ?_ hg.integrable ?_
  · apply Eventually.of_forall
    intro x
    have hm : Measurable (fun z : ℝ => M q (x*z^q)) :=
      (M_meas hq.1 (by linarith [hq.2])).comp (by fun_prop : Measurable (fun z : ℝ => x*z^q))
    exact (hw.const_mul (2*q)).aestronglyMeasurable.mul hm.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact he x hx
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have hp := (pow_unit hq.1 hz).1.le
  have hm : MapsTo (fun x : ℝ => x*z^q) (Ici 0) (Ici 0) :=
    fun _ hx => mul_nonneg hx hp
  exact continuousWithinAt_const.mul
    (((M_continuous hq).comp (continuousOn_id.mul continuousOn_const) hm) r hr)

theorem beta_averages (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ContinuousOn (U q) (Ici 0) ∧ ContinuousOn (V q) (Ici 0) ∧
      ∃ B : ℝ, ∀ x ∈ Ici (0:ℝ), |U q x| ≤ B ∧ |V q x| ≤ B := by
  obtain ⟨g,hg,he⟩ := V_dominator hq
  let f := fun z => weight q q z*b q
  have hf : IntegrableOn f (Ioo 0 1) :=
    (weight_integrable hq.2 (by linarith [hq.1] : -1 < q)).integrable.mul_const _
  refine ⟨(U_cont hq.1 hq.2).continuousOn,V_continuous hq,
    max (∫ z in Ioo 0 1, f z) (∫ z in Ioo 0 1, g z),fun x hx => ?_⟩
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  constructor
  · refine le_trans (norm_integral_le_of_norm_le (f := uTerm q x) hf.integrable ?_)
      (le_max_left _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact u_bound hq.1 hq.2 x hz
  exact (norm_integral_le_of_norm_le hg.integrable (he x hx)).trans (le_max_right _ _)

theorem V_positive (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) : 0 < V q x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    have hp := mul_pos (zero_lt_one.trans (b_gt (by linarith [hq.2] : q < 1))) hq.1
    have he : 0 < ∫ z in Ioo (0:ℝ) 1, weight q (3*q-1) z :=
      integral_positive (weight_integrable hq.2 (by linarith [hq.1] : -1 < 3*q-1))
        (fun _ hz => (weight_pos hq.2 _ hz).le) zero_lt_one (Subset.refl _)
        (fun _ hz => weight_pos hq.2 _ hz)
    have hq₀ := hq.1
    simp only [V,vTerm,zero_mul,M,if_true,integral_mul_const,integral_const_mul]
    exact mul_pos (mul_pos (mul_pos two_pos hq₀) he) (one_div_pos.mpr hp)
  exact V_pos hq.1 hq.2 h

end Lp.Overlap
end
