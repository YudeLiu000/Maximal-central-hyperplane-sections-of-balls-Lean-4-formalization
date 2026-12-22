import CapIntegral

/-! Signed layer comparison for an even, decreasing weight. -/
noncomputable section
open Set Real Filter MeasureTheory Topology
namespace Lp.Radial

def layer (w f : ℝ → ℝ) (s t : ℝ) :=
  if 0 < t ∧ t < w |s| then f s else 0

variable {w f : ℝ → ℝ}

theorem layer_integral (hw : ∀ s, 0 ≤ w |s|) (f : ℝ → ℝ) (s : ℝ) :
    (∫ t, layer w f s t) = w |s| * f s := by
  have he : layer w f s = (Ioo 0 (w |s|)).indicator (fun _ => f s) := by
    ext t
    simp [layer,indicator,mem_Ioo]
  rw [he,integral_indicator measurableSet_Ioo,setIntegral_const,
    Real.volume_real_Ioo_of_le (hw s),sub_zero,smul_eq_mul]

theorem layer_int (hw : ∀ s, 0 ≤ w |s|) (hm : Measurable w)
    (hf : Measurable f) (hi : Integrable (fun s => w |s| * f s)) :
    Integrable (Function.uncurry (layer w f)) (volume.prod volume) := by
  have ha : Measurable (Function.uncurry (layer w f)) := by
    unfold Function.uncurry layer
    apply Measurable.ite _ (hf.comp measurable_fst) measurable_const
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hm.comp (by fun_prop : Measurable (fun z : ℝ × ℝ => |z.1|))))
  apply (integrable_prod_iff ha.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with s
    have hh : IntegrableOn (fun _ : ℝ => f s) (Ioo 0 (w |s|)) :=
      integrableOn_const (by simp)
    apply (hh.integrable_indicator measurableSet_Ioo).congr
    filter_upwards with t
    simp [Function.uncurry,layer,indicator,mem_Ioo]
  apply hi.norm.congr
  filter_upwards with s
  rw [norm_mul,Real.norm_of_nonneg (hw s),← layer_integral hw (fun s => ‖f s‖)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [Function.uncurry,layer]
  split <;> simp

theorem positive_slice (hw : StrictAntiOn w (Ioi 0))
    (hf : ∀ a : ℝ, 0 < a → 0 < ∫ s in (-a)..a, f s)
    {a : ℝ} (ha : 0 < a) (ht : 0 < w a) :
    0 < ∫ s, layer w f s (w a) := by
  have he : (fun s => layer w f s (w a)) =ᵐ[volume] (Ioo (-a) a).indicator f := by
    filter_upwards [(show ∀ᵐ s : ℝ, s ≠ 0 by simp [ae_iff])] with s hs
    have hp : |s| ∈ Ioi (0:ℝ) := show 0 < |s| from abs_pos.mpr hs
    have hiff := hw.lt_iff_gt (show a ∈ Ioi (0:ℝ) from ha) hp
    simp only [layer,ht,true_and,hiff,abs_lt,indicator,mem_Ioo]
  rw [integral_congr_ae he,integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show -a ≤ a by linarith)]
  exact hf a ha

theorem positive_layer (hw : StrictAntiOn w (Ioi 0)) (hc : ContinuousOn w (Ioi 0))
    (htop : Tendsto w atTop (𝓝 0)) (hm : Measurable w) (hw₀ : ∀ s, 0 ≤ w |s|)
    (hf : ∀ a : ℝ, 0 < a → 0 < ∫ s in (-a)..a, f s) (hfm : Measurable f)
    (hi : Integrable (fun s => w |s| * f s)) : 0 < ∫ s, w |s| * f s := by
  let F := fun t => ∫ s, layer w f s t
  have h₁ (t : ℝ) (ht : 0 < t) (hs : ∃ r : ℝ, 0 < r ∧ t < w r) : 0 < F t := by
    obtain ⟨r,hr,ht'⟩ := hs
    obtain ⟨R,hR,hR'⟩ := ((eventually_gt_atTop r).and (htop.eventually (gt_mem_nhds ht))).exists
    obtain ⟨a,ha,he⟩ := intermediate_value_Icc' hR.le
      (hc.mono (fun _ hx => hr.trans_le hx.1)) (show t ∈ Icc (w R) (w r) from ⟨le_of_lt hR',ht'.le⟩)
    subst t
    exact positive_slice hw hf (hr.trans_le ha.1) ht
  have h₂ (t : ℝ) : 0 ≤ F t := by
    by_cases hb : 0 < t ∧ ∃ r, 0 < r ∧ t < w r
    · exact (h₁ t hb.1 hb.2).le
    apply integral_nonneg_of_ae
    filter_upwards [(show ∀ᵐ s : ℝ, s ≠ 0 by simp [ae_iff])] with s hs
    rw [layer,if_neg (fun h => hb ⟨h.1,|s|,abs_pos.mpr hs,h.2⟩)]
    exact le_rfl
  have h := layer_int hw₀ hm hfm hi
  have hfi : Integrable F := h.integral_prod_right
  simp_rw [← layer_integral hw₀ f]
  rw [integral_integral_swap h]
  apply (integral_pos_iff_support_of_nonneg h₂ hfi).mpr
  have hp : 0 < w 1 := by
    have h2 := hw₀ 2
    norm_num at h2
    exact h2.trans_lt (hw (show (1:ℝ) ∈ Ioi 0 by norm_num)
      (show (2:ℝ) ∈ Ioi 0 by norm_num) one_lt_two)
  apply ((isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hp))).trans_le
  exact measure_mono (show Ioo (0:ℝ) (w 1) ⊆ Function.support F from
    fun t ht => (h₁ t ht.1 ⟨1,one_pos,ht.2⟩).ne')

end Lp.Radial
end
#print axioms Lp.Radial.positive_layer
