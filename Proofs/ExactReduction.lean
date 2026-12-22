import ThreeArcCritical
import TwoChordConclusion
import SphereLocal
import ExactPairCutoff
import ExactPairValue
import ExactSign
import AppendZero
import ExactArea

/-! Reduction of the classification. Both compactness and stabilization
in dimension use the density representation of the saved manuscript. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp
variable {n : ℕ} {p : ℝ}

theorem maximum_attained (hn : 3 ≤ n) (hp : 2 < p) : ∃ a : E n, Maximizes p a := by
  have hmem (a : E n) : a ∈ Metric.sphere (0 : E n) 1 ↔ ‖a‖ = 1 := by simp
  have hne : (Metric.sphere (0 : E n) 1).Nonempty :=
    ⟨arc n 0, (hmem _).2 (arc_unit (by omega) le_rfl)⟩
  obtain ⟨a,ha,hm⟩ := (isCompact_sphere (0 : E n) 1).exists_isMaxOn hne
    (Layers.LocalArea.sphere_continuous n hp)
  exact ⟨a,(hmem _).mp ha,fun b hb => hm ((hmem _).mpr hb)⟩

theorem padding (hn : 3 ≤ n) (hp : 2 < p) :
    sectionVol p (diag n 2) / scale n p = W 2 (1/p) :=
  AppendZero.diag_padding le_rfl (by omega) hp

theorem arc_by_dimension (hn : 3 ≤ n) (hp : 2 < p) (h : AnalyticInputs)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    sectionVol p (arc n s) < max (sectionVol p (arc n 0)) (sectionVol p (arc n 1)) := by
  rcases hn.eq_or_lt with he|he
  · subst n
    exact Arc.three_interior_original hp hs
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  by_cases hc : m = 2 ∨ s ≤ 1/2
  · exact Arc.Fourier.section_interior hp (by omega) hs hc
  -- The remaining range is the increasing part of the arc.
  exact arc_bound_exact hn (h.arc_estimates hn hp) hs

theorem AnalyticInputs.comparisonData (h : AnalyticInputs) : ComparisonInputs W where
  cont_two := by
    intro q hq
    refine (pairLimit_cont hq.1.le).continuousWithinAt.congr ?_ (W_two_eq hq)
    exact fun _ hx => W_two_eq hx
  origin := pair_origin_strict
  positive := fun _ hq => W_two_positive hq
  cont := by
    intro n hn q hq
    exact (differentiableAt_of_deriv_ne_zero (h.deriv_pos hn q hq).ne').continuousAt.continuousWithinAt
  deriv_pos := h.deriv_pos
  inc_n := h.inc_n
  fourier := h.fourier
  log_deriv := h.log_deriv
  origin_arc := by
    intro q hq
    have hq' : q ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith [hq.1], hq.2⟩
    have hp := q_domain hq'
    obtain ⟨l,g,hl,he,hd,hg,hg'⟩ := h.curvature q hq
    have hw : W 2 q = sectionVol (1/q) (diag 3 2) / scale 3 (1/q) := by
      simpa only [one_div, inv_inv] using (padding (n := 3) le_rfl hp).symm
    have hv : 0 < sectionVol (1/q) (diag 3 2) := by
      exact (div_pos_iff_of_pos_right (scale_pos 3 hp)).mp (hw ▸ W_two_positive hq' : 0 < sectionVol (1/q) (diag 3 2) / scale 3 (1/q))
    refine ⟨l,arcThree q,g,hl,he,hd,hg,hg',?_,?_⟩
    · simp only [arcThree, zero_pow (by decide : 2 ≠ 0), arc_zero, div_self hv.ne']
    intro t ht
    have hs : t^2 ∈ Ioo (0:ℝ) 1 := ⟨pow_pos ht.1 _, by nlinarith [ht.1, ht.2]⟩
    have ha := arc_by_dimension (n := 3) le_rfl hp h hs
    simp only [arc_zero, arc_one] at ha
    have heq : W 2 q * arcThree q t = sectionVol (1/q) (arc 3 (t^2)) / scale 3 (1/q) := by
      rw [hw, arcThree]
      have := (scale_pos 3 hp).ne'
      have := hv.ne'
      field_simp
    rw [heq, hw]
    change _ < max _ (sectionVol (1/q) (diag 3 3) / scale 3 (1/q))
    rcases lt_max_iff.mp ha with hl'|hr'
    · exact lt_max_of_lt_left ((div_lt_div_iff_of_pos_right (scale_pos 3 hp)).mpr hl')
    · exact lt_max_of_lt_right ((div_lt_div_iff_of_pos_right (scale_pos 3 hp)).mpr hr')

theorem AnalyticInputs.comparison (h : AnalyticInputs) : SavedComparison W :=
  ⟨h.comparisonData⟩

/-- Inequality (arc-bound), with the normalization used throughout the manuscript. -/
theorem Introduction.arc_bound_from (hn : 3 ≤ n) (hp : 2 < p) (h : AnalyticInputs)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    Introduction.A p (arc n s) < max (Introduction.A p (diag n 2)) (Introduction.A p (diag n n)) := by
  have hd := ballVolume_pos (n-1) (by linarith : 0 < p)
  have hi := arc_by_dimension hn hp h hs
  rw [arc_zero,arc_one] at hi
  rcases lt_max_iff.mp hi with h0 | h1
  · exact lt_max_of_lt_left (div_lt_div_of_pos_right h0 hd)
  exact lt_max_of_lt_right (div_lt_div_of_pos_right h1 hd)

theorem endpoint_only (hn : 3 ≤ n) (hp : 2 < p) (h : AnalyticInputs)
    {a : E n} (ha : Maximizes p a) : Orbit a (diag n 2) ∨ Orbit a (diag n n) := by
  obtain ⟨s,hs,ho,hmax⟩ := (sphere_global_iff hn hp ha.1).mp ha
  rcases hs.1.eq_or_lt with he|h₀
  · subst s; rw [arc_zero] at ho; exact Or.inl ho
  rcases hs.2.eq_or_lt with he|h₁
  · subst s; rw [arc_one] at ho; exact Or.inr ho
  have htop : ∀ y ∈ Icc (0:ℝ) 1, sectionVol p (arc n y) ≤ sectionVol p (arc n s) :=
    fun _ hy => hmax hy
  exfalso
  have hi := Introduction.arc_bound_from hn hp h (show s ∈ Ioo (0:ℝ) 1 from ⟨h₀,h₁⟩)
  have hv := ballVolume_pos (n-1) (show 0 < p by linarith)
  rw [← arc_zero,← arc_one] at hi
  exact hi.not_ge (max_le
    (div_le_div_of_nonneg_right (htop _ (left_mem_Icc.mpr zero_le_one)) hv.le)
    (div_le_div_of_nonneg_right (htop _ (right_mem_Icc.mpr zero_le_one)) hv.le))

theorem all_bounded (hn : 3 ≤ n) (hp : 2 < p) (h : AnalyticInputs)
    {a : E n} (ha : ‖a‖ = 1) :
    sectionVol p a ≤ max (sectionVol p (diag n 2)) (sectionVol p (diag n n)) := by
  obtain ⟨b, hb⟩ := maximum_attained hn hp
  apply (hb.2 a ha).trans
  -- Both directions of the classification use the same endpoint reduction.
  rcases endpoint_only hn hp h hb with ho | ho
  · rw [ho.volume_eq p]
    exact le_max_left _ _
  rw [ho.volume_eq p]
  exact le_max_right _ _

theorem classification (h : AnalyticInputs) {pn : ℕ → ℝ} {pInf : ℝ}
    (k : Thresholds W pn pInf) (hn : 3 ≤ n) (hp : 2 < p) (a : E n) :
    Maximizes p a ↔
      (p ≤ pn n ∧ Orbit a (diag n n)) ∨ (pn n ≤ p ∧ Orbit a (diag n 2)) := by
  have hd : ‖diag n n‖ = 1 := by
    simpa only [arc_one] using arc_unit (show 2 ≤ n by omega) zero_le_one
  have ht : ‖diag n 2‖ = 1 := by
    simpa only [arc_zero] using arc_unit (show 2 ≤ n by omega) (le_refl (0 : ℝ))
  have h₁ : sectionVol p (diag n 2) ≤ sectionVol p (diag n n) ↔ p ≤ pn n := by
    rw [← div_le_div_iff_of_pos_right (scale_pos n hp), padding hn hp, ← diagonal_identity]
    rw [← not_lt, k.below hn hp, not_lt]
  have h₂ : sectionVol p (diag n n) ≤ sectionVol p (diag n 2) ↔ pn n ≤ p := by
    rw [← div_le_div_iff_of_pos_right (scale_pos n hp), padding hn hp, ← diagonal_identity]
    rw [← not_lt, k.above hn hp, not_lt]
  constructor
  · intro ha
    rcases endpoint_only hn hp h ha with horb | horb
    · exact Or.inr ⟨h₂.mp ((ha.2 _ hd).trans_eq (horb.volume_eq p)),horb⟩
    · exact Or.inl ⟨h₁.mp ((ha.2 _ ht).trans_eq (horb.volume_eq p)),horb⟩
  · rintro (⟨hle,horb⟩|⟨hle,horb⟩)
    · refine ⟨horb.norm_eq.trans hd, fun b hb => ?_⟩
      rw [horb.volume_eq p]
      exact (all_bounded hn hp h hb).trans (max_le (h₁.mpr hle) le_rfl)
    · refine ⟨horb.norm_eq.trans ht, fun b hb => ?_⟩
      rw [horb.volume_eq p]
      exact (all_bounded hn hp h hb).trans (max_le le_rfl (h₂.mpr hle))

/-- Exact statement in unnormalized Euclidean volumes. The final line
identifies the limiting exponent by the limiting section ratio. -/
def ManuscriptTheorem : Prop :=
  ∃ (pn : ℕ → ℝ) (pInf : ℝ),
    (∀ n, 3 ≤ n → 2 < pn n) ∧
    (∀ n, 3 ≤ n → ∀ p, 2 < p →
      (sectionVol p (diag n n) = sectionVol p (diag n 2) ↔ p = pn n)) ∧
    (∀ n, 3 ≤ n → ∀ p, 2 < p → ∀ a : E n,
      Maximizes p a ↔
        (p ≤ pn n ∧ Orbit a (diag n n)) ∨ (pn n ≤ p ∧ Orbit a (diag n 2))) ∧
    StrictMonoOn pn (Ici 3) ∧ Tendsto pn atTop (𝓝 pInf) ∧ 2 < pInf ∧
    (∀ p, 2 < p →
      (Tendsto (fun n => sectionVol p (diag n 2) / sectionVol p (diag n n))
        atTop (𝓝 1) ↔ p = pInf))

/-- Conditional reduction of Theorem 1.1. Inspect AnalyticInputs before use. -/
theorem classification_with_thresholds (h : AnalyticInputs)
    (roots : ∃ (pn : ℕ → ℝ) (pInf : ℝ), Thresholds W pn pInf) : ManuscriptTheorem := by
  obtain ⟨pn, pInf, k⟩ := roots
  refine ⟨pn,pInf,fun _ hn => k.gt_two hn,?_,fun _ hn _ hp => classification h k hn hp,
    k.increasing,k.limit,k.inf_gt_two,?_⟩
  · intro n hn p hp
    rw [← k.tie hn hp, diagonal_identity, ← padding hn hp]
    exact (div_left_inj' (scale_pos n hp).ne').symm
  · intro p hp
    have he : (fun n => sectionVol p (diag n 2) / sectionVol p (diag n n)) =ᶠ[atTop]
        (fun n => W 2 (1/p) / W n (1/p)) := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      rw [diagonal_identity n p, ← padding hn hp, div_div_div_cancel_right₀ (scale_pos n hp).ne']
    exact (tendsto_congr' he).trans (k.ratio hp)

theorem main_of_inputs (h : AnalyticInputs) : ManuscriptTheorem :=
  classification_with_thresholds h h.comparison.thresholds

end Lp
end

/-! ## 12 · 审核入口
main_of_inputs 仍有一个 AnalyticInputs 前提。下列检查不消除此条件。
-/
#print Lp.AnalyticInputs
#print Lp.ManuscriptTheorem
#check Lp.main_of_inputs
#print axioms Lp.maximum_attained
#print axioms Lp.pair_volume
#print axioms Lp.padding
#print axioms Lp.pair_origin_exact
#print axioms Lp.shape_global
#print axioms Lp.arc_bound_exact
#print axioms Lp.exists_thresholds
#print axioms Lp.SavedComparison.toCrossing
#print axioms Lp.Bounds.sharp_of_thresholds
#print axioms Lp.main_of_inputs
