import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Section 3.6. Folding the signed convolution. Work on the finite interval
[0,v+w+z] because the interval kernel is compactly supported. At points where
the folded mass vanishes no quotient is needed. -/
noncomputable section
open MeasureTheory Set
namespace Lp.Width

variable {v L t : ℝ} {T K Q : ℝ → ℝ}

/-- Folding an odd kernel with support in [-L,L] preserves its zero integral. -/
theorem fold_zero (hv : 0 ≤ v) (hc : Continuous K)
    (ho : ∀ x, K (-x) = -K x) (hs : ∀ x, L ≤ x → K x = 0) :
    (∫ u in (0:ℝ)..v+L, (K (v-u) + K (v+u))) = 0 := by
  have ha : (∫ x in -L..L, K x) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -L) (b := L) K
    simp only [ho, neg_neg, intervalIntegral.integral_neg] at h
    linarith
  have hb : (∫ x in L..v+(v+L), K x) = 0 := by
    rw [← intervalIntegral.integral_zero (a := L) (b := v+(v+L)) (μ := volume) (E := ℝ)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : L ≤ v+(v+L))]
    exact fun x hx => hs x hx.1
  have h₁ : Continuous (fun u => K (v-u)) := hc.comp (continuous_const.sub continuous_id)
  have h₂ : Continuous (fun u => K (v+u)) := hc.comp (continuous_const.add continuous_id)
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_left K, intervalIntegral.integral_comp_add_left K,
      sub_zero, add_zero, show v-(v+L) = -L by ring,
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (-L) L) (hc.intervalIntegrable L _), ha, hb, zero_add]

/-- The hypotheses used by the folding argument. Q may change sign. -/
structure FoldData (T K Q : ℝ → ℝ) (v L t : ℝ) : Prop where
  left : 0 ≤ t
  center : t ≤ v
  width : 0 < L
  tc : Continuous T
  kc : Continuous K
  qc : Continuous Q
  odd : ∀ x, K (-x) = - K x
  support : ∀ x, L ≤ |x| → T x = 0 ∧ K x = 0
  mass : ∀ u : ℝ, 0 ≤ u → |v-u| < L → 0 < T (v-u) + T (v+u)
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, 0 ≤ u → |v-u| < L →
    (K (v-u) + K (v+u)) / (T (v-u) + T (v+u)) ≤ B
  anti : AntitoneOn (fun u => (K (v-u) + K (v+u)) / (T (v-u) + T (v+u)))
    {u : ℝ | 0 ≤ u ∧ |v-u| < L}
  root : ∃ d ∈ Ico v (v+L), (K (v-d) + K (v+d)) / (T (v-d) + T (v+d)) = 0
  pos : 0 < Q t
  order : ∀ ⦃u s : ℝ⦄, 0 ≤ u → u ≤ s → t ≤ s → 0 ≤ Q s → Q s ≤ Q u

theorem FoldData.separate (h : FoldData T K Q v L t) :
    ∃ a b : ℝ, 0 ≤ a ∧ ∀ u : ℝ, 0 ≤ u →
      a * ((T (v-u) + T (v+u)) * Q u) + b * (K (v-u) + K (v+u)) ≤
        (K (v-u) + K (v+u)) * Q u := by
  let D := {u : ℝ | 0 ≤ u ∧ |v-u| < L}
  let r := fun u => (K (v-u) + K (v+u)) / (T (v-u) + T (v+u))
  have hv := h.left.trans h.center
  obtain ⟨d, hd, hd0⟩ := h.root
  have hdD : d ∈ D := ⟨hv.trans hd.1, by rw [abs_of_nonpos (sub_nonpos.mpr hd.1)]; linarith [hd.2]⟩
  have hc : ∃ c ∈ Icc t d, 0 ≤ Q c ∧ (c = d ∨ Q c = 0) := by
    by_cases hdq : 0 ≤ Q d
    · exact ⟨d, ⟨h.center.trans hd.1, le_rfl⟩, hdq, Or.inl rfl⟩
    obtain ⟨c,hc,he⟩ := intermediate_value_Icc' (h.center.trans hd.1) h.qc.continuousOn
      (show (0:ℝ) ∈ Icc (Q d) (Q t) from ⟨(not_le.mp hdq).le,h.pos.le⟩)
    exact ⟨c,hc,he.ge,Or.inr he⟩
  obtain ⟨c,hc,hqc,he⟩ := hc
  have hc0 := h.left.trans hc.1
  have cut : ∃ a : ℝ, 0 ≤ a ∧ a * Q c = 0 ∧
      (∀ u ∈ D, u ≤ c → a ≤ r u) ∧ (∀ u ∈ D, c ≤ u → r u ≤ a) := by
    by_cases hcD : c ∈ D
    · refine ⟨r c, ?_, ?_, fun u hu le => h.anti hu hcD le, fun u hu le => h.anti hcD hu le⟩
      · exact le_trans hd0.ge (h.anti hcD hdD hc.2)
      · rcases he with e | e
        · rw [e, show r d = 0 from hd0, zero_mul]
        · rw [e,mul_zero]
    · obtain ⟨B,hB,hmax⟩ := h.bound
      have eq := he.resolve_left (fun e => hcD (e.symm ▸ hdD))
      refine ⟨B, hB, by rw [eq, mul_zero], ?_, fun u hu _ => hmax u hu.1 hu.2⟩
      intro u hu huc
      exfalso
      apply hcD
      exact ⟨hc0, abs_lt.mpr ⟨by linarith [hd.2,hc.2], by linarith [(abs_lt.mp hu.2).2]⟩⟩
  obtain ⟨a,ha,hab,ha₁,ha₂⟩ := cut
  refine ⟨a, Q c, ha, ?_⟩
  intro u hu
  by_cases huD : u ∈ D
  · have hr : 0 ≤ (r u-a)*(Q u-Q c) := by
      rcases le_total u c with huc|hcu
      · exact mul_nonneg (sub_nonneg.mpr (ha₁ u huD huc))
          (sub_nonneg.mpr (h.order hu huc hc.1 hqc))
      · have hQ : Q u ≤ Q c := by
          rcases le_total 0 (Q u) with hqu | hqu
          · exact h.order hc0 hcu (hc.1.trans hcu) hqu
          · exact hqu.trans hqc
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha₂ u huD hcu)) (sub_nonpos.mpr hQ)
    have hm := h.mass u hu huD.2
    have hn := mul_nonneg hm.le hr
    have hi : (T (v-u)+T (v+u))*r u = K (v-u)+K (v+u) := mul_div_cancel₀ _ hm.ne'
    linarith only [hn, congrArg (fun x : ℝ => x * Q u) hi,
      congrArg (fun x : ℝ => x * Q c) hi, congrArg (fun x : ℝ => (T (v-u)+T (v+u))*x) hab]
  · have hout : L ≤ |v-u| := le_of_not_gt (fun hu' => huD ⟨hu,hu'⟩)
    have hout' : L ≤ |v+u| := by
      rw [abs_of_nonneg (add_nonneg hv hu)]
      exact hout.trans (abs_le.mpr ⟨by linarith, by linarith⟩)
    obtain ⟨ht₁,hk₁⟩ := h.support _ hout
    obtain ⟨ht₂,hk₂⟩ := h.support _ hout'
    simp [ht₁,ht₂,hk₁,hk₂]

/-- Proposition of Step 3 in folded form, with no division at the edge
of the support and no unproved extension by limits. -/
theorem FoldData.weighted (h : FoldData T K Q v L t)
    (hm : 0 ≤ ∫ u in (0:ℝ)..v+L, (T (v-u) + T (v+u))*Q u) :
    0 ≤ ∫ u in (0:ℝ)..v+L, (K (v-u) + K (v+u))*Q u := by
  obtain ⟨a,b,ha,hab⟩ := h.separate
  have hv := h.left.trans h.center
  have ht : Continuous (fun u => T (v-u) + T (v+u)) :=
    (h.tc.comp (continuous_const.sub continuous_id)).add (h.tc.comp (continuous_const.add continuous_id))
  have hk : Continuous (fun u => K (v-u) + K (v+u)) :=
    (h.kc.comp (continuous_const.sub continuous_id)).add (h.kc.comp (continuous_const.add continuous_id))
  have hc := (continuous_const (y := a)).mul (ht.mul h.qc)
  have hd := (continuous_const (y := b)).mul hk
  have hz := fold_zero (L := L) hv h.kc h.odd
    (fun x hx => (h.support x (hx.trans (le_abs_self _))).2)
  apply le_trans _ (intervalIntegral.integral_mono_on
    (show 0 ≤ v+L from add_nonneg hv h.width.le)
    ((hc.add hd).intervalIntegrable _ _) ((hk.mul h.qc).intervalIntegrable _ _)
    (fun u hu => hab u hu.1))
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hz,
    mul_zero, add_zero]
  exact mul_nonneg ha hm

end Lp.Width
end

