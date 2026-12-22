import IntroConstants
import SmoothVolume

/-! # Sharpness, padding, and non-attainment in finite dimensions -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Introduction
open AppendZero
variable {p pInf : ℝ} {pn : ℕ → ℝ} {n m : ℕ}

theorem dimension_free_nonzero (k : Thresholds W pn pInf) (hp : 2 < p) (hp' : p < pInf)
    (hn : 2 ≤ n) {a : E n} (ha : a ≠ 0) : A p a < G p := by
  have h := dimension_free k hp hp' hn (SmoothVolume.unit_norm ha)
  rwa [A,SmoothVolume.unit_volume ha] at h


theorem sharp_all (k : Thresholds W pn pInf) (hp : 2 < p) :
    IsLUB {v | ∃ (n : ℕ) (_ : 2 ≤ n) (a : E n), ‖a‖ = 1 ∧ A p a = v}
      (max (G p) (√2 / (2:ℝ)^(1/p))) := by
  have hp₂ := normalized_pair_value (by decide : 2 ≤ 2) hp
  rcases lt_or_ge p pInf with hp'|hp'
  · have h := dimension_free k hp hp' le_rfl Planar.unit_diag
    rw [hp₂] at h
    rw [max_eq_left h.le]
    exact sharp k hp hp'
  have hmax := (pair_all_iff k hp).mpr hp'
  have h₁ : ∀ (n : ℕ), 2 ≤ n → ∀ a : E n, ‖a‖ = 1 → A p a ≤ √2 / (2:ℝ)^(1/p) := by
    intro n hn a ha
    rw [← normalized_pair_value hn hp,A,A]
    exact div_le_div_of_nonneg_right ((hmax n hn).2 a ha) ENNReal.toReal_nonneg
  have hlim : G p ≤ √2 / (2:ℝ)^(1/p) := by
    apply le_of_tendsto (diagonal_limit hp)
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    exact h₁ n hn _ (by simpa only [arc_one] using arc_unit hn zero_le_one)
  rw [max_eq_right hlim]
  constructor
  · rintro _ ⟨n,hn,a,ha,rfl⟩
    exact h₁ n hn a ha
  intro _ hb
  exact hb ⟨2,le_rfl,_,Planar.unit_diag,hp₂⟩

theorem sharp_equality (k : Thresholds W pn pInf) (hp : 2 < p)
    (hn : 2 ≤ n) {a : E n} (ha : ‖a‖ = 1) :
    A p a = max (G p) (√2 / (2:ℝ)^(1/p)) ↔ pInf ≤ p ∧ Orbit a (diag n 2) := by
  constructor
  · intro h
    have hge : pInf ≤ p := by
      by_contra! h'
      exact (dimension_free k hp h' hn ha).not_ge ((le_max_left _ _).trans_eq h.symm)
    have hm : Maximizes p a := by
      refine ⟨ha,fun b hb => ?_⟩
      have he : A p b ≤ A p a := by
        rw [h]
        exact (sharp_all k hp).1 ⟨n,hn,b,hb,rfl⟩
      exact (div_le_div_iff_of_pos_right (ballVolume_pos _ (by linarith : 0 < p))).mp he
    refine ⟨hge,?_⟩
    rcases hn.eq_or_lt with he|he
    · subst n
      exact (Planar.planar_iff hp).mp hm
    exact ((classification all_inputs k he hp a).mp hm).resolve_left
      (fun ht => ((k.bounded he).trans_le hge).not_ge ht.1) |>.2
  rintro ⟨hge,ho⟩
  have h₂ : 1 ≤ W 2 (1/p) := le_of_not_gt ((k.inf_above hp).not.mpr hge.not_gt)
  have he : G p ≤ √2 / (2:ℝ)^(1/p) := by
    rw [← normalized_pair_value (by decide : 2 ≤ 2) hp,normalization hp,← diagonal_identity]
    exact le_mul_of_one_le_left (G_pos hp).le h₂
  rw [max_eq_right he,← normalized_pair_value hn hp,A,A,ho.volume_eq p]

end Lp.Introduction
end

#print axioms Lp.Introduction.dimension_free_nonzero
#print axioms Lp.Introduction.eventual_strict_improvement

#print axioms Lp.Introduction.sharp_all
#print axioms Lp.Introduction.sharp_equality

