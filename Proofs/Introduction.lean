import MainTheorem
import Planar
import AreaDef

/-! # Dimension-free bounds and extremizers in the introduction -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Introduction

variable {p pInf : ℝ} {pn : ℕ → ℝ} {n : ℕ}



theorem diagonal_limit (hp : 2 < p) :
    Tendsto (fun n => A p (diag n n)) atTop (𝓝 (G p)) := by
  have hq : 1/p ∈ Ioo (0:ℝ) (1/2) :=
    ⟨one_div_pos.mpr (by linarith),one_div_lt_one_div_of_lt two_pos hp⟩
  have h := ((wn.2 _ hq).2.2).mul_const (G p)
  rw [one_mul] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change W n (1/p)*G p = A p (diag n n)
  rw [diagonal_identity,normalization hp]

theorem eventual_unique (k : Thresholds W pn pInf) (hp : 2 < p) (hp' : p < pInf) :
    ∀ᶠ n : ℕ in atTop, (∀ a : E n, Maximizes p a ↔ Orbit a (diag n n)) ∧
      sectionVol p (diag n 2) < sectionVol p (diag n n) := by
  filter_upwards [eventually_ge_atTop (3:ℕ),k.limit.eventually (Ioi_mem_nhds hp')] with n hn h
  have hpn : p < pn n := h
  constructor
  · intro a
    rw [classification all_inputs k hn hp a]
    simp only [hpn.le,not_le_of_gt hpn,true_and,false_and,or_false]
  rw [← div_lt_div_iff_of_pos_right (scale_pos n hp),padding hn hp,← diagonal_identity]
  exact (k.above hn hp).mpr hpn


def maximalVolume (p : ℝ) (n : ℕ) :=
  sSup {v | ∃ a : E n, ‖a‖ = 1 ∧ sectionVol p a = v}

theorem diagonal_asymptotic (k : Thresholds W pn pInf) (hp : 2 < p) (hp' : p < pInf) :
    (∀ᶠ n : ℕ in atTop, sectionVol p (diag n n) = maximalVolume p n) ∧
    Tendsto (fun n => sectionVol p (diag n n) / maximalVolume p n) atTop (𝓝 1) := by
  have he : ∀ᶠ n : ℕ in atTop, sectionVol p (diag n n) = maximalVolume p n := by
    filter_upwards [eventual_unique k hp hp'] with n hn
    have hd := (hn.1 _).mpr (orbit_refl _)
    have hg : IsGreatest {v | ∃ a : E n, ‖a‖ = 1 ∧ sectionVol p a = v}
        (sectionVol p (diag n n)) := by
      refine ⟨⟨_,hd.1,rfl⟩,?_⟩
      rintro v ⟨a,ha,rfl⟩
      exact hd.2 a ha
    exact hg.csSup_eq.symm
  refine ⟨he,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventual_unique k hp hp',he] with n hn h
  have h0 : 0 < sectionVol p (diag n n) :=
    lt_of_le_of_lt ENNReal.toReal_nonneg hn.2
  simp only [← h,div_self h0.ne']

open AppendZero
variable {m : ℕ}

theorem padding_invariant (hp : 2 < p) {a : E n} (ha : a ≠ 0) :
    A p (snoc a 0) = A p a := by
  rw [normalization hp,normalization hp,AppendZero.normalized hp ha]

private theorem snoc_unit {a : E n} (ha : ‖a‖ = 1) : ‖snoc a 0‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [snoc_norm,ha]
  norm_num

theorem padding_exists (hp : 2 < p) {a : E n} (ha : ‖a‖ = 1) (hm : n < m) :
    ∃ b : E m, ‖b‖ = 1 ∧ (∃ i, b i = 0) ∧ A p b = A p a := by
  induction m,hm using Nat.le_induction with
  | base =>
    have he : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
    exact ⟨snoc a 0,snoc_unit ha,⟨Fin.last n,snoc_last a 0⟩,padding_invariant hp he⟩
  | succ m _ ih =>
    obtain ⟨b,hb,-,he⟩ := ih
    have hb' : b ≠ 0 := norm_ne_zero_iff.mp (hb.trans_ne one_ne_zero)
    exact ⟨snoc b 0,snoc_unit hb,⟨Fin.last m,snoc_last b 0⟩,(padding_invariant hp hb').trans he⟩

private theorem zero_excludes_diagonal {b : E m} (hz : ∃ i, b i = 0) :
    ¬ Orbit b (diag m m) := by
  obtain ⟨i,hi⟩ := hz
  rintro ⟨σ,hσ⟩
  have he := hσ (σ.symm i)
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hd : diag m m (σ.symm i) = 1/√(m:ℝ) := if_pos (σ.symm i).isLt
  rw [Equiv.apply_symm_apply,hi,abs_zero,hd,abs_of_pos (by positivity)] at he
  exact (by positivity : 0 < 1/√(m:ℝ)).ne he

theorem eventual_strict_improvement (k : Thresholds W pn pInf) (hp : 2 < p)
    (hp' : p < pInf) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ a : E n, ‖a‖ = 1 → A p a < A p (diag m m) := by
  filter_upwards [eventually_gt_atTop n,
    eventual_unique k hp hp'] with m hm h
  intro a ha
  obtain ⟨b,hb,hz,he⟩ := padding_exists hp ha hm
  have hd := (h.1 _).mpr (orbit_refl _)
  rw [← he,A,A,div_lt_div_iff_of_pos_right (ballVolume_pos _ (by linarith : 0 < p))]
  refine lt_of_not_ge ?_
  intro hle
  exact zero_excludes_diagonal hz ((h.1 _).mp
    ⟨hb,fun c hc => (hd.2 _ hc).trans hle⟩)


theorem dimension_free_le (k : Thresholds W pn pInf) (hp : 2 < p) (hp' : p < pInf)
    {a : E n} (ha : ‖a‖ = 1) : A p a ≤ G p := by
  apply ge_of_tendsto (diagonal_limit hp)
  filter_upwards [eventually_gt_atTop n, eventual_unique k hp hp'] with m hm h
  obtain ⟨b,hb,-,he⟩ := padding_exists hp ha hm
  have hd := (h.1 _).mpr (orbit_refl _)
  rw [← he,A,A,div_le_div_iff_of_pos_right (ballVolume_pos _ (by linarith : 0 < p))]
  exact hd.2 b hb

theorem dimension_free (k : Thresholds W pn pInf) (hp : 2 < p) (hp' : p < pInf)
    (_hn : 2 ≤ n) {a : E n} (ha : ‖a‖ = 1) : A p a < G p := by
  refine lt_of_le_of_ne (dimension_free_le k hp hp' ha) ?_
  intro heq
  obtain ⟨m,hm,h⟩ := ((eventually_gt_atTop n).and (eventual_unique k hp hp')).exists
  obtain ⟨b,hb,hz,he⟩ := padding_exists hp ha hm
  apply zero_excludes_diagonal hz
  apply (h.1 b).mp
  refine ⟨hb,fun c hc => ?_⟩
  have hle := dimension_free_le k hp hp' hc
  rw [← heq,← he,A,A,div_le_div_iff_of_pos_right (ballVolume_pos _ (by linarith : 0 < p))] at hle
  exact hle

theorem finite_maximum (k : Thresholds W pn pInf) (hp : 2 < p) (hp' : p < pInf)
    (hn : 2 ≤ n) : ∃ a : E n, Maximizes p a ∧ A p a < G p := by
  have hm : ∃ a : E n, Maximizes p a := by
    rcases hn.eq_or_lt with h|h
    · subst n
      exact ⟨_,Planar.diagonal_max hp⟩
    exact maximum_attained h hp
  obtain ⟨a,ha⟩ := hm
  exact ⟨a,ha,dimension_free k hp hp' hn ha.1⟩

theorem sharp (k : Thresholds W pn pInf) (hp : 2 < p) (hp' : p < pInf) :
    IsLUB {v | ∃ (n : ℕ) (_ : 2 ≤ n) (a : E n), ‖a‖ = 1 ∧ A p a = v} (G p) := by
  constructor
  · rintro _ ⟨n,hn,a,ha,rfl⟩
    exact (dimension_free k hp hp' hn ha).le
  intro y hy
  apply le_of_tendsto (diagonal_limit hp)
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  apply hy
  exact ⟨n,hn,diag n n,by simpa only [arc_one] using arc_unit hn zero_le_one,rfl⟩


theorem diagonal_all_iff (k : Thresholds W pn pInf) (hp : 2 < p) :
    (∀ n : ℕ, 2 ≤ n → Maximizes p (diag n n)) ↔ p ≤ pn 3 := by
  constructor
  · intro hall
    have h₃ : ‖diag 3 2‖ = 1 := by
      simpa only [arc_zero] using arc_unit (by decide : 2 ≤ 3) (le_refl (0:ℝ))
    have hl := (hall 3 (by decide)).2 _ h₃
    rw [← div_le_div_iff_of_pos_right (scale_pos 3 hp),padding le_rfl hp,
      ← diagonal_identity,← not_lt,k.below le_rfl hp,not_lt] at hl
    exact hl
  intro h n hn
  rcases hn.eq_or_lt with he|he
  · subst n
    exact Planar.diagonal_max hp
  exact (classification all_inputs k he hp _).mpr
    (Or.inl ⟨h.trans (k.increasing.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr he) he),orbit_refl _⟩)

theorem pair_all_iff (k : Thresholds W pn pInf) (hp : 2 < p) :
    (∀ n : ℕ, 2 ≤ n → Maximizes p (diag n 2)) ↔ pInf ≤ p := by
  constructor
  · intro hall
    by_contra! hp'
    obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop (2:ℕ)).and (eventual_unique k hp hp')).exists
    have hd : ‖diag n n‖ = 1 := by simpa only [arc_one] using arc_unit hn zero_le_one
    exact hs.2.not_ge ((hall n hn).2 _ hd)
  intro h n hn
  rcases hn.eq_or_lt with he|he
  · subst n
    exact Planar.diagonal_max hp
  exact (classification all_inputs k he hp _).mpr
    (Or.inr ⟨(k.bounded he).le.trans h,orbit_refl _⟩)

theorem all_strict_iff (k : Thresholds W pn pInf) (hp : 2 < p) :
    (∀ (n : ℕ), 2 ≤ n → ∀ a : E n, ‖a‖ = 1 → A p a < G p) ↔ p < pInf := by
  constructor
  · intro h
    have h₂ := h 2 le_rfl _ Planar.unit_diag
    rw [normalization hp,← diagonal_identity] at h₂
    exact (k.inf_above hp).mp (lt_of_mul_lt_mul_right
      (h₂.trans_eq (one_mul _).symm) (G_pos hp).le)
  exact fun hp' _ hn _ ha => dimension_free k hp hp' hn ha

theorem intro_corollaries :
    ∃ (pn : ℕ → ℝ) (pInf : ℝ), Thresholds W pn pInf ∧
      ∀ p, 2 < p →
      ((∀ n : ℕ, 2 ≤ n → Maximizes p (diag n n)) ↔ p ≤ pn 3) ∧
      ((∀ n : ℕ, 2 ≤ n → Maximizes p (diag n 2)) ↔ pInf ≤ p) ∧
      Tendsto (fun n => A p (diag n n)) atTop (𝓝 (G p)) ∧
      ((∀ (n : ℕ), 2 ≤ n → ∀ a : E n, ‖a‖ = 1 → A p a < G p) ↔ p < pInf) ∧
      (p < pInf →
        (∀ᶠ n : ℕ in atTop, (∀ a : E n, Maximizes p a ↔ Orbit a (diag n n)) ∧
          sectionVol p (diag n 2) < sectionVol p (diag n n)) ∧
        IsLUB {v | ∃ (n : ℕ) (_ : 2 ≤ n) (a : E n), ‖a‖ = 1 ∧ A p a = v} (G p)) := by
  obtain ⟨pn,pInf,k⟩ := thresholds_proved
  exact ⟨pn,pInf,k,fun _ hp =>
    ⟨diagonal_all_iff k hp,pair_all_iff k hp,diagonal_limit hp,all_strict_iff k hp,
      fun hp' => ⟨eventual_unique k hp hp',sharp k hp hp'⟩⟩⟩

end Lp.Introduction
end

#print axioms Lp.Planar.sharp_length
#print axioms Lp.Introduction.dimension_free
#print axioms Lp.Introduction.sharp
#print axioms Lp.Introduction.eventual_unique
#print axioms Lp.Introduction.diagonal_all_iff
#print axioms Lp.Introduction.pair_all_iff

#print axioms Lp.Introduction.intro_corollaries

