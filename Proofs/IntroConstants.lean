import SphereLocal
import Introduction
import Corollary

/-! # Explicit ranges stated immediately after the main theorem -/
noncomputable section
open Set Real MeasureTheory
namespace Lp.Introduction

variable {p : ℝ} {n : ℕ}

private theorem line_volume (hp : 2 < p) : (volume (ballP 1 p)).toReal = 2 := by
  have hq := Overlap.reciprocal hp
  have h := Density.ball_volume_formula 1 hq.1
  have ht := Gamma_pos_of_pos (add_pos hq.1 one_pos)
  rw [one_div_one_div,Nat.cast_one,one_mul,pow_one,add_comm (1:ℝ) (1/p),
    mul_div_cancel_right₀ 2 ht.ne'] at h
  exact h

theorem planar_area (hp : 2 < p) {a : E 2} (ha : ‖a‖ = 1) :
    A p a = 1 / Planar.gauge p a := by
  change sectionVol p a / (volume (ballP 1 p)).toReal = _
  rw [Planar.length (by linarith : 0 < p) ha,line_volume hp]
  ring

theorem normalized_pair_value (hn : 2 ≤ n) (hp : 2 < p) :
    A p (diag n 2) = √2 / (2:ℝ)^(1/p) := by
  rw [normalization hp,AppendZero.diag_padding le_rfl hn hp,diagonal_identity,
    ← normalization hp]
  change sectionVol p (diag 2 2) / (volume (ballP 1 p)).toReal = _
  rw [Planar.diag_length (by linarith : 0 < p),line_volume hp]
  ring

theorem diagonal_threshold :
    ∃ t : ℝ, (4.99 < t ∧ t < 5) ∧
      ∀ p, 2 < p → ((∀ n : ℕ, 2 ≤ n → Maximizes p (diag n n)) ↔ p ≤ t) := by
  obtain ⟨pn,pInf,k⟩ := thresholds_proved
  obtain ⟨-,-,-,-,h,-⟩ := Numerical.cor_bounds k
  exact ⟨pn 3,⟨by linarith [h.1],h.2⟩,fun _ hp => diagonal_all_iff k hp⟩

theorem konig (hp : 2 < p) (hp' : p < 4.3) (hn : 2 ≤ n) : Maximizes p (diag n n) := by
  obtain ⟨t,ht,h⟩ := diagonal_threshold
  exact ((h p hp).mpr (by linarith [ht.1])) n hn

theorem universal_pair_threshold :
    ∃ t : ℝ, (26.2645 < t ∧ t < 26.2655) ∧
      ∀ p, 2 < p → ((∀ n : ℕ, 2 ≤ n → Maximizes p (diag n 2)) ↔ t ≤ p) ∧
        ((∀ n : ℕ, 2 ≤ n → ∀ a : E n, ‖a‖ = 1 → A p a < G p) ↔ p < t) := by
  obtain ⟨pn,pInf,k⟩ := thresholds_proved
  exact ⟨pInf,Numerical.limit_interval k,fun _ hp =>
    ⟨pair_all_iff k hp,all_strict_iff k hp⟩⟩

theorem planar_formula (hp : 2 < p) {a : E 2} (ha : ‖a‖ = 1) :
    A p a = 1 / Planar.gauge p a ∧
    A p a ≤ A p (diag 2 2) ∧ A p (diag 2 2) = (2:ℝ)^(1/2-1/p) ∧
    (A p a = A p (diag 2 2) ↔ |a 0| = |a 1|) := by
  have hd := ballVolume_pos (2-1) (by linarith : 0 < p)
  have he := Planar.sharp_length hp ha
  rw [← Planar.diag_length (by linarith : 0 < p)] at he
  refine ⟨planar_area hp ha,div_le_div_of_nonneg_right he.1 hd.le,?_,?_⟩
  · rw [normalized_pair_value le_rfl hp, Real.rpow_sub (by norm_num : (0:ℝ) < 2),
      Real.sqrt_eq_rpow]
  rw [A,A,div_left_inj' hd.ne']
  exact he.2

open Filter Topology

/-- The strict inequality with the actual finite-dimensional maximum, and
the limit of the same normalized volumes in increasing dimensions. -/
theorem finite_attained_limit :
    ∃ (pn : ℕ → ℝ) (pInf : ℝ), Thresholds W pn pInf ∧
      ∀ p, 2 < p → p < pInf →
      Tendsto (fun m => A p (diag m m)) atTop (𝓝 (G p)) ∧
      ∀ n, 2 ≤ n → ∃ a : E n, ‖a‖ = 1 ∧
        IsMaxOn (A p) (Metric.sphere 0 1) a ∧ A p a < G p := by
  obtain ⟨pn,pInf,k⟩ := thresholds_proved
  refine ⟨pn,pInf,k,fun p hp hp' => ⟨diagonal_limit hp,?_⟩⟩
  intro n hn
  obtain ⟨a,ha,hlt⟩ := finite_maximum k hp hp' hn
  refine ⟨a,ha.1,?_,hlt⟩
  intro b hb
  rw [Metric.mem_sphere,dist_zero_right] at hb
  exact div_le_div_of_nonneg_right (ha.2 _ hb) ENNReal.toReal_nonneg

/-- The set left undecided by the two explicit bounds. It is empty below
17/4 and from pInf onward. -/
def undecided (p pInf : ℝ) : Set ℕ := {n | 3 ≤ n ∧ 17/4 ≤ p ∧ p < pInf ∧
    Numerical.Bp p - 0.29 < (n:ℝ) ∧ (n:ℝ) < Numerical.Bp p + 0.29}

/-- For each exponent, the explicit comparison decides all but at most
one dimension. The strict comparisons are expressed in normalized areas. -/
def ComparisonOutside (pInf : ℝ) : Prop :=
      ∀ p, 2 < p → (undecided p pInf).Subsingleton ∧
      ∀ n, 3 ≤ n → n ∉ undecided p pInf →
        if p < 17/4 ∨ (p < pInf ∧ Numerical.Bp p < (n:ℝ))
        then A p (diag n 2) < A p (diag n n)
        else A p (diag n n) < A p (diag n 2)

theorem comparison_except_one_of {pn : ℕ → ℝ} {pInf : ℝ} (k : Thresholds W pn pInf) :
    ComparisonOutside pInf := by
  intro p hp
  constructor
  · intro n hn m hm
    exact Bounds.at_most_one (r := 0.29) (b := Numerical.Bp p) (by norm_num)
      hn.2.2.2 hm.2.2.2
  intro n hn hdec
  have h₁ (h : p < pn n) : A p (diag n 2) < A p (diag n n) := by
    rw [normalization hp,normalization hp,padding hn hp,← diagonal_identity]
    exact mul_lt_mul_of_pos_right ((k.above hn hp).mpr h) (G_pos hp)
  have h₂ (h : pn n < p) : A p (diag n n) < A p (diag n 2) := by
    rw [normalization hp,normalization hp,padding hn hp,← diagonal_identity]
    exact mul_lt_mul_of_pos_right ((k.below hn hp).mpr h) (G_pos hp)
  rcases lt_or_ge p (17/4) with hlo|hlo
  · rw [if_pos (Or.inl hlo)]
    exact h₁ (hlo.trans (k.lower hn))
  rcases lt_or_ge p pInf with hhi|hhi
  · obtain ⟨hl,hr⟩ := (Numerical.locate_dimension k hlo hhi).1 n hn
    split
    · rename_i h
      apply h₁
      apply hr
      have hgt := (h.resolve_left hlo.not_gt).2
      by_contra! he
      exact hdec ⟨hn,hlo,hhi,by linarith,he⟩
    · rename_i h
      apply h₂
      apply hl
      have hle : (n:ℝ) ≤ Numerical.Bp p :=
        le_of_not_gt fun h' => h (.inr ⟨hhi,h'⟩)
      by_contra! he
      exact hdec ⟨hn,hlo,hhi,he,by linarith⟩
  rw [if_neg (fun h => h.elim (not_lt.mpr hlo) (fun h' => hhi.not_gt h'.1))]
  exact h₂ ((k.bounded hn).trans_le hhi)

theorem comparison_except_one :
    ∃ (pn : ℕ → ℝ) (pInf : ℝ), Thresholds W pn pInf ∧
      ∀ p, 2 < p → (undecided p pInf).Subsingleton ∧
      ∀ n, 3 ≤ n → n ∉ undecided p pInf →
        if p < 17/4 ∨ (p < pInf ∧ Numerical.Bp p < (n:ℝ))
        then A p (diag n 2) < A p (diag n n)
        else A p (diag n n) < A p (diag n 2) := by
  obtain ⟨pn,pInf,k⟩ := thresholds_proved
  exact ⟨pn,pInf,k,comparison_except_one_of k⟩

/-- The spherical assertion of the introduction, in the normalization A. -/
theorem arc_local_area (hn : 3 ≤ n) (hp : 2 < p) {a : E n} (ha : ‖a‖ = 1) :
    IsLocalMaxOn (A p) (Metric.sphere 0 1) a ↔
      ∃ s ∈ Icc (0:ℝ) 1, Orbit a (arc n s) ∧
        IsLocalMaxOn (fun t => A p (arc n t)) (Icc 0 1) s := by
  have hd := ballVolume_pos (n-1) (by linarith : 0 < p)
  simpa only [IsLocalMaxOn,IsMaxFilter,A,div_le_div_iff_of_pos_right hd] using
    sphere_local_iff hn hp ha

theorem arc_bound_area (hn : 3 ≤ n) (hp : 2 < p) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    A p (arc n s) < max (A p (diag n 2)) (A p (diag n n)) :=
  arc_bound_from hn hp all_inputs hs

/-- Consequences at the very same finite and limiting exponents. -/
def Consequences (pn : ℕ → ℝ) (pInf : ℝ) : Prop :=
  (4.99 < pn 3 ∧ pn 3 < 5) ∧ ∀ p, 2 < p →
    ((∀ n : ℕ, 2 ≤ n → Maximizes p (diag n n)) ↔ p ≤ pn 3) ∧
    (p < 4.3 → ∀ n : ℕ, 2 ≤ n → Maximizes p (diag n n)) ∧
    ((∀ n : ℕ, 2 ≤ n → Maximizes p (diag n 2)) ↔ pInf ≤ p) ∧
    (Tendsto (fun n => sectionVol p (diag n 2) / sectionVol p (diag n n))
        atTop (𝓝 1) ↔ p = pInf) ∧
    Tendsto (fun n => A p (diag n n)) atTop (𝓝 (G p)) ∧
    ((∀ n : ℕ, 2 ≤ n → ∀ a : E n, ‖a‖ = 1 → A p a < G p) ↔ p < pInf) ∧
    (∀ a : E 2, ‖a‖ = 1 → A p a = 1 / Planar.gauge p a ∧
    A p a ≤ A p (diag 2 2) ∧ A p (diag 2 2) = (2:ℝ)^(1/2-1/p) ∧
    (A p a = A p (diag 2 2) ↔ |a 0| = |a 1|)) ∧
    (∀ n, 3 ≤ n → ∀ a : E n, ‖a‖ = 1 → (IsLocalMaxOn (A p) (Metric.sphere 0 1) a ↔
      ∃ s ∈ Icc (0:ℝ) 1, Orbit a (arc n s) ∧
        IsLocalMaxOn (fun t => A p (arc n t)) (Icc 0 1) s)) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ s ∈ Ioo (0:ℝ) 1, A p (arc n s) < max (A p (diag n 2)) (A p (diag n n))) ∧
    (p < pInf →
      (∀ᶠ n : ℕ in atTop, (∀ a : E n, Maximizes p a ↔ Orbit a (diag n n)) ∧
      sectionVol p (diag n 2) < sectionVol p (diag n n)) ∧
      ((∀ᶠ n : ℕ in atTop, sectionVol p (diag n n) = maximalVolume p n) ∧
    Tendsto (fun n => sectionVol p (diag n n) / maximalVolume p n) atTop (𝓝 1)) ∧
      (∀ n, 2 ≤ n → ∃ a : E n, Maximizes p a ∧ A p a < G p) ∧
      IsLUB {v | ∃ (n : ℕ) (_ : 2 ≤ n) (a : E n), ‖a‖ = 1 ∧ A p a = v} (G p))

theorem consequences_of {pn : ℕ → ℝ} {pInf : ℝ} (k : Thresholds W pn pInf) :
    Consequences pn pInf := by
  have h₃ := (Numerical.lowdiag k).1
  refine ⟨⟨by linarith [h₃.1],h₃.2⟩,fun p hp =>
    ⟨diagonal_all_iff k hp,fun hp' _ hn => konig hp hp' hn,pair_all_iff k hp,
      ?_,diagonal_limit hp,all_strict_iff k hp,fun _ ha => planar_formula hp ha,
      fun _ hn _ ha => arc_local_area hn hp ha,fun _ hn _ hs => arc_bound_area hn hp hs,
      fun hp' => ⟨eventual_unique k hp hp',diagonal_asymptotic k hp hp',
        fun _ hn => finite_maximum k hp hp' hn,sharp k hp hp'⟩⟩⟩
  have he : (fun n => sectionVol p (diag n 2) / sectionVol p (diag n n)) =ᶠ[atTop]
      (fun n => W 2 (1/p) / W n (1/p)) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    rw [diagonal_identity n p, ← padding hn hp, div_div_div_cancel_right₀ (scale_pos n hp).ne']
  exact (tendsto_congr' he).trans (k.ratio hp)

end Lp.Introduction
end
#print axioms Lp.Introduction.planar_area
#print axioms Lp.Introduction.konig
#print axioms Lp.Introduction.universal_pair_threshold



#print axioms Lp.Introduction.planar_formula
#print axioms Lp.Introduction.finite_attained_limit
#print axioms Lp.Introduction.comparison_except_one

#print axioms Lp.Introduction.arc_local_area
#print axioms Lp.Introduction.arc_bound_area
