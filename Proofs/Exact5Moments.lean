import Restore5Q

/-! §5, 1493–1515. Moments with the normalized weight k ξ′. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace Lp.Overlap.Manuscript
variable {q r s : ℝ}

def weighted (q r : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ s in Ioo (0:ℝ) 1, f s * numerator q r s) /
  (∫ s in Ioo (0:ℝ) 1, numerator q r s)

theorem num_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) 1) : 0 < numerator q r s := by
  have hv := scaled_unit hr hs
  rw [numerator_eq hq hr hs (star_diff hq _ hv)]
  exact mul_pos (add_pos two_pos (wStar_pos hq hv)) (denominator_pos hq hr hs)

theorem num_mass (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < ∫ s in Ioo (0:ℝ) 1, numerator q r s :=
  integral_positive (numerator_integrable hq hr)
    (fun _ hs => (num_pos hq hr hs).le) zero_lt_one (Subset.refl _) (fun _ => num_pos hq hr)

theorem bounded_mul_num (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    {f : ℝ → ℝ} {C : ℝ} (hf : Measurable f) (hb : ∀ s ∈ Ioo (0:ℝ) 1, ‖f s‖ ≤ C) :
    IntegrableOn (fun s => f s * numerator q r s) (Ioo 0 1) := by
  have hi := (numerator_integrable hq hr).integrable
  apply (hi.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg _)

theorem moment_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    IntegrableOn (fun s => s^n * numerator q r s) (Ioo 0 1) := by
  apply bounded_mul_num hq hr (C := 1) (by fun_prop)
  intro t ht
  rw [Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
  exact pow_le_one₀ ht.1.le ht.2.le

theorem star_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun s => wStar q (r*s) * numerator q r s) (Ioo 0 1) := by
  apply bounded_mul_num hq hr (C := 3 + |1+2*slope0 q|)
    ((wStar_meas hq).comp (by fun_prop : Measurable (fun s => r*s)))
  intro t ht
  rw [Function.comp_apply,Real.norm_of_nonneg (wStar_pos hq (scaled_unit hr ht)).le]
  exact wStar_bound hq (scaled_unit hr ht)

/-- Weighted Cauchy–Schwarz. A, B, C are f², fg and g² with their common
weight absorbed. Integrate the square (f − λg)² and minimize in λ. -/
theorem weighted_cauchy_schwarz {A B C : ℝ → ℝ}
    (ha : IntegrableOn A (Ioo 0 1)) (hb : IntegrableOn B (Ioo 0 1))
    (hc : IntegrableOn C (Ioo 0 1))
    (hc₀ : ∀ t ∈ Ioo (0:ℝ) 1, 0 < C t)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, B t ^ 2 = A t * C t) :
    (∫ t in Ioo (0:ℝ) 1, B t)^2 ≤
      (∫ t in Ioo (0:ℝ) 1, A t) * (∫ t in Ioo (0:ℝ) 1, C t) := by
  let b := ∫ t in Ioo (0:ℝ) 1, B t
  let c := ∫ t in Ioo (0:ℝ) 1, C t
  have hp : 0 < c := integral_positive hc (fun _ ht => (hc₀ _ ht).le)
    zero_lt_one (Subset.refl _) hc₀
  have hs : 0 ≤ ∫ t in Ioo (0:ℝ) 1, c^2 * A t - 2*b*c * B t + b^2 * C t := by
    apply setIntegral_nonneg measurableSet_Ioo
    intro t ht
    apply nonneg_of_mul_nonneg_left _ (hc₀ t ht)
    linarith only [sq_nonneg (c*B t-b*C t),congrArg (fun x => c^2*x) (he t ht)]
  have hab : IntegrableOn (fun t => c^2 * A t - 2*b*c * B t) (Ioo 0 1) :=
    (ha.integrable.const_mul _).sub (hb.integrable.const_mul _)
  rw [integral_add hab.integrable
    (hc.integrable.const_mul _),integral_sub (ha.integrable.const_mul _)
      (hb.integrable.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul] at hs
  change 0 ≤ c^2 * _ - 2*b*c * b + b^2 * c at hs
  change b^2 ≤ _ * c
  apply le_of_mul_le_mul_right _ hp
  linarith only [hs]

theorem moment_strict (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (ht : 4 < T q r) :
    weighted q r (fun s => 1-s^2) ≤ 2*(1-2*q)/T q r ∧
    2*(1-2*q)/T q r < (1-2*q)/2 ∧
    middle q < weighted q r (fun s => s^2) := by
  have hn := num_mass hq hr
  have hp := (scaled_integrals hq hr).1
  have hd := integral_positive hp (fun _ hs => (denominator_pos hq hr hs).le)
    zero_lt_one (Subset.refl _) (fun _ => denominator_pos hq hr)
  have he : (∫ s in Ioo (0:ℝ) 1, gapTerm q r s) ≤
      2*(1-2*q) * (∫ s in Ioo (0:ℝ) 1, denominator q r s) := by
    rw [Q_parts hq hr, ← integral_const_mul]
    apply integral_mono_ae (edge_integrable hq hr).integrable (hp.integrable.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t hx using edge_bound hq hr hx
  have hb : weighted q r (fun s => 1-s^2) ≤ 2*(1-2*q)/T q r := by
    rw [weighted,Q_log_derivative hq hr,div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right he hn.le
  have hh : 2*(1-2*q)/T q r < (1-2*q)/2 := by
    rw [div_lt_div_iff₀ (by linarith : 0 < T q r) two_pos]
    nlinarith [hq.2]
  refine ⟨hb,hh,?_⟩
  have hsub : weighted q r (fun s => 1-s^2) = 1 - weighted q r (fun s => s^2) := by
    simp only [weighted,sub_mul,one_mul]
    rw [integral_sub (numerator_integrable hq hr).integrable (moment_int hq hr 2).integrable,
      sub_div,div_self hn.ne']
  unfold middle
  linarith only [hb,hh,hsub]

theorem harmonic_mean (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    T q r = (weighted q r (fun t => 1/(2+wStar q (r*t))))⁻¹ ∧
    (weighted q r (fun t => 1/(2+wStar q (r*t))))⁻¹ ≤
      2 + weighted q r (fun t => wStar q (r*t)) := by
  have hn := num_mass hq hr
  have hi := (numerator_integrable hq hr).integrable
  have hj := (star_int hq hr).integrable
  have hp := (scaled_integrals hq hr).1
  have hd := integral_positive hp (fun _ hs => (denominator_pos hq hr hs).le)
    zero_lt_one (Subset.refl _) (fun _ => denominator_pos hq hr)
  have hav : weighted q r (fun t => 1/(2+wStar q (r*t))) =
      (∫ s in Ioo (0:ℝ) 1, denominator q r s) /
      (∫ s in Ioo (0:ℝ) 1, numerator q r s) := by
    unfold weighted
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hv := scaled_unit hr ht
    have hpos := add_pos two_pos (wStar_pos hq hv)
    dsimp only
    rw [numerator_eq hq hr ht (star_diff hq _ hv)]
    field_simp
  rw [hav,inv_div]
  refine ⟨Q_log_derivative hq hr, ?_⟩
  let A := fun t => 2*numerator q r t + wStar q (r*t)*numerator q r t
  have ha : IntegrableOn A (Ioo 0 1) := (hi.const_mul 2).add hj
  have hc := weighted_cauchy_schwarz ha (numerator_integrable hq hr) hp
    (fun _ => denominator_pos hq hr) (by
      intro t ht
      dsimp [A]
      rw [numerator_eq hq hr ht (star_diff hq _ (scaled_unit hr ht))]
      ring)
  unfold A at hc
  rw [integral_add (hi.const_mul _) hj,integral_const_mul] at hc
  rw [weighted,div_le_iff₀ hd]
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc,mul_add,mul_div_cancel₀ _ hn.ne']
  linarith only [hc]

theorem fourth_moment (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    (weighted q r (fun t => t^2))^2 ≤ weighted q r (fun t => t^4) := by
  have hn := num_mass hq hr
  have hc := weighted_cauchy_schwarz (moment_int hq hr 4) (moment_int hq hr 2)
    (numerator_integrable hq hr) (fun _ => num_pos hq hr) (by intros; ring)
  unfold weighted
  rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos hn) hn]
  linarith only [mul_le_mul_of_nonneg_right hc hn.le]

theorem mean_gap (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : 0 < slope0 q) (h : QIdentities q r) :
    delta q r * (c q * weighted q r (fun t => t^2) +
      j q * delta q r * weighted q r (fun t => t^4)) ≤
        weighted q r (fun t => 3-wStar q (r*t)) ∧
    weighted q r (fun t => 3-wStar q (r*t)) ≤ 5-T q r := by
  have hn := num_mass hq hr
  have hi := (numerator_integrable hq hr).integrable
  have hj := (star_int hq hr).integrable
  have he : weighted q r (fun t => 3-wStar q (r*t)) =
      3 - weighted q r (fun t => wStar q (r*t)) := by
    simp only [weighted,sub_mul]
    rw [integral_sub (hi.const_mul 3) hj,integral_const_mul,sub_div,
      mul_div_cancel_right₀ _ hn.ne']
  obtain ⟨hmean,hcs⟩ := harmonic_mean hq hr
  refine ⟨?_, by linarith only [he,hmean,hcs]⟩
  let d := delta q r
  have hd : 0 < d := (delta_range hq hr).1
  have hc := (middle_facts hq hs).1
  have hjp := (j_facts hq).1
  have h₂ := (moment_int hq hr 2).integrable.const_mul (d*c q)
  have h₄ := (moment_int hq hr 4).integrable.const_mul (j q*d^2)
  have hpoint : ∀ t ∈ Ioo (0:ℝ) 1,
      d*c q * (t^2 * numerator q r t) + j q*d^2 * (t^4 * numerator q r t) ≤
        3*numerator q r t - wStar q (r*t)*numerator q r t := by
    intro t ht
    have hv := scaled_unit hr ht
    have hx : d*t^2 ≤ delta q (r*t) := scaled_delta hq hr ht h.phi
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ d*t^2) hx 2
    have hloc : d*c q*t^2 + j q*d^2*t^4 ≤ 3 - wStar q (r*t) := by
      linarith only [h.estimate _ hv,mul_le_mul_of_nonneg_left hx hc.le,
        mul_le_mul_of_nonneg_left hsq hjp.le]
    linarith only [mul_le_mul_of_nonneg_right hloc (num_pos hq hr ht).le]
  have hcomp := integral_mono_ae (h₂.add h₄) ((hi.const_mul 3).sub hj)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hpoint _ ht)
  simp only [Pi.add_apply,Pi.sub_apply] at hcomp
  rw [integral_add h₂ h₄,integral_sub (hi.const_mul 3) hj,integral_const_mul,
    integral_const_mul,integral_const_mul] at hcomp
  rw [he]
  unfold weighted
  change d * _ ≤ _
  unfold d at *
  field_simp
  linarith only [hcomp]

theorem strict_gap (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : 0 < slope0 q) (h : QIdentities q r) (ht : 4 < T q r) :
    gap q (delta q r) < weighted q r (fun t => 3-wStar q (r*t)) ∧
    weighted q r (fun t => 3-wStar q (r*t)) ≤ 5-T q r := by
  have hd := (delta_range hq hr).1
  have hj := (j_facts hq).1
  obtain ⟨hc,hm,_⟩ := middle_facts hq hs
  obtain ⟨h₁,h₂⟩ := mean_gap hq hr hs h
  have hx := (moment_strict hq hr ht).2.2
  have h₄ := (pow_le_pow_left₀ hm.le hx.le 2).trans (fourth_moment hq hr)
  refine ⟨lt_of_lt_of_le ?_ h₁,h₂⟩
  exact mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left hx hc)
    (mul_le_mul_of_nonneg_left h₄ (mul_pos hj hd).le)) hd

theorem Q_negative_of_T_le (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (ht : T q r ≤ 4) : deriv (Q q) r < 0 := by
  have hneg : r*deriv (Q q) r/Q q r < 0 := by
    unfold T at ht
    linarith [(delta_range hq hr).2]
  rw [div_lt_iff₀ (Q_pos_unit hq hr),zero_mul] at hneg
  exact neg_of_mul_neg_right hneg hr.1.le
theorem Q_upper (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : 0 < slope0 q) (h : QIdentities q r) :
    r*deriv (Q q) r/Q q r < target q r := by
  have hd := delta_range hq hr
  rcases le_or_gt (T q r) 4 with ht|ht
  · have hneg := Q_negative_of_T_le hq hr ht
    exact (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr.1 hneg)
      (Q_pos_unit hq hr)).trans (threshold_range hq hd).1
  obtain ⟨h₁,h₂⟩ := strict_gap hq hr hs h ht
  have hh := (gap_gt hq hs hd.1).le.trans_lt (h₁.trans_le h₂)
  unfold T at hh
  unfold target
  linarith only [hh]

end Lp.Overlap.Manuscript
end
#print axioms Lp.Overlap.Manuscript.Q_upper
