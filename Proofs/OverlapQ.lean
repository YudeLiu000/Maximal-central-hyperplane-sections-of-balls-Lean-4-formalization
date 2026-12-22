import OverlapV

noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Lp.Overlap

variable {q r z s t : ℝ}


theorem unit_subst (hq : 0 < q) (g : ℝ → ℝ) :
    (∫ s in Ioo (0:ℝ) 1, g s) = ∫ z in Ioo (0:ℝ) 1, (q*z^(q-1))*g (z^q) := by
  have hi : InjOn (fun z : ℝ => z^q) (Ioo (0:ℝ) 1) :=
    (show StrictMonoOn (fun z : ℝ => z^q) (Ioo 0 1) from
      fun _ hx _ _ h => Real.rpow_lt_rpow hx.1.le h hq).injOn
  have hd : ∀ z ∈ Ioo (0:ℝ) 1,
      HasDerivWithinAt (fun z : ℝ => z^q) (q*z^(q-1)) (Ioo (0:ℝ) 1) z := by
    intro z hz
    exact (Real.hasDerivAt_rpow_const (Or.inl hz.1.ne')).hasDerivWithinAt
  have he : (fun z : ℝ => z^q) '' (Ioo (0:ℝ) 1) = Ioo (0:ℝ) 1 := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact pow_unit hq hz
    exact fun z hz => ⟨z^(q⁻¹),pow_unit (inv_pos.mpr hq) hz, Real.rpow_inv_rpow hz.1.le hq.ne'⟩
  have h := integral_image_eq_integral_abs_deriv_smul (f' := fun z => q*z^(q-1))
    measurableSet_Ioo hd hi g
  rw [he] at h
  refine h.trans (setIntegral_congr_fun measurableSet_Ioo ?_)
  intro z hz
  dsimp only
  rw [smul_eq_mul,abs_of_pos (mul_pos hq (Real.rpow_pos_of_pos hz.1 _))]

theorem denominator_subst (hq : q ∈ Ioo (0:ℝ) (1/2)) (r : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) :
    q*z^(q-1)*denominator q r (z^q) = q/(1-2*q)*qTerm q r z := by
  have h₁ := (pow_unit hq.1 hz).1
  have h₂ : 0 < 1-2*q := by linarith [hq.2]
  rw [denominator,k,xi,one_div,Real.rpow_rpow_inv hz.1.le hq.1.ne',qTerm,weight,
    show 2*q-1 = (q-1)+q by ring,Real.rpow_add hz.1]
  have h₃ : 0 < 1-q*2 := by linarith
  field_simp

theorem denominator_int_eq (hq : q ∈ Ioo (0:ℝ) (1/2)) (r : ℝ) :
    (∫ s in Ioo (0:ℝ) 1, denominator q r s) = q/(1-2*q)*qMean q r := by
  rw [unit_subst hq.1,qMean,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo (fun z hz => denominator_subst hq r hz)

theorem numerator_int_eq (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    (∫ s in Ioo (0:ℝ) 1, numerator q r s) = q/(1-2*q) *
      (2*qMean q r + ∫ z in Ioo (0:ℝ) 1, qGrad q r z) := by
  rw [unit_subst hq.1,qMean,← integral_const_mul (2:ℝ),
    ← integral_add ((qTerm_integrable hq hr).integrable.const_mul 2)
      (qGrad_integrable hq hr).integrable,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  have hs := pow_unit hq.1 hz
  dsimp only
  rw [numerator_eq hq hr hs (star_diff hq _ (scaled_unit hr hs)),
    mul_left_comm (q*z^(q-1)),denominator_subst hq r hz,qGrad]
  ring

theorem Q_log_derivative (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    T q r = (∫ s in Ioo (0:ℝ) 1, numerator q r s) /
      (∫ s in Ioo (0:ℝ) 1, denominator q r s) := by
  have ha := qMean_pos hq hr
  have hb := hq.1
  have hc : 0 < 1-2*q := by linarith [hq.2]
  rw [denominator_int_eq hq,numerator_int_eq hq hr,← T_scaled hq hr,
    mul_left_comm (q/(1-2*q)),mul_div_cancel_right₀ _ (by positivity)]

theorem denominator_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (denominator q r) (Ioo 0 1) := by
  by_contra hn
  have hp : 0 < q/(1-2*q)*qMean q r :=
    mul_pos (div_pos hq.1 (by linarith [hq.2])) (qMean_pos hq hr)
  exact hp.ne' ((denominator_int_eq hq r).symm.trans (integral_undef hn))

theorem numerator_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (numerator q r) (Ioo 0 1) := by
  by_contra hn
  have hg : 0 ≤ ∫ z in Ioo (0:ℝ) 1, qGrad q r z := by
    apply setIntegral_nonneg measurableSet_Ioo
    intro z hz
    exact (mul_pos (wStar_pos hq (scaled_unit hr (pow_unit hq.1 hz))) (qTerm_pos hq hr hz)).le
  have hp : 0 < ∫ s in Ioo (0:ℝ) 1, numerator q r s := by
    rw [numerator_int_eq hq hr]
    exact mul_pos (div_pos hq.1 (by linarith [hq.2]))
      (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (qMean_pos hq hr)) hg)
  exact hp.ne' (integral_undef hn)

theorem unit_power_le_sq (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : s ∈ Ioo (0:ℝ) 1) :
    s^(1/q) ≤ s^2 := by
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2.le
    ((le_div_iff₀ hq.1).mpr (by linarith [hq.2]))

theorem gap_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (gapTerm q r) (Ioo 0 1) := by
  have hi := (numerator_integrable hq hr).integrable
  have hm : Measurable (fun s : ℝ => 1-s^2) := by fun_prop
  apply hi.norm.mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  change ‖(1-s^2)*numerator q r s‖ ≤ ‖numerator q r s‖
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr
    (pow_le_one₀ hs.1.le hs.2.le))]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (sq_nonneg _))

theorem edge_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (edgeTerm q r) (Ioo 0 1) := by
  have hi := (denominator_integrable hq hr).integrable
  have hm : Measurable (fun s : ℝ => 2*(1-(1-s^2)/(1-s^(1/q)))) := by fun_prop
  apply (hi.const_mul (2*(1-2*q))).mono'
    (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hp : 0 ≤ edgeTerm q r s := by
    have hh := (pow_unit (one_div_pos.mpr hq.1) hs).2
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr
      ((div_le_one (sub_pos.mpr hh)).mpr (sub_le_sub_left (unit_power_le_sq hq hs) _))))
        (denominator_pos hq hr hs).le
  change ‖edgeTerm q r s‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg hp]
  exact edge_bound hq hr hs

def primitiveQ (q r s : ℝ) := (1-s^2)*k q s*xi q r s

theorem primitiveQ_bounds (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    0 ≤ primitiveQ q r s ∧ primitiveQ q r s ≤ (1-s^(1/q))^(1-2*q)*s^2 := by
  have hu := star_unit hq (scaled_unit hr hs)
  have hp := sub_pos.mpr (pow_unit (one_div_pos.mpr hq.1) hs).2
  have hsq := sub_nonneg.mpr (pow_le_one₀ hs.1.le hs.2.le (n := 2))
  have hk : 0 < k q s := Real.rpow_pos_of_pos hp _
  have hx : 0 ≤ xi q r s := mul_nonneg (sq_nonneg _) hu.1.le
  refine ⟨mul_nonneg (mul_nonneg hsq hk.le) hx, ?_⟩
  rw [show (1-2*q) = (-2*q)+1 by ring,Real.rpow_add_one hp.ne',mul_comm _ (1-s^(1/q))]
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (unit_power_le_sq hq hs) _) hk.le)
    (mul_le_of_le_one_right (sq_nonneg _) hu.2.le) hx (mul_pos hp hk).le

theorem primitiveQ_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (primitiveQ q r) (gapTerm q r s - edgeTerm q r s) s := by
  have hp := sub_pos.mpr (pow_unit (one_div_pos.mpr hq.1) hs).2
  have h₀ := hs.1
  have h₁ := hq.1
  have hk : HasDerivAt (k q) (k q s * 2*s^(1/q) / (s*(1-s^(1/q)))) s := by
    have ht := (Real.hasDerivAt_rpow_const (p := 1/q) (Or.inl h₀.ne')).const_sub 1
    apply (ht.rpow_const (p := -2*q) (Or.inl hp.ne')).congr_deriv
    rw [k, Real.rpow_sub_one h₀.ne',Real.rpow_sub_one hp.ne']
    field_simp
  have hx : DifferentiableAt ℝ (xi q r) s :=
    (differentiableAt_id.pow 2).mul ((star_diff hq _ (scaled_unit hr hs)).comp s
      (differentiableAt_id.const_mul r))
  have hd := ((((hasDerivAt_id' s).fun_pow 2).const_sub 1).mul hk).mul hx.hasDerivAt
  apply hd.congr_deriv
  rw [gapTerm,numerator,edgeTerm,denominator]
  norm_num
  clear hd hk hx
  field_simp
  ring

theorem Q_parts (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    (∫ s in Ioo (0:ℝ) 1, gapTerm q r s) = ∫ s in Ioo (0:ℝ) 1, edgeTerm q r s := by
  let g := fun s : ℝ => (1-s^(1/q))^(1-2*q)*s^2
  have hc : Continuous g := ((continuous_const.sub
    (continuous_id.rpow_const (fun _ => Or.inr (one_div_pos.mpr hq.1).le))).rpow_const
      (fun _ => Or.inr (by linarith [hq.2]))).mul (continuous_id.pow 2)
  have h₀ : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have he : g 0 = 0 := by simp [g]
    have hh : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := (hc.continuousAt (x := 0)).continuousWithinAt
    rwa [he] at hh
  have h₁ : Tendsto g (𝓝[<] 1) (𝓝 0) := by
    have he : g 1 = 0 := by simp [g,Real.zero_rpow (show 1-2*q ≠ 0 by linarith [hq.2])]
    rw [← he]
    exact (hc.continuousAt (x := 1)).continuousWithinAt
  have ha : Tendsto (primitiveQ q r) (𝓝[>] 0) (𝓝 0) := by
    have he : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo (0:ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds zero_lt_one)] with x hx hx' using ⟨hx,hx'⟩
    exact squeeze_zero' (he.mono fun x hx => (primitiveQ_bounds hq hr hx).1)
      (he.mono fun x hx => (primitiveQ_bounds hq hr hx).2) h₀
  have hb : Tendsto (primitiveQ q r) (𝓝[<] 1) (𝓝 0) := by
    have he : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Ioo (0:ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds zero_lt_one)] with x hx hx' using ⟨hx',hx⟩
    exact squeeze_zero' (he.mono fun x hx => (primitiveQ_bounds hq hr hx).1)
      (he.mono fun x hx => (primitiveQ_bounds hq hr hx).2) h₁
  have hi := (gap_integrable hq hr).integrable
  have hj := (edge_integrable hq hr).integrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (f' := fun s => gapTerm q r s - edgeTerm q r s) (fun _ hs => primitiveQ_deriv hq hr hs)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hi.sub hj)) ha hb
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    integral_sub hi hj,sub_self] at h
  exact sub_eq_zero.mp h

end Lp.Overlap
end

