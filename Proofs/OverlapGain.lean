import OverlapQ

noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Lp.Overlap

variable {q r z s t : ℝ}


def leftExtension (q t : ℝ) := L q (min t 1)

def slopeCap (q t : ℝ) := (1-L q t)^(1-q) / ((2:ℝ)^(-q)*q)

theorem slopeCap_tendsto (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Tendsto (slopeCap q) (𝓝 1) (𝓝 0) := by
  have hl := L_cont hq.1 (by linarith [hq.2])
  have hh : Continuous (slopeCap q) :=
    ((continuous_const.sub hl).rpow_const (fun _ => Or.inr (by linarith [hq.2]))).div_const _
  have he : slopeCap q 1 = 0 := by
    simp [slopeCap,L_one hq,Real.zero_rpow (show 1-q ≠ 0 by linarith [hq.2])]
  rw [← he]
  exact hh.continuousAt

theorem deriv_le_cap (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    deriv (L q) r ≤ slopeCap q r := by
  have hq₀ := hq.1
  have h₀ : 0 < (2:ℝ)^(-q)*q := by positivity
  have hu := L_inside hq hr
  have h₁ := sub_pos.mpr hu.2
  have he := Real.rpow_pos_of_pos h₁ (q-1)
  rw [(inverse_deriv hq hr).deriv,slopeCap,Dminus,show 1-q = -(q-1) by ring,
    Real.rpow_neg h₁.le,← one_div,← one_div,div_div]
  rw [mul_comm ((1-L q r)^(q-1))]
  apply one_div_le_one_div_of_le (mul_pos h₀ he)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (Real.rpow_nonneg (add_nonneg zero_le_one hu.1.le) _)) h₀.le

theorem leftExtension_one (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (leftExtension q) 0 1 := by
  rw [hasDerivAt_iff_tendsto]
  simp only [smul_zero,sub_zero]
  refine squeeze_zero' (Eventually.of_forall fun x => by positivity) ?_ (slopeCap_tendsto hq)
  filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
  change (0:ℝ) < t at ht
  rcases le_or_gt 1 t with h|h
  · rw [leftExtension,leftExtension,min_self,min_eq_right h,sub_self,norm_zero,mul_zero]
    exact div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
      (L_bounds hq.1 (by linarith [hq.2]) t).2) _)
        (mul_nonneg (by positivity) hq.1.le)
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht,h⟩
  have hlt := (L_inside hq ht').2
  rw [leftExtension,leftExtension,min_self,min_eq_left h.le,L_one hq,Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_neg (sub_neg.mpr h),abs_of_neg (sub_neg.mpr hlt),
    neg_sub,neg_sub,inv_mul_le_iff₀ (sub_pos.mpr h)]
  have h₁ := tangent_L hq ht' h.le le_rfl
  rw [L_one hq] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (deriv_le_cap hq ht') (sub_nonneg.mpr h.le))

theorem leftExtension_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    HasDerivAt (leftExtension q) (L q (min t 1) * (1-delta q (min t 1))/t) t := by
  rcases lt_trichotomy t 1 with h|rfl|h
  · rw [min_eq_left h.le,delta,sub_sub_cancel,w]
    have hh : t ∈ Ioo (0:ℝ) 1 := ⟨ht,h⟩
    have he : leftExtension q =ᶠ[𝓝 t] L q := by
      filter_upwards [Iio_mem_nhds h] with u hu
      exact congrArg (L q) (min_eq_left (show u ≤ 1 from le_of_lt hu))
    have hL := L_pos_unit hq hh
    apply ((inverse_slope hq hh).1.hasDerivAt.congr_of_eventuallyEq he).congr_deriv
    field_simp
  · simpa [delta_one hq] using leftExtension_one hq
  · rw [min_eq_right h.le,delta_one hq,sub_self,mul_zero,zero_div]
    apply (hasDerivAt_const t (L q 1)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with u hu
    exact congrArg (L q) (min_eq_right (show 1 ≤ u from le_of_lt hu))

theorem delta_tendsto (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Tendsto (delta q) (𝓝[<] 1) (𝓝 1) := by
  have h₀ : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Ioo (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds zero_lt_one)] with x hx hx' using ⟨hx',hx⟩
  have hd : Tendsto (deriv (L q)) (𝓝[<] 1) (𝓝 0) := by
    refine squeeze_zero' (h₀.mono fun t ht => (inverse_slope hq ht).2.1.le)
      (h₀.mono fun t ht => deriv_le_cap hq ht) ((slopeCap_tendsto hq).mono_left nhdsWithin_le_nhds)
  have hl : Tendsto (L q) (𝓝[<] 1) (𝓝 1) := by
    have h := ((L_cont hq.1 (by linarith [hq.2])).continuousAt
      (x := 1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [L_one hq] at h
  have hi : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [mul_zero,zero_div,sub_zero,delta,w] using
    (tendsto_const_nhds (x := (1:ℝ))).sub ((hi.mul hd).div hl one_ne_zero)

theorem shifted_to_one (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hrt : r ≤ t) (ht : t ≤ 1) :
    shifted q (slope0 q) r ≤ shifted q (slope0 q) t := by
  rcases ht.eq_or_lt with rfl|ht
  · have hi : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have he : Tendsto (shifted q (slope0 q)) (𝓝[<] 1) (𝓝 (shifted q (slope0 q) 1)) := by
      unfold shifted
      rw [delta_one hq]
      exact ((hi.pow 2).div (delta_tendsto hq) one_ne_zero).sub
        (tendsto_const_nhds.mul (hi.pow 2))
    apply ge_of_tendsto he
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds hr.2)] with x hx hx'
    have hh : r < x := hx'
    exact shifted_lower hq hr ⟨hr.1.trans hh,hx⟩ hh.le
  exact shifted_lower hq hr ⟨hr.1.trans_le hrt,ht⟩ hrt

theorem delta_bounded (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : t ∈ Ioc (0:ℝ) 1) :
    delta q t ∈ Ioc (0:ℝ) 1 := by
  rcases ht.2.eq_or_lt with h|h
  · rw [h,delta_one hq]
    exact ⟨zero_lt_one,le_rfl⟩
  exact Ioo_subset_Ioc_self (delta_range hq ⟨ht.1,h⟩)

theorem delta_change (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hrt : r ≤ t) (ht : t ≤ 1) :
    r^2 * (delta q t - delta q r) ≤ (1+|slope0 q|)*(t^2-r^2) := by
  have hh := shifted_to_one hq hr hrt ht
  have ha := delta_range hq hr
  have hb := delta_bounded hq (show t ∈ Ioc (0:ℝ) 1 from ⟨hr.1.trans_le hrt,ht⟩)
  have ha₀ := ha.1
  have hb₀ := hb.1
  unfold shifted at hh
  field_simp at hh
  calc
    _ ≤ (delta q r * (1 + (-slope0 q)*delta q t))*(t^2-r^2) := by linarith only [hh]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (pow_le_pow_left₀ hr.1.le hrt _))
      calc
        _ ≤ delta q r * (1 + |slope0 q|) := mul_le_mul_of_nonneg_left
          (add_le_add_left ((mul_le_mul_of_nonneg_right (neg_le_abs _) hb₀.le).trans
            (mul_le_of_le_one_right (abs_nonneg _) hb.2)) _) ha₀.le
        _ ≤ _ := mul_le_of_le_one_left (by positivity) ha.2.le

theorem trunc_square (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) :
    (truncArg q r z)^2-r^2 ≤ 2*(1-z) := by
  have hs := pow_unit hq.1 hz
  have ht : truncArg q r z ≤ 1 := min_le_right _ _
  have hrt : r ≤ truncArg q r z := le_min (le_div_self hr.1.le hs.1 hs.2.le) hr.2.le
  have hz' : z ≤ z^q := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2.le (show q ≤ 1 by linarith [hq.2])
  have hs' : truncArg q r z*z^q ≤ r := (le_div_iff₀ hs.1).mp (min_le_left _ _)
  have h : truncArg q r z-r ≤ 1-z := by
    linarith only [hs',hz',mul_le_of_le_one_left (sub_nonneg.mpr hs.2.le) ht]
  rw [sq_sub_sq]
  exact mul_le_mul (by linarith [hr.2]) h (sub_nonneg.mpr hrt) (by norm_num)

def gainConst (q t : ℝ) := (1 / L q t) * (2*(1+|slope0 q|)/t^2)

theorem gain_nonneg (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) : 0 ≤ gain q r z := by
  have hd := delta_range hq hr
  have h₀ := hd.1
  have h₁ := sub_pos.mpr hd.2
  have h₂ := weight_pos hq.2 1 hz
  have h₃ := hq.1
  exact le_trans (by positivity) (gain_lower hq hr hz (phi_sub_anti hq))

theorem gain_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) (ht : 0 < t) (htr : t ≤ r) :
    ‖gain q r z‖ ≤ gainConst q t * weight q 0 z := by
  have hs := pow_unit hq.1 hz
  have hd := delta_range hq hr
  have hv : r ≤ truncArg q r z := le_min (le_div_self hr.1.le hs.1 hs.2.le) hr.2.le
  have hv' : truncArg q r z ≤ 1 := min_le_right _ _
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht,htr.trans_lt hr.2⟩
  have hl := L_pos_unit hq ht'
  have hw := weight_pos hq.2 0 hz
  have hr' : truncRatio q r z ≤ 1/L q t := by
    refine (div_le_div_of_nonneg_right (L_bounds hq.1 (by linarith [hq.2]) _).2
      (L_pos_unit hq hr).le).trans ?_
    exact one_div_le_one_div_of_le hl ((L_incr hq.1).monotoneOn
      (Ioo_subset_Icc_self ht') (Ioo_subset_Icc_self hr) htr)
  have hδ : delta q (truncArg q r z)-delta q r ≤ 2*(1+|slope0 q|)/t^2*(1-z) := by
    have he := (delta_change hq hr hv hv').trans
      (mul_le_mul_of_nonneg_left (trunc_square hq hr hz)
        (by positivity : 0 ≤ (1:ℝ)+|slope0 q|))
    have h₂ : delta q (truncArg q r z)-delta q r ≤ 2*(1+|slope0 q|)/r^2*(1-z) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hr.1)]
      linarith only [he]
    exact h₂.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht)
        (pow_le_pow_left₀ ht.le htr _)) (sub_nonneg.mpr hz.2.le))
  have h₀ : 0 ≤ truncRatio q r z := zero_le_one.trans (trunc_bounds hq hr hz).1
  have h₁ := sub_pos.mpr hz.2
  have hz₀ := hz.1
  rw [Real.norm_eq_abs,abs_of_nonneg (gain_nonneg hq hr hz),gain,factor]
  calc
    _ ≤ weight q 0 z * z/(1-z) * ((1/L q t)*(2*(1+|slope0 q|)/t^2*(1-z))) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hδ h₀).trans
          (mul_le_mul_of_nonneg_right hr' (by positivity))) (by positivity)
    _ = gainConst q t * weight q 0 z * z := by
      unfold gainConst
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (by unfold gainConst; positivity) hz.2.le

theorem gain_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (gain q r) (Ioo 0 1) := by
  have hi := (weight_integrable hq.2 (by norm_num : (-1:ℝ) < 0)).integrable
  have hl := (L_cont hq.1 (by linarith [hq.2])).measurable
  have hd : Measurable (delta q) :=
    measurable_const.sub ((measurable_id.mul (measurable_deriv (L q))).div hl)
  have ht : Measurable (truncArg q r) := by unfold truncArg; fun_prop
  have hf : Measurable (factor q) := by unfold factor weight; fun_prop
  have hm : Measurable (gain q r) :=
    hf.mul (((hl.comp ht).div measurable_const).mul ((hd.comp ht).sub measurable_const))
  apply (hi.const_mul (gainConst q r)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact gain_bound hq hr hz hr.1 le_rfl

theorem loss_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => loss q t z) (-(1/r)*gain q r z) r := by
  have hs := (pow_unit hq.1 hz).1
  have h₀ := hr.1
  have h₁ := L_pos_unit hq hr
  have hd := ((leftExtension_deriv hq (div_pos h₀ hs)).comp r
    ((hasDerivAt_id' r).div_const (z^q))).fun_div (inverse_slope hq hr).1.hasDerivAt h₁.ne'
  apply ((hd.sub_const 1).const_mul (factor q z)).congr_deriv
  simp only [Function.comp_apply,leftExtension,gain,truncRatio,truncArg,delta,w]
  have h₃ : 0 < L q (min (r/z^q) 1) := h₁.trans_le
    ((L_incr hq.1).monotoneOn (Ioo_subset_Icc_self hr)
      ⟨(lt_min (div_pos h₀ hs) zero_lt_one).le,min_le_right _ _⟩
      (le_min (le_div_self h₀.le hs (pow_unit hq.1 hz).2.le) hr.2.le))
  field_simp
  ring

theorem loss_int_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => ∫ z in Ioo (0:ℝ) 1, loss q t z)
      (-(1/r) * ∫ z in Ioo (0:ℝ) 1, gain q r z) r := by
  have hi := (weight_integrable hq.2 (by norm_num : (-1:ℝ) < 0)).integrable
  refine integral_deriv_unit hr (F := loss q) (G := gain q) (a := fun t => -(1/t))
    (fun _ ht => loss_integrable hq ht) (gain_integrable hq hr)
    ((hi.const_mul (gainConst q (r/2))).const_mul (1/(r/2)))
    (fun _ ht _ hz => loss_deriv hq ht hz) ?_
  intro t ht z hz
  have h₀ := half_pos hr.1
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨h₀.trans ht.1,ht.2⟩
  rw [norm_mul,norm_neg,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr ht'.1)]
  exact mul_le_mul (one_div_le_one_div_of_le h₀ ht.1.le)
    (gain_bound hq ht' hz h₀ ht.1.le) (norm_nonneg _) (by positivity)

end Lp.Overlap
end

