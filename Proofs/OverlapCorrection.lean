import OverlapU

noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Lp.Overlap

variable {q r z s t : ℝ}


/-! Isolating the inverse-branch correction on the interval (0,r^(1/q)). -/

def kCorrection (q a x : ℝ) := x*(1-L q (1/x^q))*(1-a*x)^(-1-2*q)
def integralK (q a : ℝ) := ∫ x in Ioo (0:ℝ) 1, kCorrection q a x
def K (q r : ℝ) := 2*q*(1-2*q) * ((r^(1/q))^2 * integralK q (r^(1/q))) / L q r

def residue (q r y : ℝ) := L q r * loss q r y - fullLoss q r y

theorem residue_eq (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) (z : ℝ) :
    residue q r z = factor q z * (L q (truncArg q r z) - L q (r/z^q)) := by
  have h₀ := L_pos_unit hq hr
  unfold residue loss truncRatio fullLoss
  field_simp
  ring

theorem residue_zero (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : r^(1/q) ≤ z) : residue q r z = 0 := by
  have ha := (pow_unit (one_div_pos.mpr hq.1) hr).1
  have hv := Real.rpow_le_rpow ha.le hz hq.1.le
  rw [one_div,Real.rpow_inv_rpow hr.1.le hq.1.ne'] at hv
  rw [residue_eq hq hr,truncArg,min_eq_left ((div_le_one (hr.1.trans_le hv)).mpr hv),
    sub_self,mul_zero]

theorem residue_scaled (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) :
    r^(1/q)*residue q r (r^(1/q)*z) =
      ((1-2*q)*(r^(1/q))^2) * kCorrection q (r^(1/q)) z := by
  have h₀ := hr.1
  have hu := pow_unit hq.1 hz
  have hs := hu.1
  have ha := pow_unit (one_div_pos.mpr hq.1) hr
  have hv := sub_pos.mpr (scaled_unit ha hz).2
  have he : r/(r^(1/q)*z)^q = 1/z^q := by
    rw [Real.mul_rpow ha.1.le hz.1.le,one_div q,Real.rpow_inv_rpow hr.1.le hq.1.ne']
    field_simp
  rw [residue_eq hq hr,truncArg,he,min_eq_right ((one_le_div hs).mpr hu.2.le),
    L_one hq,factor,weight,Real.rpow_zero,kCorrection,show -1-2*q = -2*q-1 by ring,
    Real.rpow_sub_one hv.ne']
  ring

theorem scale_integral (ht : 0 < t) (f : ℝ → ℝ) :
    (∫ z in Ioo (0:ℝ) t, f z) = ∫ z in Ioo (0:ℝ) 1, t * f (t*z) := by
  have hi : InjOn (fun x : ℝ => t*x) (Ioo (0:ℝ) 1) :=
    fun _ _ _ _ he => mul_left_cancel₀ ht.ne' he
  have hd : ∀ z ∈ Ioo (0:ℝ) 1,
      HasDerivWithinAt (fun x : ℝ => t*x) t (Ioo (0:ℝ) 1) z := by
    intro z _
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul t).hasDerivWithinAt
      (s := Ioo 0 1)
  have he : (fun x : ℝ => t*x) '' (Ioo (0:ℝ) 1) = Ioo (0:ℝ) t := by
    simpa only [mul_zero,mul_one] using image_mul_left_Ioo ht 0 1
  have h := integral_image_eq_integral_abs_deriv_smul (f' := fun _ => t)
    measurableSet_Ioo hd hi f
  simpa only [he,abs_of_pos ht,smul_eq_mul] using h

theorem residue_integral (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    (∫ z in Ioo (0:ℝ) 1, residue q r z) =
      ((1-2*q)*(r^(1/q))^2) * integralK q (r^(1/q)) := by
  have ha := pow_unit (one_div_pos.mpr hq.1) hr
  have he : (∫ z in Ioo (0:ℝ) 1, residue q r z) =
      ∫ z in Ioo (0:ℝ) (r^(1/q)), residue q r z := by
    rw [← integral_indicator measurableSet_Ioo,← integral_indicator measurableSet_Ioo]
    congr 1
    ext z
    by_cases hz : z ∈ Ioo (0:ℝ) (r^(1/q))
    · rw [indicator_of_mem hz,indicator_of_mem (show z ∈ Ioo (0:ℝ) 1 from
        ⟨hz.1,hz.2.trans ha.2⟩)]
    rw [indicator_of_notMem hz]
    by_cases hz' : z ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem hz']
      exact residue_zero hq hr (le_of_not_gt fun h => hz ⟨hz'.1,h⟩)
    exact indicator_of_notMem hz' _
  rw [he,scale_integral ha.1,integralK,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hz => residue_scaled hq hr hz

theorem W_expansion (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    W q r = 1 - 2*q*(∫ z in Ioo (0:ℝ) 1, loss q r z) + K q r := by
  have hL := L_pos_unit hq hr
  have h := residue_integral hq hr
  unfold residue at h
  rw [integral_sub ((loss_integrable hq hr).integrable.const_mul _) (fullLoss_integrable hq hr).integrable,
    integral_const_mul] at h
  rw [W,(U_deriv hq hr).deriv,K]
  field_simp
  linarith only [congrArg (fun x => 2*q*x) h]

variable {a : ℝ}

def kCorrectionSlope (q a z : ℝ) :=
    z*(1-L q (1/z^q))*z*(1+2*q)*(1-a*z)^(-1-2*q-1)

theorem kCorrection_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (ha : a ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) : 0 < kCorrection q a z := by
  have hq' : q < 1 := by linarith [hq.2]
  have hr := pow_unit hq.1 hz
  have h₁ : 1 < 1/z^q := (one_lt_div hr.1).mpr hr.2
  have hh : L q (1/z^q) < 1 := by
    rcases le_total (b q) (1/z^q) with h|h
    · rw [(vanish hq.1 hq' h).1]
      exact zero_lt_one
    exact (L_decr hq.1 hq' (left_mem_Icc.mpr (b_gt hq').le) ⟨h₁.le,h⟩ h₁).trans_eq
      (L_one hq)
  exact mul_pos (mul_pos hz.1 (sub_pos.mpr hh))
    (Real.rpow_pos_of_pos (sub_pos.mpr (scaled_unit ha hz).2) _)

theorem kCorrection_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) (ha : a ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (kCorrection q a) (Ioo 0 1) := by
  have hm := (L_cont hq.1 (by linarith [hq.2])).measurable
  have hh : Measurable (kCorrection q a) := by unfold kCorrection; fun_prop
  have hi : IntegrableOn (fun _ : ℝ => (1-a)^(-1-2*q)) (Ioo (0:ℝ) 1) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  apply hi.integrable.mono' hh.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have hp := sub_pos.mpr (scaled_unit ha hz).2
  have he := sub_le_sub_left (mul_le_of_le_one_right ha.1.le hz.2.le) (1:ℝ)
  have hl := L_bounds hq.1 (by linarith [hq.2]) (1/z^q)
  rw [Real.norm_eq_abs,abs_of_pos (kCorrection_pos hq ha hz),kCorrection]
  exact (mul_le_of_le_one_left (Real.rpow_nonneg hp.le _)
    ((mul_le_of_le_one_right hz.1.le (sub_le_self _ hl.1)).trans hz.2.le)).trans
      (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ha.2) he (by linarith [hq.1]))

theorem integralK_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (ha : a ∈ Ioo (0:ℝ) 1) :
    0 < integralK q a := integral_positive (kCorrection_integrable hq ha)
      (fun _ hz => (kCorrection_pos hq ha hz).le) zero_lt_one (Subset.refl _)
        (fun _ => kCorrection_pos hq ha)

theorem K_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < K q r := by
  have ha := pow_unit (one_div_pos.mpr hq.1) hr
  have h₀ := ha.1
  have h₁ := hq.1
  have h₂ : 0 < 1-2*q := by linarith [hq.2]
  have h₃ := integralK_pos hq ha
  have h₄ := L_pos_unit hq hr
  unfold K
  positivity

theorem kCorrection_deriv (ha : a ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    HasDerivAt (fun t => kCorrection q t z) (kCorrectionSlope q a z) a := by
  have hp := sub_pos.mpr (scaled_unit ha hz).2
  have hd := (((hasDerivAt_id' a).mul_const z).const_sub 1).rpow_const
    (p := -1-2*q) (Or.inl hp.ne')
  apply (hd.const_mul (z*(1-L q (1/z^q)))).congr_deriv
  unfold kCorrectionSlope
  ring

theorem kCorrectionSlope_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (ha : a ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) (hat : a ≤ t) (ht : t < 1) :
    0 ≤ kCorrectionSlope q a z ∧ kCorrectionSlope q a z ≤ (1+2*q)*(1-t)^(-1-2*q-1) := by
  have hp := sub_pos.mpr (scaled_unit ha hz).2
  have hl := L_bounds hq.1 (by linarith [hq.2]) (1/z^q)
  have h₀ := sub_nonneg.mpr hl.2
  have h₁ := hz.1
  have h₂ := hq.1
  have he := sub_le_sub_left ((mul_le_of_le_one_right ha.1.le hz.2.le).trans hat) (1:ℝ)
  have hh : z*(1-L q (1/z^q))*z ≤ 1 :=
    (mul_le_of_le_one_right (mul_nonneg h₁.le h₀) hz.2.le).trans
      ((mul_le_of_le_one_right h₁.le (sub_le_self _ hl.1)).trans hz.2.le)
  unfold kCorrectionSlope
  exact ⟨by positivity, mul_le_mul (mul_le_of_le_one_left (by positivity) hh)
    (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht) he (by linarith))
    (by positivity) (by positivity)⟩

end Lp.Overlap
end

