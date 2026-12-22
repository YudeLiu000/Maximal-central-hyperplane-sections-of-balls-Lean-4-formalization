import OverlapParts

noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Lp.Overlap

variable {q r z s t : ℝ}


def fullLoss (q r z : ℝ) := factor q z * (L q (r/z^q) - L q r)

theorem fullLoss_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) (ht : r ≤ t) (ht' : t < 1) :
    ‖fullLoss q r z‖ ≤ weight q 0 z * (1/(1-t)) := by
  have hs := pow_unit hq.1 hz
  have hq' : q < 1 := by linarith [hq.2]
  have hz' : z ≤ z^q := by simpa using Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2.le hq'.le
  have hl := L_inside hq hr
  have hv := L_bounds hq.1 hq' (r/z^q)
  have hw := weight_pos hq.2 0 hz
  have hf := div_pos (mul_pos hw hz.1) (sub_pos.mpr hz.2)
  have ha := sub_pos.mpr hz.2
  have hb := sub_pos.mpr ht'
  have hs₀ := hs.1
  have hz₀ := hz.1
  have hr₀ := hr.1
  rw [fullLoss,factor,norm_mul,Real.norm_eq_abs,abs_of_pos hf,Real.norm_eq_abs]
  rcases le_total 1 (r/z^q) with h|h
  · have hz₁ := ((hz'.trans ((one_le_div hs₀).mp h)).trans ht)
    have he : |L q (r/z^q) - L q r| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hv.1,hv.2,hl.1,hl.2]
    apply le_trans (mul_le_of_le_one_right hf.le he)
    rw [← mul_div_assoc]
    simp only [mul_one]
    exact div_le_div₀ hw.le (mul_le_of_le_one_right hw.le hz.2.le) hb (sub_le_sub_left hz₁ _)
  have hr' := le_div_self hr₀.le hs₀ hs.2.le
  have hh := tangent_L hq hr hr' h
  have hm := (L_incr hq.1).monotoneOn (Ioo_subset_Icc_self hr)
    (show r/z^q ∈ Icc (0:ℝ) 1 from ⟨hr₀.le.trans hr',h⟩) hr'
  rw [abs_of_nonneg (sub_nonneg.mpr hm)]
  have hδ : L q (r/z^q) - L q r ≤ (1-z)/z := by
    have hd := (inverse_slope hq hr).2.2.trans hl.2
    calc
      _ ≤ (r/z^q-r)*deriv (L q) r := hh
      _ = (1-z^q)/z^q*(r*deriv (L q) r) := by field_simp
      _ ≤ (1-z^q)/z^q := mul_le_of_le_one_right
        (div_nonneg (sub_nonneg.mpr hs.2.le) hs₀.le) hd.le
      _ ≤ _ := div_le_div₀ ha.le (sub_le_sub_left hz' _) hz₀ hz'
  have he := mul_le_mul_of_nonneg_left hδ hf.le
  apply he.trans
  rw [show weight q 0 z*z/(1-z)*((1-z)/z) = weight q 0 z by field_simp]
  exact le_mul_of_one_le_right hw.le ((one_le_div hb).mpr (by linarith))

theorem puTerm_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (r : ℝ)
    (hz : z ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => puTerm q t z) (-(1+q)*fullLoss q r z) r := by
  have hs := (pow_unit hq.1 hz).1
  have hd := ((P_deriv hq _).comp r ((hasDerivAt_id' r).div_const (z^q))).const_mul (z^q)
  apply ((hd.sub (P_deriv hq r)).const_mul (factor q z)).congr_deriv
  unfold fullLoss
  field_simp
  ring

theorem fullLoss_meas (hq : q ∈ Ioo (0:ℝ) (1/2)) (r : ℝ) : Measurable (fullLoss q r) := by
  have hl := (L_cont hq.1 (by linarith [hq.2])).measurable
  unfold fullLoss factor weight
  fun_prop

theorem fullLoss_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fullLoss q r) (Ioo 0 1) := by
  have hi := (weight_integrable hq.2 (by norm_num : (-1:ℝ) < 0)).integrable
  apply (hi.mul_const (1/(1-r))).mono' (fullLoss_meas hq r).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact fullLoss_bound hq hr hz le_rfl hr.2

theorem puIntegral_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => ∫ z in Ioo (0:ℝ) 1, puTerm q t z)
      (-(1+q)*(∫ z in Ioo (0:ℝ) 1, fullLoss q r z)) r := by
  obtain ⟨a,ha,h₁⟩ := exists_between hr.2
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds hr.1 ha)
  have hi := (weight_integrable hq.2 (by norm_num : (-1:ℝ) < 0)).integrable
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := puTerm q)
    (F' := fun t z => -(1+q)*fullLoss q t z) hε ?_ (puTerm_integrable hq hr.1).integrable
    ((fullLoss_integrable hq hr).integrable.const_mul _).aestronglyMeasurable ?_
    ((hi.mul_const (1/(1-a))).const_mul (1+q)) ?_).2
  · filter_upwards [Ioi_mem_nhds hr.1] with t ht
    exact (puTerm_integrable hq (show 0 < t from ht)).integrable.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    intro t ht
    have hp : 0 < 1+q := by linarith [hq.1]
    rw [norm_mul,norm_neg,Real.norm_eq_abs,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (fullLoss_bound hq ⟨(he ht).1,(he ht).2.trans h₁⟩ hz
      (he ht).2.le h₁) hp.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact fun t _ => puTerm_deriv hq t hz

theorem U_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (U q) (-L q r + 2*q*(∫ z in Ioo (0:ℝ) 1, fullLoss q r z)) r := by
  have h₀ : 0 < 1+q := by linarith [hq.1]
  have he : U q =ᶠ[𝓝 r] fun t =>
      (P q t - 2*q*(∫ z in Ioo (0:ℝ) 1, puTerm q t z))/(1+q) := by
    filter_upwards [Ioi_mem_nhds hr.1] with t ht
    rw [← U_primitive hq (show 0 < t from ht),mul_div_cancel_left₀ _ h₀.ne']
  have hd := ((P_deriv hq r).sub ((puIntegral_deriv hq hr).const_mul (2*q))).div_const (1+q)
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  field_simp
  ring

end Lp.Overlap
end

