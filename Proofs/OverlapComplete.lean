import OverlapCorrection

noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Lp.Overlap

variable {q r z s t : ℝ}


variable {a : ℝ}

theorem integralK_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (integralK q) (∫ z in Ioo (0:ℝ) 1, kCorrectionSlope q a z) a := by
  obtain ⟨d,had,hd⟩ := exists_between ha.2
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds ha.1 had)
  have hi : IntegrableOn (fun _ : ℝ => (1+2*q)*(1-d)^(-1-2*q-1)) (Ioo (0:ℝ) 1) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hl := (L_cont hq.1 (by linarith [hq.2])).measurable
  have hm : Measurable (kCorrectionSlope q a) := by unfold kCorrectionSlope; fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := kCorrection q)
    (F' := kCorrectionSlope q) hε ?_ (kCorrection_integrable hq ha).integrable
    hm.aestronglyMeasurable ?_ hi.integrable ?_).2
  · filter_upwards [Ioo_mem_nhds ha.1 ha.2] with t ht
    exact (kCorrection_integrable hq ht).integrable.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    intro t ht
    have hh := kCorrectionSlope_bound hq
      (show t ∈ Ioo (0:ℝ) 1 from ⟨(he ht).1,(he ht).2.trans hd⟩) hz (he ht).2.le hd
    rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
    exact hh.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact fun t ht => kCorrection_deriv
      (show t ∈ Ioo (0:ℝ) 1 from ⟨(he ht).1,(he ht).2.trans hd⟩) hz q

theorem K_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (K q) r ∧ (2/q - w q r)*K q r ≤ r * deriv (K q) r := by
  have ha := pow_unit (one_div_pos.mpr hq.1) hr
  have hL := L_pos_unit hq hr
  have hp := Real.hasDerivAt_rpow_const (p := 1/q) (Or.inl hr.1.ne')
  have hd := ((((hp.fun_pow 2).mul ((integralK_deriv hq ha).comp r hp)).const_mul
    (2*q*(1-2*q))).fun_div (inverse_slope hq hr).1.hasDerivAt hL.ne')
  refine ⟨hd.differentiableAt,?_⟩
  have hi : 0 ≤ ∫ z in Ioo (0:ℝ) 1, kCorrectionSlope q (r^(1/q)) z := by
    apply setIntegral_nonneg measurableSet_Ioo
    exact fun _ hz => (kCorrectionSlope_bound hq ha hz le_rfl ha.2).1
  have h₀ := hr.1
  have h₁ := hq.1
  have h₂ : 0 < 1-2*q := by linarith [hq.2]
  have h₃ := ha.1
  rw [show deriv (K q) r = _ from hd.deriv,Real.rpow_sub_one h₀.ne']
  simp only [Function.comp_apply,Pi.mul_apply]
  apply sub_nonneg.mp
  convert (show 0 ≤ 2*q*(1-2*q)*(r^(1/q))^3 / (q*L q r) *
    (∫ z in Ioo (0:ℝ) 1, kCorrectionSlope q (r^(1/q)) z) from by positivity) using 1
  unfold K w
  norm_num
  field_simp
  ring

theorem W_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (W q) r ∧
      2*q*(∫ z in Ioo (0:ℝ) 1, gain q r z) + (2/q - w q r)*K q r ≤ r * deriv (W q) r := by
  obtain ⟨hk,hk'⟩ := K_deriv hq hr
  have he : W q =ᶠ[𝓝 r] fun t =>
      1 - 2*q*(∫ z in Ioo (0:ℝ) 1, loss q t z) + K q t := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact W_expansion hq ht
  have hd := ((((loss_int_deriv hq hr).const_mul (2*q)).const_sub 1).add
    hk.hasDerivAt).congr_of_eventuallyEq he
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,mul_add]
  exact add_le_add (le_of_eq (by have h₀ := hr.1; field_simp)) hk'

/-- The integral hypotheses of the critical-point proof all hold for the
actual overlap averages, for every exponent in the open range. -/
theorem analyticIdentities (hq : q ∈ Ioo (0:ℝ) (1/2)) : AnalyticIdentities q where
  regular _ hr := ⟨(U_deriv hq hr).differentiableAt,(V_deriv hq hr).differentiableAt,
    (W_deriv hq hr).1,Q_diff hq hr⟩
  gain_int _ hr := gain_integrable hq hr
  expansion r hr := ⟨K q r,K_pos hq hr,W_expansion hq hr,(W_deriv hq hr).2⟩
  density _ _ hr := Q_density hq hr
  log_derivative _ _ hr := Q_log_derivative hq hr
  parts _ _ hr := Q_parts hq hr

theorem criticalInputs (hq : q ∈ Ioo (0:ℝ) (1/2)) : CriticalInputs q :=
  (analyticIdentities hq).criticalInputs hq

theorem unconditionalOverlapData (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Arc.OverlapData (U q) (V q) (b q) :=
  (analyticIdentities hq).overlapData hq

end Lp.Overlap
end

#print axioms Lp.Overlap.unconditionalOverlapData

