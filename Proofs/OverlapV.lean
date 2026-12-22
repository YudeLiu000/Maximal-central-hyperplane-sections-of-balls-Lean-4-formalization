import PhiInputs
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Lp.Overlap

variable {q r z s t : ℝ}


/-- The integral left after differentiating the second overlap. -/
def qMean (q r : ℝ) := ∫ z in Ioo (0:ℝ) 1, qTerm q r z

def qGrad (q r z : ℝ) := wStar q (r*z^q)*qTerm q r z

theorem star_unit (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    LStar q r ∈ Ioo (0:ℝ) 1 := by
  refine ⟨star_pos hq hr,?_⟩
  exact (scaled_unit (delta_range hq hr) (L_inside hq hr)).2

theorem qTerm_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) : 0 < qTerm q r z :=
  mul_pos (weight_pos hq.2 _ hz) (star_pos hq (scaled_unit hr (pow_unit hq.1 hz)))

theorem qTerm_le_weight (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) : qTerm q r z ≤ weight q (2*q-1) z :=
  mul_le_of_le_one_right (weight_pos hq.2 _ hz).le
    (star_unit hq (scaled_unit hr (pow_unit hq.1 hz))).2.le


theorem wStar_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    wStar q r ≤ 3 + |1 + 2*slope0 q| := by
  have hd := delta_range hq hr
  linarith only [wStar_upper hq hr,
    mul_le_mul_of_nonneg_right (neg_le_abs (1+2*slope0 q)) hd.1.le,
    mul_le_of_le_one_right (abs_nonneg (1+2*slope0 q)) hd.2.le]

theorem LStar_meas (hq : q ∈ Ioo (0:ℝ) (1/2)) : Measurable (LStar q) := by
  have hl := (L_cont hq.1 (by linarith [hq.2])).measurable
  exact (measurable_const.sub ((measurable_id.mul (measurable_deriv (L q))).div hl)).mul hl

theorem wStar_meas (hq : q ∈ Ioo (0:ℝ) (1/2)) : Measurable (wStar q) :=
  (measurable_id.mul (measurable_deriv (LStar q))).div (LStar_meas hq)

theorem qTerm_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (qTerm q r) (Ioo 0 1) := by
  have hi := (weight_integrable hq.2 (by linarith [hq.1] : -1 < 2*q-1)).integrable
  have hm := (LStar_meas hq).comp (by fun_prop : Measurable (fun z : ℝ => r*z^q))
  apply hi.mono' (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  change ‖qTerm q r z‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_pos (qTerm_pos hq hr hz)]
  exact qTerm_le_weight hq hr hz

theorem qGrad_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) :
    ‖qGrad q r z‖ ≤ (3+|1+2*slope0 q|)*weight q (2*q-1) z := by
  have hu := scaled_unit hr (pow_unit hq.1 hz)
  have hp := qTerm_pos hq hr hz
  rw [qGrad,Real.norm_eq_abs,abs_of_pos (mul_pos (wStar_pos hq hu) hp)]
  exact mul_le_mul (wStar_bound hq hu) (qTerm_le_weight hq hr hz) hp.le (by positivity)

theorem qGrad_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (qGrad q r) (Ioo 0 1) := by
  have hi := (weight_integrable hq.2 (by linarith [hq.1] : -1 < 2*q-1)).integrable
  have hm := (wStar_meas hq).comp (by fun_prop : Measurable (fun z : ℝ => r*z^q))
  apply (hi.const_mul (3+|1+2*slope0 q|)).mono'
    (hm.aestronglyMeasurable.mul (qTerm_integrable hq hr).integrable.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact qGrad_bound hq hr hz

theorem qMean_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < qMean q r := integral_positive (qTerm_integrable hq hr)
      (fun _ hz => (qTerm_pos hq hr hz).le) zero_lt_one (Subset.refl _) (fun _ => qTerm_pos hq hr)

/-- The scale derivative in lines 1274–1276, before composing with r z^q. -/
theorem M_unit_log (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (M q) r ∧
    delta q r = -(r*deriv (M q) r) / M q r := by
  have hL := L_pos_unit hq hr
  have hM : M q =ᶠ[𝓝 r] fun t => L q t/t := by
    filter_upwards [Ioi_mem_nhds hr.1] with t ht using if_neg (show 0 < t from ht).ne'
  have hd := (((inverse_slope hq hr).1.hasDerivAt.fun_div (hasDerivAt_id' r)
    hr.1.ne').congr_of_eventuallyEq hM)
  have hp := hr.1
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,delta,w,M,if_neg hr.1.ne']
  field_simp
  ring

theorem M_unit_identity (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (M q) r ∧
    -(r^2)*deriv (M q) r = delta q r * L q r := by
  obtain ⟨hd,he⟩ := M_unit_log hq hr
  have hL := L_pos_unit hq hr
  have hp := hr.1
  refine ⟨hd,?_⟩
  rw [he,M,if_neg hr.1.ne']
  field_simp

theorem M_unit_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (M q) (-LStar q r / r^2) r := by
  obtain ⟨h,h'⟩ := M_unit_identity hq hr
  apply h.hasDerivAt.congr_deriv
  rw [LStar,← h',neg_mul,neg_neg,mul_div_cancel_left₀ _ (sq_pos_of_pos hr.1).ne']
theorem vTerm_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => vTerm q t z) (-(2*q/r^2) * qTerm q r z) r := by
  have hu := pow_unit hq.1 hz
  have hv := scaled_unit hr hu
  have h₀ := hr.1
  have h₁ := hu.1
  have hw : weight q (3*q-1) z = weight q (2*q-1) z * z^q := by
    unfold weight
    rw [show 3*q-1 = 2*q-1+q by ring, Real.rpow_add hz.1]
    ring
  have hd := ((M_unit_deriv hq hv).comp r
    ((hasDerivAt_id' r).mul_const (z^q))).const_mul (2*q * weight q (3*q-1) z)
  apply hd.congr_deriv
  rw [hw,qTerm]
  field_simp

theorem qTerm_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => qTerm q t z) (1/r * qGrad q r z) r := by
  have hv := scaled_unit hr (pow_unit hq.1 hz)
  have h₀ := hr.1
  have h₁ := star_pos hq hv
  have hd := ((star_diff hq _ hv).hasDerivAt.comp r
    ((hasDerivAt_id' r).mul_const (z^q))).const_mul (weight q (2*q-1) z)
  apply hd.congr_deriv
  rw [qGrad,qTerm,wStar]
  field_simp

theorem integral_deriv_unit (hr : r ∈ Ioo (0:ℝ) 1) {F G : ℝ → ℝ → ℝ} {a B : ℝ → ℝ}
    (hf : ∀ t ∈ Ioo (0:ℝ) 1, IntegrableOn (F t) (Ioo 0 1))
    (hg : IntegrableOn (G r) (Ioo 0 1))
    (hb : IntegrableOn B (Ioo 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun t => F t z) (a t * G t z) t)
    (hle : ∀ t ∈ Ioo (r/2) 1, ∀ z ∈ Ioo (0:ℝ) 1, ‖a t * G t z‖ ≤ B z) :
    HasDerivAt (fun t => ∫ z in Ioo (0:ℝ) 1, F t z) (a r * ∫ z in Ioo (0:ℝ) 1, G r z) r := by
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds (half_lt_self hr.1) hr.2)
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
    (F' := fun t z => a t * G t z) hε ?_ (hf r hr).integrable
    (hg.integrable.const_mul (a r)).aestronglyMeasurable ?_ hb.integrable ?_).2
  · filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact (hf t ht).integrable.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact fun t ht => hle t (hε' ht) z hz
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact fun t ht => hd t ⟨(half_pos hr.1).trans (hε' ht).1,(hε' ht).2⟩ z hz


theorem V_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (V q) (-(2*q/r^2)*qMean q r) r := by
  have hi := (weight_integrable hq.2 (by linarith [hq.1] : -1 < 2*q-1)).integrable
  refine integral_deriv_unit hr (F := vTerm q) (G := qTerm q) (a := fun t => -(2*q/t^2))
    (fun _ ht => v_integrable hq.1 hq.2 ht.1) (qTerm_integrable hq hr)
    (hi.const_mul (2*q/(r/2)^2)) (fun _ ht _ hz => vTerm_deriv hq ht hz) ?_
  intro t ht z hz
  have h₀ := half_pos hr.1
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨h₀.trans ht.1,ht.2⟩
  have hq₀ := hq.1
  rw [norm_mul, norm_neg, Real.norm_eq_abs,abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_pos (qTerm_pos hq ht' hz)]
  exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h₀)
    (pow_le_pow_left₀ h₀.le ht.1.le _)) (qTerm_le_weight hq ht' hz)
    (qTerm_pos hq ht' hz).le (by positivity)

theorem qMean_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (qMean q) (1/r * ∫ z in Ioo (0:ℝ) 1, qGrad q r z) r := by
  have hi := (weight_integrable hq.2 (by linarith [hq.1] : -1 < 2*q-1)).integrable
  refine integral_deriv_unit hr (F := qTerm q) (G := qGrad q) (a := fun t => 1/t)
    (fun _ ht => qTerm_integrable hq ht) (qGrad_integrable hq hr)
    ((hi.const_mul (3+|1+2*slope0 q|)).const_mul (1/(r/2)))
    (fun _ ht _ hz => qTerm_deriv hq ht hz) ?_
  intro t ht z hz
  have h₀ := half_pos hr.1
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨h₀.trans ht.1,ht.2⟩
  rw [norm_mul, Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr ht'.1)]
  exact mul_le_mul (one_div_le_one_div_of_le h₀ ht.1.le) (qGrad_bound hq ht' hz)
    (norm_nonneg _) (by positivity)

theorem Q_density (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    r^2 * L q r * Q q r = 2*q * qMean q r := by
  rw [Q,(V_deriv hq hr).deriv]
  have h₀ := hr.1
  have h₁ := L_pos_unit hq hr
  field_simp

theorem Q_pos_unit (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < Q q r := by
  rw [Q,(V_deriv hq hr).deriv,neg_mul,neg_neg]
  have hm := qMean_pos hq hr
  have h₀ := hr.1
  have h₁ := L_pos_unit hq hr
  have h₂ := hq.1
  positivity

theorem Q_diff (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (Q q) r := by
  have he : Q q =ᶠ[𝓝 r] fun t => 2*q * qMean q t / (t^2 * L q t) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    rw [← Q_density hq ht,mul_div_cancel_left₀ _ (mul_pos (sq_pos_of_pos ht.1)
      (L_pos_unit hq ht)).ne']
  exact (((qMean_deriv hq hr).differentiableAt.const_mul (2*q)).div
    ((differentiableAt_id.pow 2).mul (inverse_slope hq hr).1)
      (mul_pos (sq_pos_of_pos hr.1) (L_pos_unit hq hr)).ne').congr_of_eventuallyEq he

theorem T_scaled (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    T q r * qMean q r = 2 * qMean q r + ∫ z in Ioo (0:ℝ) 1, qGrad q r z := by
  have he : (fun t => t^2 * L q t * Q q t) =ᶠ[𝓝 r] fun t => 2*q * qMean q t := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact Q_density hq ht
  have hd := ((((hasDerivAt_id' r).fun_pow 2).mul
    (inverse_slope hq hr).1.hasDerivAt).mul (Q_diff hq hr).hasDerivAt).unique
    (((qMean_deriv hq hr).const_mul (2*q)).congr_of_eventuallyEq he)
  have h₀ := hr.1
  have h₁ := L_pos_unit hq hr
  have h₂ := Q_pos_unit hq hr
  have h₃ := hq.1
  norm_num at hd
  apply mul_left_cancel₀ (show 2*q ≠ 0 by positivity)
  rw [mul_add,mul_left_comm (2*q) (2:ℝ),mul_left_comm (2*q) (T q r),← Q_density hq hr]
  unfold T delta w
  field_simp at hd ⊢
  linarith only [hd]

end Lp.Overlap
end

