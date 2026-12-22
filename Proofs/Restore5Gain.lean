import Restore5Bounds
import Restore5Join

/-! Initial copy, §5. Feed the manuscript comparisons and the differentiated
overlap integral into the critical-point and overlap theorems. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap.Manuscript

variable {q r z t : ℝ}

theorem leftExtension_one (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (leftExtension q) 0 1 := by
  have hd := L_hasDerivAt_one hq
  rw [hasDerivAt_iff_tendsto] at hd ⊢
  simp only [smul_zero,sub_zero] at hd ⊢
  refine squeeze_zero' (Eventually.of_forall fun x => by positivity) ?_ hd
  refine Eventually.of_forall fun t => ?_
  rcases le_total t 1 with h|h
  · rw [leftExtension,leftExtension,min_self,min_eq_left h]
  rw [leftExtension,leftExtension,min_self,min_eq_right h,sub_self,norm_zero,mul_zero]
  positivity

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

theorem trunc_ratio_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => truncRatio q t z)
      (-(1/r)*(truncRatio q r z*(delta q (truncArg q r z)-delta q r))) r := by
  have hs := (pow_unit hq.1 hz).1
  have h₀ := hr.1
  have h₁ := L_pos_unit hq hr
  have hd := ((leftExtension_deriv hq (div_pos h₀ hs)).comp r
    ((hasDerivAt_id' r).div_const (z^q))).fun_div (inverse_slope hq hr).1.hasDerivAt h₁.ne'
  apply hd.congr_deriv
  simp only [Function.comp_apply,leftExtension,truncRatio,truncArg,delta,w]
  have h₃ : 0 < L q (min (r/z^q) 1) := h₁.trans_le
    ((L_incr hq.1).monotoneOn (Ioo_subset_Icc_self hr)
      ⟨(lt_min (div_pos h₀ hs) zero_lt_one).le,min_le_right _ _⟩
      (le_min (le_div_self h₀.le hs (pow_unit hq.1 hz).2.le) hr.2.le))
  field_simp
  ring

/-- On a fixed compact neighborhood of r take an upper bound for |δ'|.
If the truncated argument leaves a larger compact interval, 1-z is
bounded away from zero and we only need 0 < δ ≤ 1. -/
theorem delta_local_increment (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioo (r/2) ((1+r)/2), ∀ z ∈ Ioo (0:ℝ) 1,
      ‖delta q (truncArg q t z) - delta q t‖ ≤ C*(1-z) := by
  let d := (3+r)/4
  have hd : d < 1 := by unfold d; linarith [hr.2]
  have ha := half_pos hr.1
  have hD : ContinuousOn (deriv (delta q)) (Icc (r/2) d) := fun x hx =>
    (delta_analytic_inside hq ⟨ha.trans_le hx.1,hx.2.trans_lt hd⟩).deriv.continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  let C := |B|+4/(1-r)
  have h₀ := sub_pos.mpr hr.2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro t ht z hz
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ha.trans ht.1,by linarith [ht.2,hr.2]⟩
  let v := truncArg q t z
  have hs := pow_unit hq.1 hz
  have hv : t ≤ v := le_min (le_div_self ht'.1.le hs.1 hs.2.le) ht'.2.le
  have hv' : v ≤ 1 := min_le_right _ _
  have hvz : v-t ≤ 1-z := by
    have hz' : z ≤ z^q := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2.le (show q ≤ 1 by linarith [hq.2])
    have he : v*z^q ≤ t := (le_div_iff₀ hs.1).mp (min_le_left _ _)
    linarith only [he,hz',mul_le_of_le_one_left (sub_nonneg.mpr hs.2.le) hv']
  change ‖delta q v - delta q t‖ ≤ C*(1-z)
  rcases le_or_gt v d with h|h
  · rcases hv.eq_or_lt with htv|htv
    · rw [htv,sub_self,norm_zero]; exact mul_nonneg hC.le (sub_nonneg.mpr hz.2.le)
    have hp (x : ℝ) (hx : x ∈ Icc t v) : x ∈ Ioo (0:ℝ) 1 :=
      ⟨ht'.1.trans_le hx.1,(hx.2.trans h).trans_lt hd⟩
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (delta q) (deriv (delta q)) htv
      (fun x hx => (delta_analytic_inside hq (hp x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (delta_analytic_inside hq (hp x (Ioo_subset_Icc_self hx))).differentiableAt.hasDerivAt)
    have he' := (eq_div_iff (sub_pos.mpr htv).ne').mp he
    rw [← he',norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr hv)]
    have hle := hB x ⟨ht.1.le.trans hx.1.le,hx.2.le.trans h⟩
    apply mul_le_mul _ hvz (sub_nonneg.mpr hv) hC.le
    exact hle.trans ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
  have hh := delta_between_limits hq (show v ∈ Ioc (0:ℝ) 1 from ⟨ht'.1.trans_le hv,hv'⟩)
  have hi := delta_between_limits hq (Ioo_subset_Ioc_self ht')
  have hle : ‖delta q v-delta q t‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hh.1,hh.2,hi.1,hi.2]
  apply hle.trans
  have hu : 1 ≤ 4/(1-r)*(1-z) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h₀]
    unfold d at h
    linarith [ht.2]
  exact hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _))
    (sub_nonneg.mpr hz.2.le))

/-- The estimate ∂ᵣ ℛ = O(1-z) holds locally uniformly in r,
including at the joining value r=z^q. -/
theorem trunc_ratio_uniform (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioo (r/2) ((1+r)/2), ∀ z ∈ Ioo (0:ℝ) 1,
      ‖deriv (fun u => truncRatio q u z) t‖ ≤ C*(1-z) := by
  obtain ⟨C,hC,h⟩ := delta_local_increment hq hr
  have ha := half_pos hr.1
  have ht₀ : r/2 ∈ Ioo (0:ℝ) 1 := ⟨ha,by linarith [hr.2]⟩
  have hl := L_pos_unit hq ht₀
  refine ⟨1/(r/2)*(1/L q (r/2))*C,by positivity,?_⟩
  intro t ht z hz
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ha.trans ht.1,by linarith [ht.2,hr.2]⟩
  have hu : truncRatio q t z ≤ 1/L q (r/2) := by
    refine (div_le_div_of_nonneg_right (L_bounds hq.1 (by linarith [hq.2]) _).2
      (L_pos_unit hq ht').le).trans ?_
    exact one_div_le_one_div_of_le hl ((L_incr hq.1).monotoneOn
      (Ioo_subset_Icc_self ht₀) (Ioo_subset_Icc_self ht') ht.1.le)
  have h₀ : 0 ≤ truncRatio q t z := zero_le_one.trans (trunc_bounds hq ht' hz).1
  rw [(trunc_ratio_deriv hq ht' hz).deriv,norm_mul,norm_neg,norm_mul,
    Real.norm_of_nonneg (one_div_pos.mpr ht'.1).le,Real.norm_of_nonneg h₀,
    ← mul_assoc,mul_assoc _ C]
  exact mul_le_mul (mul_le_mul (one_div_le_one_div_of_le ha ht.1.le) hu h₀
    (by positivity)) (h t ht z hz) (norm_nonneg _) (by positivity)

theorem loss_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => loss q t z) (-(1/r)*gain q r z) r := by
  apply (((trunc_ratio_deriv hq hr hz).sub_const 1).const_mul (factor q z)).congr_deriv
  unfold gain
  ring

theorem loss_uniform (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioo (r/2) ((1+r)/2), ∀ z ∈ Ioo (0:ℝ) 1,
      ‖-(1/t)*gain q t z‖ ≤ C*weight q 0 z := by
  obtain ⟨C,hC,h⟩ := trunc_ratio_uniform hq hr
  refine ⟨C,hC,?_⟩
  intro t ht z hz
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨(half_pos hr.1).trans ht.1,by linarith [ht.2,hr.2]⟩
  have hf := weight_pos hq.2 0 hz
  have hz' := sub_pos.mpr hz.2
  have hp : 0 < factor q z := div_pos (mul_pos hf hz.1) hz'
  have he : -(1/t)*gain q t z = factor q z * deriv (fun u => truncRatio q u z) t := by
    rw [(trunc_ratio_deriv hq ht' hz).deriv,gain]
    ring
  rw [he,norm_mul,Real.norm_of_nonneg hp.le]
  refine (mul_le_mul_of_nonneg_left (h t ht z hz) hp.le).trans ?_
  rw [factor,← mul_assoc, mul_right_comm _ C,div_mul_cancel₀ _ hz'.ne',mul_comm C]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hf.le hz.2.le) hC.le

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
  obtain ⟨C,hC,h⟩ := loss_uniform hq hr
  refine (hi.const_mul (r*C)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have h₁ := h r ⟨half_lt_self hr.1,by linarith [hr.2]⟩ z hz
  rw [norm_mul,norm_neg,Real.norm_of_nonneg (one_div_pos.mpr hr.1).le,
    one_div,inv_mul_le_iff₀ hr.1,← mul_assoc] at h₁
  exact h₁

theorem loss_int_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => ∫ z in Ioo (0:ℝ) 1, loss q t z)
      (-(1/r) * ∫ z in Ioo (0:ℝ) 1, gain q r z) r := by
  obtain ⟨C,_,h⟩ := loss_uniform hq hr
  have hi := (weight_integrable hq.2 (by norm_num : (-1:ℝ) < 0)).integrable
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds (half_lt_self hr.1)
    (show r < (1+r)/2 by linarith [hr.2]))
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := loss q)
    (F' := fun t z => -(1/t)*gain q t z) hε ?_ (loss_integrable hq hr).integrable
    ((gain_integrable hq hr).integrable.const_mul (-(1/r))).aestronglyMeasurable ?_
    (hi.const_mul C) ?_).2
  · filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact (loss_integrable hq ht).integrable.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact fun t ht => h t (hε' ht) z hz
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact fun t ht => loss_deriv hq ⟨(half_pos hr.1).trans (hε' ht).1,
    (hε' ht).2.trans (by linarith [hr.2])⟩ hz

end Lp.Overlap.Manuscript
end
#print axioms Lp.Overlap.Manuscript.trunc_ratio_uniform
#print axioms Lp.Overlap.Manuscript.loss_int_deriv

