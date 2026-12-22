import Exact5Origin

/-! Differentiate the manuscript denominator after the change of variable,
using the uniform fifth order estimate at zero. -/

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace Lp.Overlap.Manuscript
variable {q r s d : ℝ}

theorem k_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : s ∈ Ioo (0:ℝ) 1) :
    0 < k q s :=
  Real.rpow_pos_of_pos (sub_pos.mpr (pow_unit (one_div_pos.mpr hq.1) hs).2) _

theorem k_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) : IntegrableOn (k q) (Ioo 0 1) := by
  have hi := (weight_integrable hq.2 (by norm_num : (-1:ℝ)<0)).integrable
  have hm : Measurable (k q) := by unfold k; fun_prop
  apply (hi.div_const (1-2*q)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have ha : 0 < 1-2*q := by linarith [hq.2]
  change ‖k q s‖ ≤ weight q 0 s / (1-2*q)
  rw [Real.norm_of_nonneg (k_pos hq hs).le,weight, Real.rpow_zero,one_mul,
    mul_div_cancel_left₀ _ ha.ne']
  exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2)
    (sub_le_sub_left ((unit_power_le_sq hq hs).trans
      (by nlinarith [hs.1,hs.2])) _) (by linarith [hq.1])

def radialTerm (q r s : ℝ) := numerator q r s - 2*denominator q r s

theorem radialTerm_eq (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    radialTerm q r s = k q s * (r * deriv (fun t => xi q t s) r) / s := by
  rw [radialTerm,numerator_eq hq hr hs (star_diff hq _ (scaled_unit hr hs)),
    xi_radial hq hr hs,denominator]
  ring

theorem denominator_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => denominator q t s) ((1/r) * radialTerm q r s) r := by
  have hv := scaled_unit hr hs
  have hd : DifferentiableAt ℝ (fun t => xi q t s) r :=
    (((star_diff hq _ hv).comp r (differentiableAt_id.mul_const s)).const_mul _)
  apply ((hd.hasDerivAt.const_mul (k q s)).div_const s).congr_deriv
  rw [radialTerm_eq hq hr hs]
  have hr₀ := hr.1
  field_simp

theorem scaled_bounds (hq : q ∈ Ioo (0:ℝ) (1/2)) (hd : d ∈ Ioo (0:ℝ) 1) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioo 0 1) ∧
      ∀ t ∈ Ioc (0:ℝ) d, ∀ s ∈ Ioo (0:ℝ) 1,
       ‖denominator q t s‖ ≤ B s ∧ ‖radialTerm q t s‖ ≤ B s := by
  obtain ⟨C,hC,h⟩ := xi_fifth hq hd
  refine ⟨fun s => k q s * C,(k_integrable hq).integrable.mul_const C,?_⟩
  intro t ht z hz
  have hk := k_pos hq hz
  have hle (x : ℝ) (hx : ‖x‖ ≤ C * z^5) : ‖k q z * x / z‖ ≤ k q z * C := by
    rw [norm_div,norm_mul,Real.norm_of_nonneg hk.le,Real.norm_of_nonneg hz.1.le,
      div_le_iff₀ hz.1,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left
      (show z^5 ≤ z by rw [pow_succ]; exact mul_le_of_le_one_left hz.1.le (pow_le_one₀ hz.1.le hz.2.le)) hC.le)) hk.le
  rw [denominator,radialTerm_eq hq ⟨ht.1,ht.2.trans_lt hd.2⟩ hz]
  exact ⟨hle _ (h t ht z hz).1,hle _ (h t ht z hz).2⟩

theorem scaled_integrals (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (denominator q r) (Ioo 0 1) ∧ IntegrableOn (radialTerm q r) (Ioo 0 1) := by
  obtain ⟨B,hB,h⟩ := scaled_bounds hq hr
  have hm : Measurable (denominator q r) := by
    have hL := LStar_meas hq
    unfold denominator xi k
    fun_prop
  have hn : Measurable (radialTerm q r) := by
    have hL : Measurable (deriv (xi q r)) := measurable_deriv _
    unfold radialTerm numerator k
    fun_prop
  constructor
  · apply hB.integrable.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz using
      (h _ ⟨hr.1,le_rfl⟩ z hz).1
  apply hB.integrable.mono' hn.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz using
    (h _ ⟨hr.1,le_rfl⟩ z hz).2

theorem numerator_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (numerator q r) (Ioo 0 1) := by
  obtain ⟨ha,hb⟩ := scaled_integrals hq hr
  apply (hb.integrable.add (ha.integrable.const_mul 2)).congr
  exact Eventually.of_forall fun z => sub_add_cancel _ _

theorem denominator_int_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => ∫ s in Ioo (0:ℝ) 1, denominator q t s)
      (1/r * ((∫ s in Ioo (0:ℝ) 1, numerator q r s) -
        2*(∫ s in Ioo (0:ℝ) 1, denominator q r s))) r := by
  obtain ⟨d,hd,hd'⟩ := exists_between hr.2
  obtain ⟨B,hB,h⟩ := scaled_bounds hq ⟨hr.1.trans hd,hd'⟩
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds (half_lt_self hr.1) hd)
  obtain ⟨ha,hb⟩ := scaled_integrals hq hr
  rw [← integral_const_mul (2:ℝ),← integral_sub (numerator_integrable hq hr).integrable
    (ha.integrable.const_mul 2),← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := denominator q)
    (F' := fun t z => 1/t * radialTerm q t z) hε ?_ ha.integrable
    (hb.integrable.const_mul _).aestronglyMeasurable ?_
    (hB.integrable.const_mul (1/(r/2))) ?_).2
  · filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact (scaled_integrals hq ht).1.integrable.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    intro t ht
    have ht₀ := (half_pos hr.1).trans (he ht).1
    rw [norm_mul,Real.norm_of_nonneg (one_div_pos.mpr ht₀).le]
    exact mul_le_mul (one_div_le_one_div_of_le (half_pos hr.1) (he ht).1.le)
      (h _ ⟨ht₀,(he ht).2.le⟩ z hz).2 (norm_nonneg _) (one_div_pos.mpr (half_pos hr.1)).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact fun t ht => denominator_deriv hq ⟨(half_pos hr.1).trans (he ht).1,
      (he ht).2.trans hd'⟩ hz

theorem Q_diff (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (Q q) r := by
  have he : Q q =ᶠ[𝓝 r] fun t => 2*(1-2*q) * (∫ s in Ioo (0:ℝ) 1, denominator q t s) /
      (t^2 * L q t) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    rw [← (Q_density_scaled hq ht).1,mul_div_cancel_left₀ _ (mul_pos (sq_pos_of_pos ht.1)
      (L_pos_unit hq ht)).ne']
  exact (((denominator_int_deriv hq hr).differentiableAt.const_mul (2*(1-2*q))).div
    ((differentiableAt_id.pow 2).mul (inverse_slope hq hr).1)
      (mul_pos (sq_pos_of_pos hr.1) (L_pos_unit hq hr)).ne').congr_of_eventuallyEq he

theorem Q_log_derivative (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    T q r = (∫ s in Ioo (0:ℝ) 1, numerator q r s) /
      (∫ s in Ioo (0:ℝ) 1, denominator q r s) := by
  have he : (fun t => t^2 * L q t * Q q t) =ᶠ[𝓝 r]
      fun t => 2*(1-2*q) * (∫ s in Ioo (0:ℝ) 1, denominator q t s) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact (Q_density_scaled hq ht).1
  have hd := ((((hasDerivAt_id' r).fun_pow 2).mul
    (inverse_slope hq hr).1.hasDerivAt).mul (Q_diff hq hr).hasDerivAt).unique
    (((denominator_int_deriv hq hr).const_mul (2*(1-2*q))).congr_of_eventuallyEq he)
  have h₀ := hr.1
  have h₁ := L_pos_unit hq hr
  have h₂ := Q_pos_unit hq hr
  have h₃ : 0 < 1-2*q := by linarith [hq.2]
  have hi := (scaled_integrals hq hr).1
  have hp : 0 < ∫ s in Ioo (0:ℝ) 1, denominator q r s := integral_positive hi
    (fun _ hu => (denominator_pos hq hr hu).le) zero_lt_one (Subset.refl _)
    (fun _ hu => denominator_pos hq hr hu)
  norm_num at hd
  apply (eq_div_iff hp.ne').mpr
  apply mul_left_cancel₀ (show 2*(1-2*q) ≠ 0 by positivity)
  rw [mul_left_comm (2*(1-2*q)) (T q r),← (Q_density_scaled hq hr).1]
  unfold T delta w
  field_simp at hd ⊢
  linarith only [hd,(Q_density_scaled hq hr).1]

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


end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.Q_log_derivative
#print axioms Lp.Overlap.Manuscript.Q_parts
