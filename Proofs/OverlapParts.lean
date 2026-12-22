import OverlapPrimitive

noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Lp.Overlap

variable {q r z s t : ℝ}


/-! A first integration by parts replaces N by its regularized primitive
before taking any parameter derivative. -/

def pdiff (q r z : ℝ) := z^q*P q (r/z^q) - P q r
def puTerm (q r z : ℝ) := factor q z * pdiff q r z
def primitiveU (q r z : ℝ) := weight q 0 z * z * pdiff q r z

theorem pdiff_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : 0 < r)
    (hz : z ∈ Ioo (0:ℝ) 1) :
    ‖pdiff q r z‖ ≤ ((1+q)*r + ‖P q r‖)*(1-z) := by
  have hu := pow_unit hq.1 hz
  have hu₀ := hu.1
  have hq₀ := hq.1
  have he : z ≤ z^q := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2.le (show q ≤ 1 by linarith [hq.2])
  have hh : pdiff q r z = z^q*(P q (r/z^q) - P q r) + (z^q-1)*P q r := by
    unfold pdiff
    ring
  rw [hh]
  apply le_trans (norm_add_le _ _)
  rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_of_pos hu₀,
    Real.norm_eq_abs (z^q-1),abs_of_neg (sub_neg.mpr hu.2),neg_sub]
  calc
    _ ≤ z^q*((1+q)*(r/z^q-r)) + (1-z^q)*‖P q r‖ :=
      add_le_add_right (mul_le_mul_of_nonneg_left (P_lipschitz hq (le_div_self hr.le
        hu₀ hu.2.le)) hu₀.le) _
    _ = ((1+q)*r + ‖P q r‖)*(1-z^q) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left he _) (by positivity)

theorem puTerm_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : 0 < r) :
    IntegrableOn (puTerm q r) (Ioo 0 1) := by
  have hi := (weight_integrable hq.2 (by norm_num : (-1:ℝ) < 0)).integrable
  have hm := (P_cont hq).measurable
  have hh : Measurable (puTerm q r) := by unfold puTerm pdiff factor weight; fun_prop
  apply (hi.mul_const ((1+q)*r+‖P q r‖)).mono' hh.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have hw := weight_pos hq.2 0 hz
  have hf : 0 < factor q z := div_pos (mul_pos hw hz.1) (sub_pos.mpr hz.2)
  have h₀ := sub_pos.mpr hz.2
  have hq₀ := hq.1
  rw [puTerm,norm_mul,Real.norm_eq_abs,abs_of_pos hf]
  apply le_trans (mul_le_mul_of_nonneg_left (pdiff_bound hq hr hz) hf.le)
  unfold factor
  rw [← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ h₀.ne',mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hz.2.le) hw.le

theorem primitiveU_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : 0 < r)
    (hz : z ∈ Ioo (0:ℝ) 1) :
    ‖primitiveU q r z‖ ≤ (1-2*q)*((1+q)*r + ‖P q r‖)*z*(1-z)^(1-2*q) := by
  have hw := mul_pos (weight_pos hq.2 0 hz) hz.1
  rw [primitiveU,norm_mul,Real.norm_eq_abs,abs_of_pos hw]
  apply le_trans (mul_le_mul_of_nonneg_left (pdiff_bound hq hr hz) hw.le)
  rw [weight,Real.rpow_zero,one_mul,show (1-2*q) = -2*q+1 by ring,
    Real.rpow_add_one (sub_pos.mpr hz.2).ne']
  exact le_of_eq (by ring)

theorem primitiveU_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : 0 < r)
    (hz : z ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (primitiveU q r)
      ((1+q)*uTerm q r z - P q r * weight q 0 z + 2*q * puTerm q r z) z := by
  have hu := (pow_unit hq.1 hz).1
  have h₀ := hz.1
  have h₁ := sub_pos.mpr hz.2
  have hw : HasDerivAt (weight q 0) (2*q*weight q 0 z / (1-z)) z := by
    have hd := ((hasDerivAt_id' z).const_sub 1).rpow_const (p := -2*q) (Or.inl h₁.ne')
    unfold weight
    simp only [Real.rpow_zero,one_mul]
    apply (hd.const_mul (1-2*q)).congr_deriv
    rw [Real.rpow_sub_one h₁.ne']
    ring
  have hv := Real.hasDerivAt_rpow_const (p := q) (Or.inl h₀.ne')
  have he := (P_deriv hq _).comp z ((hasDerivAt_const z r).fun_div hv hu.ne')
  have hd := (hv.mul he).sub_const (P q r)
  apply ((hw.mul (hasDerivAt_id' z)).mul hd).congr_deriv
  simp only [Pi.mul_apply,Function.comp_apply,puTerm,pdiff,factor,uTerm]
  rw [P_formula hq (div_pos hr hu).le,Real.rpow_sub_one h₀.ne',
    show weight q q z = weight q 0 z * z^q by
      rw [weight,weight,Real.rpow_zero]; ring]
  field_simp
  ring

theorem U_primitive (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : 0 < r) :
    (1+q)*U q r = P q r - 2*q*(∫ z in Ioo (0:ℝ) 1, puTerm q r z) := by
  let g := fun z : ℝ => (1-2*q)*((1+q)*r + ‖P q r‖)*z*(1-z)^(1-2*q)
  have hc : Continuous g := (continuous_const.mul continuous_id).mul
    ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by linarith [hq.2])))
  have h₀ : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have he : g 0 = 0 := by simp [g]
    have hh : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := (hc.continuousAt (x := 0)).continuousWithinAt
    rwa [he] at hh
  have h₁ : Tendsto g (𝓝[<] 1) (𝓝 0) := by
    have he : g 1 = 0 := by simp [g,Real.zero_rpow (show 1-2*q ≠ 0 by linarith [hq.2])]
    rw [← he]
    exact (hc.continuousAt (x := 1)).continuousWithinAt
  have ha : Tendsto (primitiveU q r) (𝓝[>] 0) (𝓝 0) := by
    have he : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo (0:ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds zero_lt_one)] with x hx hx' using ⟨hx,hx'⟩
    exact squeeze_zero_norm' (he.mono fun x hx => primitiveU_bound hq hr hx) h₀
  have hb : Tendsto (primitiveU q r) (𝓝[<] 1) (𝓝 0) := by
    have he : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Ioo (0:ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds zero_lt_one)] with x hx hx' using ⟨hx',hx⟩
    exact squeeze_zero_norm' (he.mono fun x hx => primitiveU_bound hq hr hx) h₁
  have hi := (u_integrable hq.1 hq.2 r).integrable.const_mul (1+q)
  have hj := (weight_integrable hq.2 (by norm_num : (-1:ℝ) < 0)).integrable.const_mul (P q r)
  have hk := (puTerm_integrable hq hr).integrable.const_mul (2*q)
  have hij : Integrable (fun z => (1+q)*uTerm q r z - P q r * weight q 0 z)
      (volume.restrict (Ioo (0:ℝ) 1)) := hi.sub hj
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (f' := fun z => (1+q)*uTerm q r z - P q r * weight q 0 z + 2*q * puTerm q r z)
    (fun _ hz => primitiveU_deriv hq hr hz)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      ((hi.sub hj).add hk)) ha hb
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    integral_add hij hk,integral_sub hi hj,integral_const_mul,integral_const_mul,
    integral_const_mul,← betaMean,beta_mass hq] at h
  unfold U
  linarith only [h]

end Lp.Overlap
end

