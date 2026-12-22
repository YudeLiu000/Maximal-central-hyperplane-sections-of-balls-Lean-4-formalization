import PhiBounds

/-!
# Remaining hypotheses for curvature in Section 5

The monotonicity, tangent bounds and inverse-branch differentiability
have been proved separately. We also evaluate the tangent term in W
by integration by parts, including the endpoint singularity.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap
variable {q r x : ℝ}

def primitive (q x : ℝ) := (1-2*q)*(x^(1-q)-x)*(1-x)^(-2*q)

theorem primitive_bounds (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ primitive q x ∧ primitive q x ≤ (1-2*q)*(1-x)^(1-2*q) := by
  have ha : 0 < 1-2*q := by linarith [hq.2]
  have he : x ≤ x^(1-q) := Real.self_le_rpow_of_le_one hx.1 hx.2 (by linarith [hq.1])
  have hl := Real.rpow_le_one hx.1 hx.2 (by linarith [hq.2] : 0 ≤ 1-q)
  have hh := Real.rpow_nonneg (sub_nonneg.mpr hx.2) (-2*q)
  unfold primitive
  refine ⟨mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr he)) hh,?_⟩
  rw [show 1-2*q = 1+(-2*q) by ring, Real.rpow_add' (sub_nonneg.mpr hx.2)
    (by linarith : 1+(-2*q) ≠ 0),Real.rpow_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (sub_le_sub hl (le_refl x)) hh) (by linarith)

theorem primitive_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ContinuousOn (primitive q) (Icc 0 1) := by
  intro x hx
  have ha : 0 < 1-2*q := by linarith [hq.2]
  rcases hx.2.eq_or_lt with he|he
  · subst x
    have hc : Continuous (fun y : ℝ => (1-2*q)*(1-y)^(1-2*q)) :=
      continuous_const.mul ((Real.continuous_rpow_const ha.le).comp
        (continuous_const.sub continuous_id))
    have ht : Tendsto (fun y : ℝ => (1-2*q)*(1-y)^(1-2*q)) (𝓝[Icc (0:ℝ) 1] 1) (𝓝 0) := by
      simpa only [sub_self,Real.zero_rpow ha.ne',mul_zero] using
        (hc.continuousWithinAt (x := 1) (s := Icc 0 1)).tendsto
    rw [ContinuousWithinAt, show primitive q 1 = 0 by simp [primitive]]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (primitive_bounds hq hz).1
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (primitive_bounds hq hz).2
  have hv := (Real.continuous_rpow_const (by linarith : 0 ≤ 1-q)).sub continuous_id
  apply ContinuousAt.continuousWithinAt
  exact (continuous_const.mul hv).continuousAt.mul
    ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (sub_pos.mpr he).ne'))

theorem tangent_id (_hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1) :
    tangentLoss q x = primitive q x/(1-x) := by
  rw [tangentLoss,factor,weight,Real.rpow_zero,one_mul,primitive,
    Real.rpow_sub hx.1 (1:ℝ) q, Real.rpow_one]
  ring

theorem tangent_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    IntegrableOn (tangentLoss q) (Ioo 0 1) := by
  have h₀ := (weight_integrable hq.2 neg_one_lt_zero).integrable
  refine h₀.mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold tangentLoss factor weight
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have he := primitive_bounds hq (Ioo_subset_Icc_self hz)
  have hz₀ := sub_pos.mpr hz.2
  rw [tangent_id hq hz,Real.norm_of_nonneg (div_nonneg he.1 hz₀.le),div_le_iff₀ hz₀]
  apply he.2.trans_eq
  rw [weight, Real.rpow_zero,one_mul,
    show (1-z)^(1-2*q) = (1-z)^(-2*q)*(1-z) by
      rw [← Real.rpow_add_one hz₀.ne',show -2*q+1 = 1-2*q by ring]]
  ring

theorem primitive_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (primitive q) ((1-q)*weight q (-q) x - weight q 0 x +
      2*q*tangentLoss q x) x := by
  have h := sub_pos.mpr hx.2
  have h₁ := ((((hasDerivAt_id' x).rpow_const (p := 1-q)
    (Or.inl hx.1.ne')).sub (hasDerivAt_id' x)).const_mul (1-2*q))
  have h₂ := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := -2*q) (Or.inl h.ne')
  convert h₁.mul h₂ using 1
  simp only [Pi.sub_apply,tangent_id hq hx,weight,primitive,Real.rpow_zero,one_mul]
  rw [show 1-q-1 = -q by ring,Real.rpow_sub_one h.ne']
  ring

theorem tangent_parts (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    2*q * (∫ z in Ioo (0:ℝ) 1, tangentLoss q z) =
      1 - (1-q)*betaMean q (-q) := by
  have hi := (weight_integrable hq.2 (by linarith [hq.2] : -1 < -q)).integrable.const_mul (1-q)
  have hj := (weight_integrable hq.2 neg_one_lt_zero).integrable
  have hk := (tangent_integrable hq).integrable.const_mul (2*q)
  let g := fun x => (1-q)*weight q (-q) x - weight q 0 x + 2*q*tangentLoss q x
  have hg : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr ((hi.sub' hj).add hk)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    zero_le_one (primitive_cont hq) (fun _ hx => primitive_deriv hq hx) hg
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    integral_add (hi.sub' hj) hk,integral_sub hi hj,integral_const_mul,integral_const_mul,
    show primitive q 0 = 0 by simp [primitive,Real.zero_rpow (by linarith [hq.2] : 1-q ≠ 0)],
    show primitive q 1 = 0 by simp [primitive]] at he
  have hh := beta_mass hq
  unfold betaMean at hh ⊢
  linarith only [he,hh]

theorem loss_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (loss q r) (Ioo 0 1) := by
  have hL := (L_cont hq.1 (by linarith [hq.2])).measurable
  refine ((tangent_integrable hq).integrable.const_mul (1-delta q r)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold loss factor weight truncRatio truncArg
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have hf : 0 < factor q z := div_pos (mul_pos (weight_pos hq.2 _ hz) hz.1)
    (sub_pos.mpr hz.2)
  obtain ⟨h₁,h₂⟩ := trunc_bounds hq hr hz
  rw [loss, Real.norm_of_nonneg (mul_nonneg hf.le (sub_nonneg.mpr h₁)),
    tangentLoss,mul_left_comm (1-delta q r)]
  exact mul_le_mul_of_nonneg_left h₂ hf.le

/-- The remaining differentiations and integral identities. -/
structure AnalyticIdentities (q : ℝ) : Prop where
  regular : ∀ r ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ (U q) r ∧ DifferentiableAt ℝ (V q) r ∧
    DifferentiableAt ℝ (W q) r ∧ DifferentiableAt ℝ (Q q) r
  gain_int : ∀ r ∈ Ioo (0:ℝ) 1, IntegrableOn (gain q r) (Ioo 0 1)
  expansion : ∀ r ∈ Ioo (0:ℝ) 1, ∃ K : ℝ, 0 < K ∧
    W q r = 1 - 2*q*(∫ z in Ioo (0:ℝ) 1, loss q r z) + K ∧
    2*q*(∫ z in Ioo (0:ℝ) 1, gain q r z) + (2/q - w q r)*K ≤ r * deriv (W q) r
  density : slope0 q ≤ 0 → ∀ r ∈ Ioo (0:ℝ) 1,
    r^2*L q r*Q q r = 2*q * ∫ z in Ioo (0:ℝ) 1, qTerm q r z
  log_derivative : 0 < slope0 q → ∀ r ∈ Ioo (0:ℝ) 1,
    T q r = (∫ s in Ioo (0:ℝ) 1, numerator q r s) /
      (∫ s in Ioo (0:ℝ) 1, denominator q r s)
  parts : 0 < slope0 q → ∀ r ∈ Ioo (0:ℝ) 1,
    (∫ s in Ioo (0:ℝ) 1, gapTerm q r s) = ∫ s in Ioo (0:ℝ) 1, edgeTerm q r s

theorem AnalyticIdentities.criticalInputs (h : AnalyticIdentities q)
    (hq : q ∈ Ioo (0:ℝ) (1/2)) : CriticalInputs q where
  regular := h.regular
  truncated r hr := ⟨phi_sub_anti hq,loss_integrable hq hr,h.gain_int r hr,
    tangent_integrable hq,tangent_parts hq,h.expansion r hr⟩
  lower_branch hs r hr := ⟨phi_tangent hq,star_mono hq,h.density hs r hr⟩
  upper_branch hs r hr := ⟨phi_mono hq hs,star_diff hq,fun _ hv => (wStar_pos hq hv).le,
    fun _ hv => wStar_sharp hq hs hv,h.log_derivative hs r hr,h.parts hs r hr⟩

theorem AnalyticIdentities.overlapData (h : AnalyticIdentities q)
    (hq : q ∈ Ioo (0:ℝ) (1/2)) : Arc.OverlapData (U q) (V q) (b q) :=
  overlap_data hq (h.criticalInputs hq)

end Lp.Overlap
end

#print axioms Lp.Overlap.AnalyticIdentities.overlapData

