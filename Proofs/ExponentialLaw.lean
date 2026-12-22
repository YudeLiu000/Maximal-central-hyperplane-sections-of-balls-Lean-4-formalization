import HazardConvex

/-! # Exponential comparison on the unit interval

A normalized exponential density with initial value below X has the
required upper-tail bound for c = log X + 4 (X-1) / 5. -/
noncomputable section
open MeasureTheory Set Filter Real Topology

namespace Lp.Arc.Fourier
variable {x X c s : ℝ}

def delta (X : ℝ) := 4/5 * (X-1)
def decay (X : ℝ) := log X + delta X
def height (c : ℝ) := c / (1 - exp (-c))
def expo (c x : ℝ) := (exp (-(c*x)) - exp (-c)) / (1 - exp (-c))

theorem decay_pos (h : 1 < X) : 0 < decay X :=
  add_pos (Real.log_pos h) (by unfold delta; linarith)

theorem exp_gap (h : 0 < c) : 0 < 1 - exp (-c) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))

theorem height_pos (h : 0 < c) : 0 < height c := div_pos h (exp_gap h)

private theorem delta_diff (x : ℝ) : HasDerivAt delta (4/5) x := by
  convert (((hasDerivAt_id' x).sub_const 1).const_mul (4/5)) using 1
  norm_num


private theorem exp_aux (hx : 1 < x) :
    exp (delta x) * (5 / x - 1) < 4 := by
  let f := fun x : ℝ => exp (delta x) * (5/x-1)
  have hd (t : ℝ) (ht : 1 ≤ t) : HasDerivAt f
      (-exp (delta t) * (2*t-5)^2 / (5*t^2)) t := by
    have ht₀ : 0 < t := by linarith
    convert (delta_diff t).exp.mul ((((hasDerivAt_const t (5:ℝ)).div (hasDerivAt_id' t) ht₀.ne')).sub_const 1)
      using 1
    simp only [Pi.div_apply]
    field_simp
    ring
  have hm : AntitoneOn f (Ici 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (f' := fun t => -exp (delta t) * (2*t-5)^2 / (5*t^2))
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t _
    dsimp only
    rw [neg_mul, neg_div]
    exact neg_nonpos.mpr (by positivity)

  have hs : StrictAntiOn f (Icc 1 2) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t ht.1.le).deriv,neg_mul,neg_div]
    have ht₀ : 0 < t := by linarith [ht.1]
    have ht₁ : 2*t-5 ≠ 0 := by linarith [ht.2]
    exact neg_neg_of_pos (by positivity)
  have ht : 1 < min x 2 := lt_min hx (by norm_num)
  have hh := (hm (show min x 2 ∈ Ici (1:ℝ) from ht.le) hx.le (min_le_left _ _)).trans_lt
    (hs ⟨le_rfl,by norm_num⟩ ⟨ht.le,min_le_right _ _⟩ ht)
  rw [show f 1 = 4 by norm_num [f,delta]] at hh
  exact hh


private theorem decay_gap (hx : 1 < x) : decay x < x - exp (-delta x) := by
  let f := fun x : ℝ => x - log x - delta x - exp (-delta x)
  have hd (t : ℝ) (ht : 1 ≤ t) :
      HasDerivAt f (1 - 1/t - 4/5 + 4/5 * exp (-delta t)) t := by
    have ht₀ : 0 < t := by linarith
    convert (((hasDerivAt_id' t).sub (Real.hasDerivAt_log ht₀.ne')).sub
      (delta_diff t)).sub (delta_diff t).neg.exp using 1
    simp only [Pi.neg_apply]
    ring

  have hm : StrictMonoOn f (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hd t (le_of_lt ht)).deriv]
    have hb := exp_aux (show 1 < t from ht)
    have hv := mul_lt_mul_of_pos_left hb (Real.exp_pos (-delta t))
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hv
    rw [show 5/t = 5 * (1/t) by ring] at hv
    linarith only [hv]

  have h := hm left_mem_Ici (mem_Ici.mpr hx.le) hx
  rw [show f 1 = 0 by simp [f,delta]] at h
  unfold f at h
  unfold decay
  linarith

theorem height_bound (hx : 1 < X) : height (decay X) < X := by
  have hx₀ := zero_lt_one.trans hx
  apply (div_lt_iff₀ (exp_gap (decay_pos hx))).mpr
  apply (decay_gap hx).trans_eq
  rw [mul_sub, mul_one, decay, neg_add, Real.exp_add, Real.exp_neg (log X),
    Real.exp_log hx₀, ← mul_assoc, mul_inv_cancel₀ hx₀.ne', one_mul]


theorem expo_zero (hc : 0 < c) : expo c 0 = 1 := by
  simp [expo, (exp_gap hc).ne']

theorem expo_one (c : ℝ) : expo c 1 = 0 := by simp [expo]

theorem expo_cont (c : ℝ) : Continuous (expo c) := by unfold expo; fun_prop

def ell (c t : ℝ) := height c * exp (-(c*t))

theorem expo_deriv (c x : ℝ) : HasDerivAt (expo c) (-ell c x) x := by
  unfold expo ell height
  convert (((((hasDerivAt_id' x).const_mul c).neg.exp).sub_const
    (exp (-c))).div_const (1-exp (-c))) using 1
  simp only [Pi.neg_apply]
  ring


private theorem ell_affine (c s : ℝ) :
    (1-s) * (∫ t in (0:ℝ)..1, ell c (s+(1-s)*t)) = expo c s := by
  have hd (t : ℝ) (_ : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => -expo c (s+(1-s)*t)) ((1-s)*ell c (s+(1-s)*t)) t := by
    convert ((expo_deriv c (s+(1-s)*t)).comp t
      (((hasDerivAt_id' t).const_mul (1-s)).const_add s)).neg using 1
    ring
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by unfold ell; fun_prop) _ _)]
  simp [expo_one]



theorem expo_holder (hc : 0 < c) (hs : s ∈ Ioo (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, ell c (s+(1-s)*t)) ≤ ell c 1 ^ s := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let f := fun t : ℝ => exp ((log (height c) - c*t)*(1-s))
  have hr := height_pos hc
  have hs' := sub_pos.mpr hs.2
  have hp : Real.HolderConjugate (1-s)⁻¹ s⁻¹ :=
    Real.HolderConjugate.inv_inv hs' hs.1 (by ring)
  have hfi : MemLp f (ENNReal.ofReal (1-s)⁻¹) μ := by
    refine MemLp.of_bound (show Continuous f by unfold f;fun_prop).aestronglyMeasurable
      (exp (log (height c)*(1-s))) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg hc.le ht.1.le)) hs'.le)
  have hgi : MemLp (fun _ : ℝ => (1:ℝ)) (ENNReal.ofReal s⁻¹) μ := memLp_const _
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (Eventually.of_forall fun x => (exp_pos _).le)
    (Eventually.of_forall fun _ => zero_le_one) hfi hgi
  have h₁ := ell_affine c 0
  simp only [sub_zero,one_mul,zero_add,expo_zero hc,intervalIntegral.integral_of_le zero_le_one] at h₁
  have hF (t : ℝ) : (f t)^((1-s)⁻¹) = ell c t := by
    rw [show f t = exp ((log (height c) - c*t)*(1-s)) from rfl,
      ← Real.exp_mul,mul_inv_cancel_right₀ hs'.ne',sub_eq_add_neg,Real.exp_add,Real.exp_log hr]
    rfl
  have hu : (∫ t, f t ∂μ) ≤ 1 := by
    unfold f at hF
    simp only [mul_one,hF,Real.one_rpow] at hh
    unfold μ at hh ⊢
    rw [h₁] at hh
    simpa [Real.volume_real_Ioc] using hh
  have ht : 0 < ell c 1 := mul_pos hr (exp_pos _)
  have he (t : ℝ) : ell c (s+(1-s)*t) = ell c 1 ^ s * f t := by
    have hlog : log (ell c 1) = log (height c) - c := by
      rw [ell,log_mul hr.ne' (exp_pos _).ne',mul_one,log_exp,sub_eq_add_neg]
    rw [Real.rpow_def_of_pos ht,hlog]
    unfold f ell
    rw [← Real.exp_add,← Real.exp_log hr,← Real.exp_add,Real.log_exp]
    ring_nf
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp_rw [he]
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (Real.rpow_nonneg ht.le _) hu

theorem ell_last_strict (hx : 1 < X) :
    ell (decay X) 1 < exp (-delta X) := by
  have hx' := zero_lt_one.trans hx
  rw [ell,mul_one]
  refine (mul_lt_mul_of_pos_right (height_bound hx) (exp_pos _)).trans_eq ?_
  rw [decay,neg_add,exp_add,exp_neg (log X),exp_log hx',← mul_assoc,mul_inv_cancel₀ hx'.ne',one_mul]

theorem expo_bound (hx : 1 < X) (hs : s ∈ Ioo (0:ℝ) 1) :
    expo (decay X) s ≤ (1-s) * exp (-s*delta X) := by
  rw [← ell_affine]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs.2.le)
  refine (expo_holder (decay_pos hx) hs).trans ?_
  have hp : 0 < ell (decay X) 1 := mul_pos (height_pos (decay_pos hx)) (exp_pos _)
  refine (Real.rpow_le_rpow hp.le (ell_last_strict hx).le hs.1.le).trans_eq ?_
  rw [← Real.exp_mul]
  ring_nf
end Lp.Arc.Fourier
end

