import CriticalBase

/-!
# A finite Beta recurrence in place of the two-crossings comparison

For the second coefficient of Step 2, three applications of the Beta
recurrence and the tangent bound for x^(13/17) suffice. All inequalities
below use rational constants.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap
variable {q a : ℝ}

theorem beta_rec (hq : q ∈ Ioo (0:ℝ) (1/2)) (ha : -1 < a) :
    betaMean q (a+1) = (a+1)/(a+1+(1-2*q)) * betaMean q a := by
  let f := fun x : ℝ => (1-2*q)*x^(a+1)*(1-x)^(1-2*q)
  let g := fun x : ℝ => (a+1)*weight q a x - (a+1+(1-2*q))*weight q (a+1) x
  have he : 0 < 1-2*q := by linarith [hq.2]
  have ha' : 0 < a+1 := by linarith
  have hc : Continuous f :=
    (continuous_const.mul (Real.continuous_rpow_const ha'.le)).mul
      ((Real.continuous_rpow_const he.le).comp (continuous_const.sub continuous_id))
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g x) x := by
    have hy := sub_pos.mpr hx.2
    have h₁ := ((hasDerivAt_id' x).rpow_const (p := a+1) (Or.inl hx.1.ne')).const_mul (1-2*q)
    have h₂ := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := 1-2*q) (Or.inl hy.ne')
    convert h₁.mul h₂ using 1
    dsimp only [g,weight]
    rw [add_sub_cancel_right,show 1-2*q-1 = -2*q by ring,Real.rpow_add_one hx.1.ne',
      show (1-x)^(1-2*q) = (1-x)^(-2*q)*(1-x) by
        rw [← Real.rpow_add_one hy.ne',show -2*q+1 = 1-2*q by ring]]
    ring
  have hi := (weight_integrable hq.2 ha).integrable.const_mul (a+1)
  have hj := (weight_integrable hq.2 (by linarith : -1 < a+1)).integrable.const_mul (a+1+(1-2*q))
  have hint : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hi.sub hj)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    zero_le_one hc.continuousOn hd hint
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at hh
  unfold g at hh
  rw [integral_sub hi hj,integral_const_mul,integral_const_mul,
    show f 0 = 0 by simp [f,Real.zero_rpow ha'.ne'],
    show f 1 = 0 by simp [f,Real.zero_rpow he.ne']] at hh
  rw [betaMean,betaMean,div_mul_eq_mul_div,eq_div_iff (add_pos ha' he).ne']
  linarith only [hh]

def momentR (q a : ℝ) := betaMean q (a+13/17)/betaMean q a

theorem moment_rec (hq : q ∈ Ioo (0:ℝ) (1/2)) (ha : -1 < a) :
    momentR q a = (1-(1-2*q)*(13/17/((a+1+13/17)*(a+1+(1-2*q)))))*momentR q (a+1) := by
  have he : 0 < 1-2*q := by linarith [hq.2]
  have hx : 0 < a+1 := by linarith
  have hz := betaMean_pos hq ha
  unfold momentR
  rw [show a+1+13/17 = a+13/17+1 by ring, beta_rec hq (by linarith : -1 < a+13/17),
    beta_rec hq ha]
  rw [show a+13/17+1 = a+1+13/17 by ring]
  have halg (x t d y z : ℝ) (hx : 0 < x) (ht : 0 < t) (hd : 0 < d) (hz : 0 < z) :
      y/z = (1-t*(d/((x+d)*(x+t)))) * ((x+d)/(x+d+t)*y / (x/(x+t)*z)) := by
    field_simp
    ring
  exact halg _ _ _ _ _ hx he (by norm_num) hz

theorem moment_init (hq : q ∈ Ioo (0:ℝ) (1/2)) (ha : -1 < a) :
    momentR q a ≤ 1-(1-2*q)*(13/17/(a+1+(1-2*q))) := by
  have h₁ := (weight_integrable hq.2 ha).integrable
  have h₂ := (weight_integrable hq.2 (by linarith : -1 < a+1)).integrable
  have he : betaMean q (a+13/17) ≤
      betaMean q a - (13/17)*(betaMean q a - betaMean q (a+1)) := by
    unfold betaMean
    rw [← integral_sub h₁ h₂, ← integral_const_mul, ← integral_sub h₁ ((h₁.sub' h₂).const_mul _)]
    apply integral_mono_ae (weight_integrable hq.2 (by linarith : -1 < a+13/17)).integrable
      (h₁.sub ((h₁.sub' h₂).const_mul _))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := mul_le_mul_of_nonneg_left (power_drop hx.1.le
      (by norm_num : (0:ℝ) ≤ 13/17) (by norm_num)) (weight_pos hq.2 a hx).le
    simp only [Pi.sub_apply,weight,Real.rpow_add hx.1,Real.rpow_one] at h ⊢
    linarith only [h]
  rw [beta_rec hq ha] at he
  have hp : 0 < a+1+(1-2*q) := by linarith [hq.2]
  apply (div_le_iff₀ (betaMean_pos hq ha)).mpr
  exact he.trans_eq (by field_simp; ring)


theorem moment_step (hq : q ∈ Ioo (0:ℝ) (1/2)) (hq' : 5/17 < q) {n A B : ℝ}
    (hn : -1 < n-q) (ha : 0 ≤ A)
    (hb : B ≤ A + (13/17/((n+12/17+13/17)*(n+12/17+7/17)))*(1-7/17*A))
    (hi : momentR q (n+1-q) ≤ 1-(1-2*q)*A) :
    momentR q (n-q) ≤ 1-(1-2*q)*B := by
  let d := 13/17/((n+12/17+13/17)*(n+12/17+7/17))
  have h₁ : 0 < 1-2*q := by linarith [hq.2]
  have h₂ : 0 < n+12/17 := by linarith
  have hd : 0 ≤ d := by unfold d; positivity
  have hl : d ≤ 13/17/((n-q+1+13/17)*(n-q+1+(1-2*q))) := by
    have hn' : 0 < n-q+1 := by linarith
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hp : 0 < momentR q (n-q+1) :=
    div_pos (betaMean_pos hq (by linarith)) (betaMean_pos hq (by linarith))
  have ht : 0 ≤ 1-(1-2*q)*(13/17/((n-q+1+13/17)*(n-q+1+(1-2*q)))) := by
    apply le_of_mul_le_mul_right _ hp
    rw [zero_mul,← moment_rec hq hn]
    exact (div_pos (betaMean_pos hq (by linarith)) (betaMean_pos hq hn)).le
  have he := sub_le_sub_left (mul_le_mul_of_nonneg_left hl h₁.le) 1
  rw [show n+1-q = n-q+1 by ring] at hi
  rw [moment_rec hq hn]
  apply le_trans (mul_le_mul he hi hp.le (ht.trans he))
  have hk : 1-2*q ≤ 7/17 := by linarith
  have hg := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk ha) hd
  change B ≤ A + d*(1-7/17*A) at hb
  have hgoal : B ≤ A+d*(1-(1-2*q)*A) := by linarith only [hb,hg]
  linarith only [mul_le_mul_of_nonneg_left hgoal h₁.le]

theorem moment_third (hq : q ∈ Ioo (0:ℝ) (1/2)) (hq' : 5/17 < q) :
    momentR q (-q) ≤ 1-(1-2*q)*(17/22) := by
  have h₁ : 0 < 1-2*q := by linarith [hq.2]
  have hi : momentR q (3-q) ≤ 1-(1-2*q)*(13/70) := by
    apply (moment_init hq (by linarith : -1 < 3-q)).trans
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ h₁.le
    rw [le_div_iff₀ (by linarith : 0 < 3-q+1+(1-2*q))]
    linarith
  have h₂ : momentR q (2-q) ≤ 1-(1-2*q)*(2509/10000) := by
    apply moment_step hq hq' (A := 13/70) (by linarith) (by norm_num) (by norm_num)
    norm_num
    exact hi
  have h₃ : momentR q (1-q) ≤ 1-(1-2*q)*(3819/10000) := by
    apply moment_step hq hq' (A := 2509/10000) (by linarith) (by norm_num)
      (by norm_num)
    norm_num
    exact h₂
  have h₄ := moment_step hq hq' (n := 0) (A := 3819/10000) (B := 17/22)
    (by linarith) (by norm_num) (by norm_num)
  simpa only [zero_add,zero_sub] using h₄ (by simpa only [zero_add] using h₃)

theorem second_moment_direct (hq : q ∈ Ioo (0:ℝ) (1/2)) (hq' : 5/17 < q) :
    betaMean q (5*q-1) < (1-(1-2*q)/(1+q)) * betaMean q (-q) := by
  have h₁ : 0 < 1-2*q := by linarith [hq.2]
  have hp : -1 < -q := by linarith
  have hle : betaMean q (5*q-1) ≤ betaMean q (-q+13/17) := by
    apply integral_mono_ae (weight_integrable hq.2 (by linarith : -1 < 5*q-1)).integrable
      (weight_integrable hq.2 (by linarith : -1 < -q+13/17)).integrable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2.le (by linarith))
      (Real.rpow_nonneg (sub_nonneg.mpr hz.2.le) _)) h₁.le
  apply hle.trans_lt
  apply (div_lt_iff₀ (betaMean_pos hq hp)).mp
  apply (moment_third hq hq').trans_lt
  apply sub_lt_sub_left
  rw [show (1-2*q)/(1+q) = (1-2*q)*(1/(1+q)) by ring]
  apply mul_lt_mul_of_pos_left _ h₁
  rw [div_lt_iff₀ (by linarith : 0 < 1+q)]
  linarith


end Lp.Overlap
end

