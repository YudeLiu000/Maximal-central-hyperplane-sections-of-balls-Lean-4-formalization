import CriticalBeta

/-! # The negative initial slope case in the comparison of Q and W

The moment comparison uses the finite Beta recurrence from CriticalBeta.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap
variable {q r : ℝ}

def correction (q : ℝ) := 1 - (1-2*q)/(1+q)

theorem slope_nonpos (hq : q ∈ Ioo (0:ℝ) (1/2)) (h : slope0 q ≤ 0) :
    5/12 < j q ∧ 5/17 < q := by
  obtain ⟨hj,_,he⟩ := j_facts hq
  have ha := (div_le_iff₀ (by positivity : 0 < 5*(2+j q))).mp h
  have hb : (5:ℝ)/12 < j q := by
    by_contra! hle
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) hj.le]
  exact ⟨hb,by nlinarith [mul_lt_mul_of_pos_right hb (by linarith [hq.2] : 0 < 1-q)]⟩

theorem slope_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (h : 0 < slope0 q) :
    j q < 3/7 ∧ q < 3/10 := by
  obtain ⟨hj,_,he⟩ := j_facts hq
  have ha := (div_pos_iff_of_pos_right (by positivity : 0 < 5*(2+j q))).mp h
  have hb : j q < 3/7 := by
    by_contra! hle
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) hj.le]
  exact ⟨hb,by nlinarith [mul_lt_mul_of_pos_right hb (by linarith [hq.2] : 0 < 1-q)]⟩

theorem correction_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) : 0 < correction q := by
  have h := hq.1
  exact sub_pos.mpr ((div_lt_one (by positivity : 0 < 1+q)).mpr (by linarith))

theorem slope_identity (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    q+(1-q)*slope0 q = (1-2*q)*((7-3*q)/(5*(2-q))) := by
  have h₀ : 0 < 1-q := by linarith [hq.2]
  have h₁ : 0 < 2-q := by linarith [hq.2]
  have hq₀ := hq.1
  unfold slope0 j
  field_simp
  ring

/-- The endpoint comparison on line 1457 persists throughout the interval. -/
theorem moment_endpoint :
    1/(1+5/17:ℝ) < (7-3*(5/17))/(5*(2-5/17)) + (4*(5/17)-1)/2 := by
  norm_num

theorem moment_trend :
    StrictMonoOn (fun x : ℝ => (7-3*x)/(5*(2-x)) + (4*x-1)/2 - 1/(1+x))
      (Ico (5/17:ℝ) (1/2)) := by
  intro a ha b hb hab
  have h₁ : (7-3*a)/(5*(2-a)) < (7-3*b)/(5*(2-b)) := by
    rw [div_lt_div_iff₀ (by linarith [ha.2]) (by linarith [hb.2])]
    linarith
  have h₂ := one_div_lt_one_div_of_lt (by linarith [ha.1] : 0 < 1+a) (by linarith : 1+a < 1+b)
  dsimp only
  linarith
theorem first_moment_coeff (hq : q ∈ Ioo (0:ℝ) (1/2)) (h : slope0 q ≤ 0) :
    (1-q)*(1-slope0 q)*betaMean q (4*q-1) < correction q := by
  have h₀ := (slope_nonpos hq h).2
  have h₁ : 0 < 1-2*q := by linarith [hq.2]
  have h₂ : 0 < 1-q := by linarith
  have h₃ : 0 < 2-2*q := by linarith
  have hh := beta_drop_bound hq (by linarith : 0 ≤ 4*q-1) (by linarith)
  have hc : 1/(1+q) < (7-3*q)/(5*(2-q)) + (4*q-1)/2 := by
    have hstep := moment_trend (left_mem_Ico.mpr (by norm_num)) ⟨h₀.le,hq.2⟩ h₀
    exact sub_pos.mp ((sub_pos.mpr moment_endpoint).trans hstep)
  have he : (1-q)*((4*q-1)*((1-2*q)/(2-2*q))) = (1-2*q)*((4*q-1)/2) := by
    field_simp
  have hd : (1-q)*((4*q-1)*((1-2*q)/(2-2*q))) ≤
      (1-q)*(1-slope0 q)*((4*q-1)*((1-2*q)/(2-2*q))) := by
    have h₄ : 0 < 4*q-1 := by linarith
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h₂.le (by linarith)) (by positivity)
  have h₅ : 0 < 1-slope0 q := by linarith
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh (mul_pos h₂ h₅).le)
  unfold correction
  rw [show (1-2*q)/(1+q) = (1-2*q)*(1/(1+q)) by ring]
  linarith only [he,hd,slope_identity hq,mul_lt_mul_of_pos_left hc h₁]


/-- A logarithmic chord yields the coefficient in the Q estimate. -/
theorem chord_pow {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    (3+a)/(3-a) ≤ (2:ℝ)^a := by
  let f := fun x : ℝ => Real.log (3+x) - Real.log (3-x)
  have hc : ContinuousOn f (Icc 0 1) := by
    apply ContinuousOn.sub
    · exact (continuous_const.add continuous_id).continuousOn.log
        (fun x hx => by dsimp; linarith [hx.1])
    exact (continuous_const.sub continuous_id).continuousOn.log
      (fun x hx => by dsimp; linarith [hx.2])
  have hd (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : deriv f u = 6/(9-u^2) := by
    have h₁ : 0 < 3+u := by linarith [hu.1]
    have h₂ : 0 < 3-u := by linarith [hu.2]
    have h₃ : 0 < 9-u^2 := by nlinarith [hu.1,hu.2]
    have h := (((hasDerivAt_id' u).const_add 3).log h₁.ne').sub
      (((hasDerivAt_id' u).const_sub 3).log h₂.ne')
    exact h.deriv.trans (by field_simp; ring)
  have hm : StrictMonoOn (deriv f) (interior (Icc (0:ℝ) 1)) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [hd x hx,hd y hy]
    exact div_lt_div_of_pos_left (by norm_num) (by nlinarith [hy.1,hy.2])
      (by nlinarith [hx.1])
  have hconv := hm.strictConvexOn_of_deriv (convex_Icc _ _) hc
  have he := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_ne_one (sub_pos.mpr ha.2) ha.1 (by ring)
  have hlog : f 1 = Real.log 2 := by
    unfold f
    rw [← Real.log_div (by norm_num : (3:ℝ)+1 ≠ 0) (by norm_num : (3:ℝ)-1 ≠ 0)]
    norm_num
  simp only [smul_eq_mul, mul_zero, mul_one,zero_add,hlog, show f 0 = 0 by simp [f]] at he
  have h₁ : 0 < 3+a := by linarith [ha.1]
  have h₂ : 0 < 3-a := by linarith [ha.2]
  rw [← Real.log_le_log_iff (div_pos h₁ h₂) (by positivity),
    Real.log_div h₁.ne' h₂.ne',Real.log_rpow (by norm_num : (0:ℝ) < 2)]
  exact he.le

theorem phi0_lower (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    correction q ≤ (1-q)*(phi0 q/(2*q)) := by
  have hq₀ := hq.1
  have h₀ : 0 < 1-q := by linarith [hq.2]
  have h₁ : 0 < 2-q := by linarith [hq.2]
  have ha : 1-2*q ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hq.2],by linarith⟩
  have hb : (b q)^2 = 2*((2:ℝ)^(1-2*q)) := by
    rw [b, sq, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      show 1-q+(1-q) = 1+(1-2*q) by ring, Real.rpow_add (by norm_num : (0:ℝ) < 2),
      Real.rpow_one]
  have hg := chord_pow ha
  rw [show 3+(1-2*q) = 2*(2-q) by ring,show 3-(1-2*q) = 2*(1+q) by ring] at hg
  calc
    _ = (3*q/(2-q)) * (2*(2-q)/(2*(1+q))) := by
      unfold correction
      field_simp
      ring
    _ ≤ (3*q/(2-q)) * (2:ℝ)^(1-2*q) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by
      unfold phi0
      rw [hb]
      have h₂ : 0 < 1/q-1 := sub_pos.mpr ((one_lt_div hq₀).mpr (by linarith))
      have h₃ : 0 < 2/q-1 := sub_pos.mpr ((one_lt_div hq₀).mpr (by linarith))
      field_simp

theorem Q_lt_W (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : slope0 q ≤ 0)
    (hu : delta q r + (1-q)*(1-delta q r)*betaMean q (-q) < W q r)
    (hv : phi0 q/(2*q) * Q q r ≤
      (1-slope0 q)*delta q r*betaMean q (4*q-1)+(1-delta q r)*betaMean q (5*q-1)) :
    Q q r < W q r := by
  have hd := delta_range hq hr
  have hw := sub_pos.mpr hd.2
  have h₀ : 0 < 1-q := by linarith [hq.2]
  have hpos : 0 < W q r :=
    (add_pos hd.1 (mul_pos (mul_pos h₀ hw)
      (betaMean_pos hq (by linarith : -1 < -q)))).trans hu
  rcases le_or_gt (Q q r) 0 with ha|ha
  · exact ha.trans_lt hpos
  have hb := correction_pos hq
  have hβ : betaMean q (5*q-1) < correction q * betaMean q (-q) :=
    second_moment_direct hq (slope_nonpos hq hs).2
  apply lt_of_mul_lt_mul_left _ hb.le
  linarith only [mul_le_mul_of_nonneg_right (phi0_lower hq) ha.le,
    mul_le_mul_of_nonneg_left hv h₀.le,
    mul_lt_mul_of_pos_right (first_moment_coeff hq hs) hd.1,
    mul_lt_mul_of_pos_right hβ (mul_pos h₀ hw),
    mul_lt_mul_of_pos_left hu hb]


end Lp.Overlap
end

