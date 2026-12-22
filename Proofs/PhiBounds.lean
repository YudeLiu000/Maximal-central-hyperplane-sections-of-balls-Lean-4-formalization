import PhiRefined
import CriticalOverlap

/-! # The estimates of Lemma 5.4 on the interior -/
noncomputable section
open Real Set Filter Topology
namespace Lp.Overlap
variable {q r t : ℝ}

theorem w_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) : 0 < w q r :=
  div_pos (mul_pos hr.1 (inverse_slope hq hr).2.1) (L_pos_unit hq hr)

theorem wStar_lower (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    3*w q r ≤ wStar q r := by
  have hd := (delta_range hq hr).1
  have hw := w_pos hq hr
  have hb := betaCoef_pos hq
  have h := X_lower hq (L_inside hq hr)
  rw [stretch_transform hq hr] at h
  apply le_of_mul_le_mul_left _ hd
  rw [wStar_formula hq hr]
  calc
    _ = 3*(w q r)^2*(delta q r/w q r) := by field_simp
    _ ≤ 3*(w q r)^2*Xcoord q (L q r) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      have hx : 0 < Xcoord q (L q r) := (div_pos hd hw).trans_le h
      apply mul_le_mul_of_nonneg_right _ hx.le
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
        (le_add_of_nonneg_right (mul_pos hb hd).le)) (sq_nonneg _)

theorem wStar_upper (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    (1+2*slope0 q)*delta q r ≤ 3-wStar q r := by
  have hd := (delta_range hq hr).1
  have hw := w_pos hq hr
  have hb := betaCoef_pos hq
  have hc := (coef_range hq).2.2.1
  have hu := X_upper hq (L_inside hq hr)
  rw [stretch_transform hq hr] at hu
  have h₁ := mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 3*(1+betaCoef q*delta q r)*(w q r)^2)
  rw [← wStar_formula hq hr, mul_assoc _ ((w q r)^2),
    show (w q r)^2 * (delta q r/w q r+cCoef q*(delta q r/w q r)^2) =
      w q r * delta q r + cCoef q*(delta q r)^2 by field_simp] at h₁
  rw [slope0_id hq]
  rw [show w q r = 1-delta q r by rw [delta,sub_sub_cancel]] at h₁
  apply le_of_mul_le_mul_left _ hd
  linarith only [h₁,mul_nonneg (mul_pos hb (sub_pos.mpr hc)).le
    (pow_pos hd 3).le]

theorem wStar_sharp (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : 0 < slope0 q) (hr : r ∈ Ioo (0:ℝ) 1) :
    c q * delta q r + j q*(delta q r)^2 ≤ 3-wStar q r := by
  have hd := (delta_range hq hr).1
  have hw := w_pos hq hr
  have hb := betaCoef_pos hq
  have h₀ : 0 < 1+betaCoef q*delta q r := by positivity
  have hu := X_sharp hq hs (L_inside hq hr)
  have he : divisor (betaCoef q) (stretch q (L q r)) = 1+betaCoef q*delta q r := by
    rw [divisor,stretch_transform hq hr,
      show 1+delta q r/w q r = 1/w q r by field_simp; unfold delta;ring]
    field_simp
  rw [model,he,stretch_transform hq hr] at hu
  have h₁ := mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 3*(1+betaCoef q*delta q r)*(w q r)^2)
  rw [← wStar_formula hq hr, mul_assoc _ ((w q r)^2),
    show (w q r)^2 * (delta q r/w q r+cCoef q/(1+betaCoef q*delta q r)*(delta q r/w q r)^2) =
      w q r * delta q r + cCoef q/(1+betaCoef q*delta q r)*(delta q r)^2 by field_simp,
    show 3*(1+betaCoef q*delta q r)*(w q r*delta q r+cCoef q/(1+betaCoef q*delta q r)*(delta q r)^2) =
      3*((1+betaCoef q*delta q r)*w q r*delta q r+cCoef q*(delta q r)^2) by field_simp,
    show w q r = 1-delta q r by rw [delta,sub_sub_cancel]] at h₁
  have hj := (j_facts hq).1
  have h₂ : j q < 3*betaCoef q := by
    have hq₀ := hq.1
    have ha : 0 < 1-q := by linarith [hq.2]
    have ha' : 0 < 2-q := by linarith [hq.2]
    unfold j betaCoef
    field_simp
    linarith [hq.2]
  have h₃ : c q < 1+2*slope0 q := by
    have hh := (slope_pos hq hs).1
    unfold c slope0
    field_simp
    nlinarith [mul_pos hj (sub_pos.mpr hh)]
  rw [slope0_id hq] at h₃
  apply le_of_mul_le_mul_left _ hd
  linarith only [h₁,mul_lt_mul_of_pos_right h₃ (sq_pos_of_pos hd),
    mul_lt_mul_of_pos_right h₂ (pow_pos hd 3)]


def shifted (q t r : ℝ) := r^2/delta q r - t*r^2

theorem shifted_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    HasDerivAt (shifted q t)
      (r/delta q r * (3-wStar q r-(1+2*t)*delta q r)) r := by
  have hd := (delta_range hq hr).1
  have hr₀ := hr.1
  have h := (hasDerivAt_id' r).fun_pow 2
  convert (h.fun_div (delta_deriv hq hr) hd.ne').sub (h.const_mul t) using 1
  rw [show w q r = 1-delta q r by rw [delta,sub_sub_cancel]]
  norm_num
  field_simp
  ring

theorem shifted_lower (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    MonotoneOn (shifted q (slope0 q)) (Ioo 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun _ hr => (shifted_deriv hq hr _).continuousAt.continuousWithinAt)
    (fun _ hr => (shifted_deriv hq (interior_subset hr) _).differentiableAt.differentiableWithinAt)
  intro x hx
  have h := interior_subset hx
  rw [(shifted_deriv hq h _).deriv]
  exact mul_nonneg (div_pos h.1 (delta_range hq h).1).le (sub_nonneg.mpr (wStar_upper hq h))

theorem shifted_upper (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    AntitoneOn (shifted q 1) (Ioo 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    (fun _ hr => (shifted_deriv hq hr _).continuousAt.continuousWithinAt)
    (fun _ hr => (shifted_deriv hq (interior_subset hr) _).differentiableAt.differentiableWithinAt)
  intro x hx
  have h := interior_subset hx
  rw [(shifted_deriv hq h _).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (div_pos h.1 (delta_range hq h).1).le
    (by unfold delta; linarith [wStar_lower hq h])

theorem sqrt_inside (hr : r ∈ Ioo (0:ℝ) 1) : √r ∈ Ioo (0:ℝ) 1 :=
  ⟨sqrt_pos.mpr hr.1,by simpa using sqrt_lt_sqrt hr.1.le hr.2⟩

theorem phi_shift (q t : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    Phi q r - t*r = shifted q t (√r) := by
  rw [Phi,if_neg hr.1.ne',shifted,Real.sq_sqrt hr.1.le]

theorem phi_sub_anti (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    AntitoneOn (fun x => Phi q x - x) (Ioo 0 1) := by
  intro a ha b hb hab
  simpa only [← phi_shift q 1 hb, ← phi_shift q 1 ha, one_mul] using
    shifted_upper hq (sqrt_inside ha) (sqrt_inside hb) (Real.sqrt_le_sqrt hab)

theorem phi_shift_mono (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    MonotoneOn (fun x => Phi q x - slope0 q*x) (Ioo 0 1) := by
  intro a ha b hb hab
  simpa only [← phi_shift q (slope0 q) ha, ← phi_shift q (slope0 q) hb] using
    shifted_lower hq (sqrt_inside ha) (sqrt_inside hb) (Real.sqrt_le_sqrt hab)

theorem phi_mono (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : 0 < slope0 q) :
    MonotoneOn (Phi q) (Ioo 0 1) := by
  intro a ha b hb hab
  have hh : Phi q a - slope0 q*a ≤ Phi q b - slope0 q*b :=
    phi_shift_mono hq ha hb hab
  linarith only [hh,mul_le_mul_of_nonneg_left hab hs.le]

/-- The leading secant at z=0 and the lower polynomial barrier suffice
for the tangent inequality. No analytic continuation of Phi is needed. -/
theorem phi0_id (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    phi0 q = (Dminus q 0)^2/Acoef q := by
  have hq₀ := hq.1
  have h₁ : 0 < 1-q := by linarith [hq.2]
  have h₂ : 0 < 2-q := by linarith [hq.2]
  have h₃ : 0 < 1/q-1 := sub_pos.mpr ((one_lt_div hq₀).mpr (by linarith))
  have h₄ : 0 < 2/q-1 := sub_pos.mpr ((one_lt_div hq₀).mpr (by linarith))
  rw [phi0,Acoef,← plus_zero,Dminus,plus]
  simp only [add_zero,sub_zero,Real.one_rpow]
  field_simp

theorem phi_lower (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    phi0 q * (1 - (L q r)^2) ≤ r^2/delta q r := by
  have hz := L_inside hq hr
  have hx := (minus_convex hq).lt_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
    (Ioo_subset_Icc_self hz) hz.1 (Dminus_deriv q ⟨neg_one_lt_zero,zero_lt_one⟩)
  rw [slope_def_field, minus_zero,(lower hq.1 (Ioo_subset_Icc_self hr)).2.1, sub_zero,
    sub_zero,lt_div_iff₀ hz.1] at hx
  have h₁ := X_lower hq hz
  rw [stretch_transform hq hr] at h₁
  have hd := (delta_range hq hr).1
  have hw := w_pos hq hr
  have he : delta q r ≤ Xcoord q (L q r) :=
    (le_div_self hd.le hw (by unfold delta at hd; linarith)).trans h₁
  have hs := sub_pos.mpr (pow_lt_one₀ hz.1.le hz.2 (by decide) : (L q r)^2 < 1)
  rw [Xcoord,le_div_iff₀ hs] at he
  have ha := Acoef_pos hq
  have hp := Dminus_pos hq (show (0:ℝ) ∈ Ioo (-1:ℝ) 1 from ⟨neg_one_lt_zero,zero_lt_one⟩)
  have hh := pow_le_pow_left₀ (mul_pos hp hz.1).le hx.le 2
  rw [mul_pow] at hh
  rw [phi0_id hq,div_mul_eq_mul_div,div_le_div_iff₀ ha hd]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (Dminus q 0)),
    mul_le_mul_of_nonneg_right hh ha.le]

theorem phi_tangent (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    phi0 q + x*slope0 q ≤ Phi q x := by
  have hL : L q 0 = 0 := by
    have hh := lower hq.1 (left_mem_Icc.mpr zero_le_one)
    exact (minus_incr hq.1).injOn hh.1 (left_mem_Icc.mpr zero_le_one)
      (hh.2.1.trans (minus_zero q).symm)
  let f := fun r => phi0 q * (1 - (L q r)^2) - slope0 q*r^2
  have hc : Continuous f := (continuous_const.mul
    (continuous_const.sub ((L_cont hq.1 (by linarith [hq.2])).pow 2))).sub
    (continuous_const.mul (continuous_id.pow 2))
  have hf : f 0 = phi0 q := by simp [f,hL]
  have hx' := sqrt_inside hx
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (phi0 q)) := by
    rw [← hf]
    exact hc.continuousAt.continuousWithinAt
  rw [mul_comm x, ← le_sub_iff_add_le,phi_shift q _ hx]
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds hx'.1)] with r hr hr'
  have hr₁ : r < √x := hr'
  have hr₂ : r ∈ Ioo (0:ℝ) 1 := ⟨hr,hr₁.trans hx'.2⟩
  exact (sub_le_sub (phi_lower hq hr₂) (le_refl (slope0 q*r^2))).trans (shifted_lower hq hr₂ hx' hr₁.le)

end Lp.Overlap
end

#print axioms Lp.Overlap.phi_sub_anti
#print axioms Lp.Overlap.phi_tangent
#print axioms Lp.Overlap.phi_mono
#print axioms Lp.Overlap.wStar_sharp

