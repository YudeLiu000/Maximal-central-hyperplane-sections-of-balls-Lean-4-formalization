import CriticalBase

/-! # Differential equations for the increasing inverse branch -/
noncomputable section
open Real Set Filter Topology
namespace Lp.Overlap
variable {q z r : ℝ}

def Acoef (q : ℝ) := (1-q)*(2-q)/3
def betaCoef (q : ℝ) := q/(2-q)
def cCoef (q : ℝ) := (2/Acoef q - 2 - 3*betaCoef q)/5

def Dminus (q z : ℝ) := (2:ℝ)^(-q)*q*((1+z)^(q-1)+(1-z)^(q-1))
def DDminus (q z : ℝ) := (2:ℝ)^(-q)*q*(q-1)*((1+z)^(q-2)-(1-z)^(q-2))

theorem Dminus_deriv (q : ℝ) (hz : z ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (minus q) (Dminus q z) z := by
  have hx : 0 < 1+z := by linarith [hz.1]
  have hy := sub_pos.mpr hz.2
  have hx' := ((hasDerivAt_id' z).const_add 1).rpow_const (p := q) (Or.inl hx.ne')
  have hy' := ((hasDerivAt_id' z).const_sub 1).rpow_const (p := q) (Or.inl hy.ne')
  convert (hx'.sub hy').const_mul ((2:ℝ)^(-q)) using 1
  unfold Dminus
  ring

theorem DDminus_deriv (q : ℝ) (hz : z ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (Dminus q) (DDminus q z) z := by
  have hx : 0 < 1+z := by linarith [hz.1]
  have hy := sub_pos.mpr hz.2
  have hx' := ((hasDerivAt_id' z).const_add 1).rpow_const (p := q-1) (Or.inl hx.ne')
  have hy' := ((hasDerivAt_id' z).const_sub 1).rpow_const (p := q-1) (Or.inl hy.ne')
  convert (hx'.add hy').const_mul ((2:ℝ)^(-q)*q) using 1
  unfold DDminus
  rw [show q-1-1=q-2 by ring]
  ring

theorem minus_ode (q : ℝ) (hz : z ∈ Ioo (-1:ℝ) 1) :
    (1-z^2)*DDminus q z = (1-q)*(2*z*Dminus q z - q*minus q z) := by
  have hx : 0 < 1+z := by linarith [hz.1]
  have hy := sub_pos.mpr hz.2
  have he (x : ℝ) (h : 0 < x) : x^(q-2) = x^q/x/x := by
    rw [show q-2 = q-1-1 by ring,Real.rpow_sub_one h.ne', Real.rpow_sub_one h.ne']
  unfold Dminus DDminus minus diff
  rw [he _ hx, he _ hy, Real.rpow_sub_one hx.ne', Real.rpow_sub_one hy.ne']
  field_simp
  ring

theorem L_inside (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    L q r ∈ Ioo (0:ℝ) 1 := by
  refine ⟨L_pos_unit hq hr, ?_⟩
  have h := L_incr hq.1 (Ioo_subset_Icc_self hr) (right_mem_Icc.mpr zero_le_one) hr.2
  simpa [L,left_one hq.1] using h

theorem Dminus_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : z ∈ Ioo (-1:ℝ) 1) :
    0 < Dminus q z := by
  have hx : 0 < 1+z := by linarith [hz.1]
  have hy := sub_pos.mpr hz.2
  have hq₀ := hq.1
  unfold Dminus
  positivity

theorem inverse_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (L q) (Dminus q (L q r))⁻¹ r := by
  have hz := L_inside hq hr
  have hz' : L q r ∈ Ioo (-1:ℝ) 1 := ⟨neg_one_lt_zero.trans hz.1,hz.2⟩
  apply HasDerivAt.of_local_left_inverse (L_cont hq.1 (by linarith [hq.2])).continuousAt
    (Dminus_deriv q hz') (Dminus_pos hq hz').ne'
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
  exact (lower hq.1 (Ioo_subset_Icc_self hx)).2.1

theorem inverse_deriv2 (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (deriv (L q)) (-(DDminus q (L q r))/(Dminus q (L q r))^3) r := by
  have hz := L_inside hq hr
  have hz' : L q r ∈ Ioo (-1:ℝ) 1 := ⟨neg_one_lt_zero.trans hz.1,hz.2⟩
  have hp := Dminus_pos hq hz'
  have h := ((DDminus_deriv q hz').comp r (inverse_deriv hq hr)).inv hp.ne'
  have he : deriv (L q) =ᶠ[𝓝 r] fun x => (Dminus q (L q x))⁻¹ := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact (inverse_deriv hq hx).deriv
  convert h.congr_of_eventuallyEq he using 1
  simp only [Function.comp_apply]
  field_simp

theorem star_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (LStar q) (r*DDminus q (L q r)/(Dminus q (L q r))^3) r := by
  have he : LStar q =ᶠ[𝓝 r] fun x => L q x - x * deriv (L q) x := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    rw [LStar,delta,w,sub_mul,one_mul,div_mul_cancel₀ _ (L_pos_unit hq hx).ne']
  have h := (inverse_slope hq hr).1.hasDerivAt.sub
    ((hasDerivAt_id' r).mul (inverse_deriv2 hq hr))
  convert h.congr_of_eventuallyEq he using 1
  ring

theorem star_diff (hq : q ∈ Ioo (0:ℝ) (1/2)) (r) (hr : r ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (LStar q) r := (star_deriv hq hr).differentiableAt

theorem star_deriv_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < deriv (LStar q) r := by
  have hz := L_inside hq hr
  have hz' : L q r ∈ Ioo (-1:ℝ) 1 := ⟨neg_one_lt_zero.trans hz.1,hz.2⟩
  have hp := Dminus_pos hq hz'
  have hd : 0 < DDminus q (L q r) := by
    have ha : 1-L q r < 1+L q r := by linarith [hz.1]
    have hb := Real.rpow_lt_rpow_of_neg (sub_pos.mpr hz.2) ha (by linarith [hq.2] : q-2 < 0)
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (mul_pos (by positivity) hq.1) (by linarith [hq.2])) (sub_neg.mpr hb)
  rw [(star_deriv hq hr).deriv]
  exact div_pos (mul_pos hr.1 hd) (pow_pos hp _)

theorem star_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) : 0 < LStar q r :=
  mul_pos (delta_range hq hr).1 (L_pos_unit hq hr)

theorem wStar_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < wStar q r :=
  div_pos (mul_pos hr.1 (star_deriv_pos hq hr)) (star_pos hq hr)

theorem star_mono (hq : q ∈ Ioo (0:ℝ) (1/2)) : MonotoneOn (LStar q) (Ioo 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun x hx => (star_diff hq x hx).continuousAt.continuousWithinAt)
  · exact fun x hx => (star_diff hq x (interior_subset hx)).differentiableWithinAt
  exact fun _ hx => (star_deriv_pos hq (interior_subset hx)).le


theorem delta_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (delta q) (delta q r * (wStar q r - w q r)/r) r := by
  have hl := L_pos_unit hq hr
  have hd := (delta_range hq hr).1
  have hr₀ := hr.1
  have he : delta q =ᶠ[𝓝 r] fun x => LStar q x/L q x := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    rw [LStar,mul_div_cancel_right₀ _ (L_pos_unit hq hx).ne']
  have h := (star_diff hq r hr).hasDerivAt.fun_div (inverse_slope hq hr).1.hasDerivAt hl.ne'
  convert h.congr_of_eventuallyEq he using 1
  rw [wStar,w, show LStar q r = delta q r*L q r from rfl]
  field_simp

/-- The parameter z below is the argument of the forward branch A₋. -/
def stretch (q z : ℝ) :=
  if z = 0 then 0 else z * Dminus q z / minus q z - 1
def Xcoord (q z : ℝ) := Acoef q*z^2/(1-z^2)

theorem Acoef_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) : 0 < Acoef q :=
  div_pos (mul_pos (by linarith [hq.2]) (by linarith [hq.2])) (by norm_num)

theorem betaCoef_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) : 0 < betaCoef q :=
  div_pos hq.1 (by linarith [hq.2])

theorem minus_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : z ∈ Ioo (0:ℝ) 1) :
    0 < minus q z := by
  have h := minus_incr hq.1 (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hz) hz.1
  rwa [minus_zero] at h

theorem stretch_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : z ∈ Ioo (0:ℝ) 1) :
    0 < stretch q z := by
  have hz' : z ∈ Ioo (-1:ℝ) 1 := ⟨neg_one_lt_zero.trans hz.1,hz.2⟩
  have h := (minus_diff hq hz).2
  rw [(Dminus_deriv q hz').deriv,div_lt_iff₀ hz.1,mul_comm] at h
  rw [stretch,if_neg hz.1.ne',sub_pos,one_lt_div (minus_pos hq hz)]
  exact h

theorem stretch_at_zero (hq : q ∈ Ioo (0:ℝ) (1/2)) : ContinuousAt (stretch q) 0 := by
  have hz : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := ⟨neg_one_lt_zero,zero_lt_one⟩
  have hp := Dminus_pos hq hz
  have hs := (Dminus_deriv q hz).tendsto_slope_zero
  simp only [zero_add,minus_zero,sub_zero,smul_eq_mul] at hs
  have hg := ((DDminus_deriv q hz).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := (0:ℝ)) (s := {0}ᶜ))).div hs hp.ne'
  have he : stretch q =ᶠ[𝓝[≠] (0:ℝ)] fun u =>
      Dminus q u/(u⁻¹*minus q u) - 1 := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hn : u ≠ 0 := hu
    rw [stretch,if_neg hn]
    simp only [div_eq_mul_inv,mul_inv,inv_inv]
    ring
  rw [continuousAt_iff_punctured_nhds]
  have ht := (hg.sub (tendsto_const_nhds (x := (1:ℝ)))).congr' he.symm
  rw [div_self hp.ne',sub_self] at ht
  rw [show stretch q 0 = 0 by simp [stretch]]
  exact ht

theorem stretch_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : z ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (stretch q) z ∧
    z*deriv (stretch q) z =
      3*(1+(1+betaCoef q)*stretch q z)*Xcoord q z - stretch q z*(1+stretch q z) := by
  have hz' : z ∈ Ioo (-1:ℝ) 1 := ⟨neg_one_lt_zero.trans hz.1,hz.2⟩
  have he : stretch q =ᶠ[𝓝 z] fun x => x*Dminus q x/minus q x-1 := by
    filter_upwards [eventually_ne_nhds hz.1.ne'] with x hx
    rw [stretch,if_neg hx]
  have hp := minus_pos hq hz
  have hd := ((((hasDerivAt_id' z).mul (DDminus_deriv q hz')).fun_div
    (Dminus_deriv q hz') hp.ne').sub_const 1).congr_of_eventuallyEq he
  refine ⟨hd.differentiableAt,?_⟩
  have ha : 0 < 1-z^2 := sub_pos.mpr (pow_lt_one₀ hz.1.le hz.2 (by decide))
  have hb : 0 < 2-q := by linarith [hq.2]
  have h₂ := minus_ode q hz'
  rw [mul_comm,← eq_div_iff ha.ne'] at h₂
  rw [hd.deriv,h₂,he.eq_of_nhds,Xcoord,betaCoef,Acoef,Pi.mul_apply]
  field_simp
  ring

theorem stretch_transform (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    stretch q (L q r) = delta q r/w q r := by
  have hz := L_inside hq hr
  have hp := Dminus_pos hq (show L q r ∈ Ioo (-1:ℝ) 1 from ⟨neg_one_lt_zero.trans hz.1,hz.2⟩)
  have hl := hz.1
  have hr₀ := hr.1
  rw [stretch,if_neg hl.ne', (lower hq.1 (Ioo_subset_Icc_self hr)).2.1,
    delta,w,(inverse_deriv hq hr).deriv]
  field_simp


theorem wStar_formula (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    delta q r * wStar q r =
    3*(1+betaCoef q*delta q r)*(w q r)^2*Xcoord q (L q r) := by
  have hz := L_inside hq hr
  have hz' : L q r ∈ Ioo (-1:ℝ) 1 := ⟨neg_one_lt_zero.trans hz.1,hz.2⟩
  have hp := Dminus_pos hq hz'
  have hL := hz.1
  have ha : 0 < 1-(L q r)^2 := sub_pos.mpr (pow_lt_one₀ hz.1.le hz.2 (by decide))
  have hb : 0 < 2-q := by linarith [hq.2]
  have h₂ := minus_ode q hz'
  rw [mul_comm,← eq_div_iff ha.ne', (lower hq.1 (Ioo_subset_Icc_self hr)).2.1] at h₂
  rw [wStar,(star_deriv hq hr).deriv, show LStar q r = delta q r*L q r from rfl,
    ← mul_div_assoc, mul_div_mul_left _ _ (delta_range hq hr).1.ne']
  rw [h₂,Xcoord,betaCoef,Acoef,delta,w,(inverse_deriv hq hr).deriv]
  field_simp
  ring

end Lp.Overlap
end

