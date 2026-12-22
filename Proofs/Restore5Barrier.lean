import Exact5Delta

/-! Strict barriers in the scalar differential equation for y, lines 1321–1353. -/
noncomputable section
open Real Set Filter Topology
namespace Lp.Overlap.Manuscript
variable {q z r x : ℝ}

private theorem no_contact {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h₀ : 0 < f 0)
    (hd : ∀ z ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ f z)
    (h : ∀ z ∈ Ioo (0:ℝ) 1, f z = 0 → 0 < deriv f z)
    (hz : z ∈ Ioo (0:ℝ) 1) : 0 < f z := by
  by_contra! hn
  have hc : ContinuousOn f (Icc 0 z) := by
    intro a ha
    rcases ha.1.eq_or_lt with he|he
    · subst a; exact hf.continuousWithinAt
    exact (hd a ⟨he,ha.2.trans_lt hz.2⟩).continuousAt.continuousWithinAt
  have hs : IsCompact (Icc 0 z ∩ f ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have hne : (Icc 0 z ∩ f ⁻¹' Iic 0).Nonempty :=
    ⟨z,right_mem_Icc.mpr hz.1.le,hn⟩
  obtain ⟨a,ha,hm⟩ := hs.exists_isMinOn hne continuousOn_id
  have hfa : f a ≤ 0 := ha.2
  have ha' : a ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne ha.1.1 (by rintro rfl; linarith),ha.1.2.trans_lt hz.2⟩
  have before : ∀ᶠ t in 𝓝[<] (0:ℝ), 0 < f (a+t) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (neg_neg_of_pos ha'.1))] with t ht ht'
    have ha₀ : t < 0 := ht
    have hb : -a < t := ht'
    by_contra! hle
    have hk : a ≤ a+t := isMinOn_iff.mp hm (a+t)
      ⟨⟨by linarith, by linarith [ha.1.2]⟩, hle⟩
    linarith
  have hlim : Tendsto (fun t => f (a+t)) (𝓝[<] (0:ℝ)) (𝓝 (f a)) := by
    have ht : Tendsto (fun t => a+t) (𝓝[<] (0:ℝ)) (𝓝 a) := by
      simpa only [add_zero] using ((show Continuous (fun t => a+t) from continuous_const.add continuous_id).tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio 0))
    exact (hd a ha').continuousAt.tendsto.comp ht
  have hz' := hfa.antisymm (ge_of_tendsto hlim (before.mono fun _ h => h.le))
  have hs' := (hd a ha').hasDerivAt.tendsto_slope_zero_left
  apply (h a ha' hz').not_ge
  apply le_of_tendsto hs'
  filter_upwards [before,self_mem_nhdsWithin] with t ht ht'
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (show t < 0 from ht').le)
    (sub_nonneg.mpr (hfa.trans ht.le))

private theorem upper_barrier {f : ℝ → ℝ} (hf : ContinuousAt f 0)
    (hd : ∀ z ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ f z)
    (h : ∀ z ∈ Ioo (0:ℝ) 1, f 0 ≤ f z → deriv f z < 0)
    (hz : z ∈ Ioo (0:ℝ) 1) : f z < f 0 := by
  have hle (u) (hu : u ∈ Ioo (0:ℝ) 1) : f u ≤ f 0 := by
    apply sub_nonpos.mp
    refine barrier_nonpos (f := fun v => f v-f 0) (hf.sub continuousAt_const) (sub_self _)
      (fun v hv => (hd v hv).sub_const _) ?_ hu
    intro v hv hp
    rw [((hd v hv).hasDerivAt.sub_const (f 0)).deriv]
    exact h v hv (sub_pos.mp hp).le
  refine (hle z hz).lt_of_ne ?_
  intro he
  have hm : IsLocalMax f z := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with v hv using (hle v hv).trans_eq he.symm
  exact (h z hz he.ge).ne hm.deriv_eq_zero

theorem Y_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : z ∈ Ioo (0:ℝ) 1) : 0 < Y q z := by
  have hc := (coef_range hq).2.1
  refine no_contact (Y_analytic hq).continuousAt (by rw [Y_zero]; exact hc)
    (fun _ hu => (Y_equation hq hu).1) ?_ hz
  intro u hu he
  apply pos_of_mul_pos_right _ hu.1.le
  rw [(Y_equation hq hu).2,he,Yflow]
  linarith

theorem Y_lt (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : z ∈ Ioo (0:ℝ) 1) :
    Y q z < cCoef q := by
  rw [← Y_zero q]
  refine upper_barrier (Y_analytic hq).continuousAt (fun _ hu => (Y_equation hq hu).1) ?_ hz
  intro u hu he
  rw [Y_zero] at he
  have hy := Y_pos hq hu
  have hx := stretch_pos hq hu
  have ha := sub_pos.mpr (coef_range hq).2.2.1
  have hb := sub_pos.mpr (coef_range hq).2.2.2
  apply lt_of_mul_lt_mul_left _ hu.1.le
  rw [mul_zero,(Y_equation hq hu).2,Yflow]
  exact sub_neg.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr he)) (by positivity))

/-- The three strictly decreasing bounds on the logarithmic derivative of
`(1 + β δ)y`. In these coordinates δ = d, w u = d, and w* = star. -/
theorem enhanced_log_chain {b c u y w d star : ℝ} (hb : 0 < b) (hb' : b < 1/3)
    (hu : 0 < u) (hy : 0 < y) (hy' : y < c) (h : c+b ≤ 2/3)
    (hw : 0 < w) (hd : 0 < d) (huw : w*u = d) (hwd : w+d = 1)
    (hs : star = 3*(1+b*d)*(w+d*y)) (hc : c ≤ (1+b*d)*y) :
    w * Yflow b c u y / y + b*(d*(star-w))/(1+b*d) <
      b*d*(5*w+6*d*y-8+(star-w)/(1+b*d)) ∧
    b*d*(5*w+6*d*y-8+(star-w)/(1+b*d)) < b*d*(8*w+9*d*y-8) ∧
    b*d*(8*w+9*d*y-8) < 0 := by
  have h₃ : 3+3*b-4*c > 8*b := by linarith
  have h₄ : 0 < 1-c := by linarith
  have hi : 8*b < (3+3*b-4*c)*(1+u*y)+(1-c)*u*y := by
    nlinarith only [h₃,mul_pos (show 0 < 3+3*b-4*c by linarith) (mul_pos hu hy),
      mul_pos (mul_pos h₄ hu) hy]
  have ha : w * Yflow b c u y / y < b*d*(5*w+6*d*y-8) := by
    rw [div_lt_iff₀ hy,show w * Yflow b c u y =
      (5*w+6*d*y)*(c-y)-d*y*((3+3*b-4*c)*(1+u*y)+(1-c)*u*y) by
        rw [← huw,Yflow]; ring]
    linarith only [mul_le_mul_of_nonneg_left (by linarith only [hc] : c-y ≤ b*d*y)
      (by positivity : 0 ≤ 5*w+6*d*y), mul_lt_mul_of_pos_left hi (mul_pos hd hy)]
  have he : (star-w)/(1+b*d) < 3*(w+d*y) := by
    rw [div_lt_iff₀ (by positivity : 0 < 1+b*d),hs]
    linarith only [hw]
  refine ⟨?_,mul_lt_mul_of_pos_left (by linarith only [he]) (mul_pos hb hd),?_⟩
  · rw [mul_add (b*d),show b*d*((star-w)/(1+b*d)) = b*(d*(star-w))/(1+b*d) by ring]
    exact add_lt_add_right ha _
  rw [show 8*w+9*d*y-8 = d*(9*y-8) by linarith only [hwd]]
  exact mul_neg_of_pos_of_neg (mul_pos hb hd) (mul_neg_of_pos_of_neg hd (by linarith))

def enhanced (q z : ℝ) :=
  (1+betaCoef q*(stretch q z/(1+stretch q z)))*Y q z

theorem enhanced_zero (q : ℝ) : enhanced q 0 = cCoef q := by
  simp [enhanced,stretch,Y_zero]

theorem enhanced_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : z ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (enhanced q) z := by
  have hu := (stretch_deriv hq hz).1
  have hy := (Y_equation hq hz).1
  have hp := stretch_pos hq hz
  exact ((((hu.hasDerivAt.fun_div (hu.hasDerivAt.const_add 1)
    (by positivity)).const_mul (betaCoef q)).const_add 1).mul hy.hasDerivAt).differentiableAt

theorem enhanced_at (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    enhanced q (L q r) = (1+betaCoef q * delta q r)*Y q (L q r) := by
  have hw := w_pos hq hr
  rw [enhanced,stretch_transform hq hr,
    show 1+delta q r/w q r = 1/w q r by field_simp; unfold delta; ring,
    show delta q r/w q r/(1/w q r) = delta q r by field_simp]

/-- v d/dv of the logarithm of the product, using δ̇=δ(w*−w). -/
theorem enhanced_log_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    r * deriv (fun t => log (enhanced q (L q t))) r =
      w q r * Yflow (betaCoef q) (cCoef q) (stretch q (L q r)) (Y q (L q r)) / Y q (L q r) +
      betaCoef q * (delta q r*(wStar q r - w q r))/(1+betaCoef q*delta q r) := by
  have hz := L_inside hq hr
  have hd := (delta_range hq hr).1
  have hb := betaCoef_pos hq
  have hy := Y_pos hq hz
  have hr₀ := hr.1
  have hY := (Y_equation hq hz).1.hasDerivAt.comp r (inverse_slope hq hr).1.hasDerivAt
  have he : (fun t => enhanced q (L q t)) =ᶠ[𝓝 r]
      fun t => (1+betaCoef q*delta q t)*Y q (L q t) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht using enhanced_at hq ht
  have h := (((((delta_deriv hq hr).const_mul (betaCoef q)).const_add 1).mul hY).congr_of_eventuallyEq he).log
    (show enhanced q (L q r) ≠ 0 by rw [enhanced_at hq hr]; positivity)
  rw [h.deriv,enhanced_at hq hr,← (Y_equation hq hz).2,← mul_assoc (w q r) (L q r),
    ← (dot_coordinates hq hr).1]
  simp only [Function.comp_apply]
  field_simp
  ring

theorem enhanced_lt (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : 0 ≤ slope0 q)
    (hz : z ∈ Ioo (0:ℝ) 1) : enhanced q z < cCoef q := by
  have h := stretch_at_zero hq
  have hc : ContinuousAt (enhanced q) 0 :=
    (continuousAt_const.add (continuousAt_const.mul (h.div (continuousAt_const.add h)
      (by norm_num [stretch])))).mul (Y_analytic hq).continuousAt
  rw [← enhanced_zero q]
  refine upper_barrier hc (fun _ hu => enhanced_deriv hq hu) ?_ hz
  intro u hu he
  rw [enhanced_zero] at he
  obtain ⟨hr,hz⟩ := forward_inside hq hu
  rw [← hz] at he ⊢
  have hL := L_inside hq hr
  have hb := betaCoef_pos hq
  have hd := (delta_range hq hr).1
  have hw := w_pos hq hr
  have hy := Y_pos hq hL
  have hp : 0 < enhanced q (L q (minus q u)) := by rw [enhanced_at hq hr]; positivity
  rw [enhanced_at hq hr] at he
  have hc := enhanced_log_chain hb (coef_range hq).1 (stretch_pos hq hL) hy (Y_lt hq hL)
    (by linarith [slope0_id hq]) hw hd
    (by rw [stretch_transform hq hr,mul_div_cancel₀ _ hw.ne']) (by unfold delta; ring)
    (star_Y hq hr) he
  have hn := hc.1.trans (hc.2.1.trans hc.2.2)
  rw [← enhanced_log_deriv hq hr] at hn
  have h := ((enhanced_deriv hq hL).hasDerivAt.comp _ (inverse_slope hq hr).1.hasDerivAt).log hp.ne'
  rw [show deriv (fun t => log (enhanced q (L q t))) (minus q u) = _ from h.deriv] at hn
  by_contra! hge
  exact hn.not_ge (mul_nonneg hr.1.le (div_nonneg
    (mul_nonneg hge (inverse_slope hq hr).2.1.le) hp.le))

theorem phi_deriv_strict (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1) :
    slope0 q < deriv (Phi q) x ∧ deriv (Phi q) x < 1 := by
  have hr := sqrt_inside hx
  have hy := Y_pos hq (L_inside hq hr)
  have hy' := Y_lt hq (L_inside hq hr)
  have hc := (coef_range hq).2.2.1
  have hb := betaCoef_pos hq
  have hd := (delta_range hq hr).1
  have hw := w_pos hq hr
  have he := phi_Y hq hr
  rw [Real.sq_sqrt hx.1.le] at he
  have h₁ := mul_pos (mul_pos hb hd) (sub_pos.mpr (hy'.trans hc))
  have h₂ := mul_pos (mul_pos hb hd) hy
  have h₃ := mul_pos hb hw
  have h₄ : delta q (√x) = 1-w q (√x) := rfl
  constructor
  · rw [h₄] at h₁ he
    obtain ⟨F,ha,_,hdF,hEq⟩ := phi_series_exact hq
    have hzero := phi_slope_from_Y hq ha hEq
    rw [hdF.deriv] at hzero
    linarith only [he,h₁,hy',hzero]
  linarith only [he,h₂,h₃,hy]

theorem wStar_strict_sharp (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : 0 ≤ slope0 q)
    (hr : r ∈ Ioo (0:ℝ) 1) :
    (2-5/2*j q)*delta q r + j q*(delta q r)^2 < 3-wStar q r := by
  have hd := (delta_range hq hr).1
  have hw := w_pos hq hr
  have h₁ := enhanced_lt hq hs (L_inside hq hr)
  rw [enhanced_at hq hr] at h₁
  have hj := (j_facts hq).1
  have hh : j q < 3/7 := by
    rw [slope0,le_div_iff₀ (by positivity),zero_mul] at hs
    by_contra! hle
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) hj.le]
  have hβ : betaCoef q = j q/(2+j q) := by
    rw [eq_div_iff (by positivity)]
    have ha : 0 < 1-q := by linarith [hq.2]
    have ha' : 0 < 2-q := by linarith [hq.2]
    unfold j betaCoef
    field_simp
    ring
  have h₂ : j q < 3*betaCoef q := by
    rw [hβ,← mul_div_assoc,lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos hj (sub_pos.mpr (show j q < 1 by linarith only [hh]))]
  have h₃ : 2-5/2*j q < 1+2*slope0 q := by
    have he : 1+2*slope0 q = (12-17*j q+betaCoef q*(1-j q))/5 := by
      rw [hβ,slope0]
      field_simp
      ring
    rw [he]
    linarith only [hh,mul_pos (betaCoef_pos hq) (sub_pos.mpr (j_facts hq).2.1)]
  have he := phi_Y hq hr
  have hv : 2*slope0 q + 3*betaCoef q*delta q r < 2*deriv (Phi q) (r^2) := by
    rw [delta] at h₁ he ⊢
    linarith only [h₁,he,slope0_id hq]
  rw [phi_delta_identity hq hr]
  linarith only [mul_lt_mul_of_pos_right hv hd,mul_lt_mul_of_pos_right h₃ hd,
    mul_lt_mul_of_pos_right h₂ (sq_pos_of_pos hd)]

theorem overlapbounds (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧ EqOn F (Phi q) (Ici 0) ∧
      F 0 = 3*(b q)^2/((1/q-1)*(2/q-1)) ∧
      deriv F 0 = (7-13*j q-9*(j q)^2)/(5*(2+j q)) ∧
      (∀ x ∈ Ioo (0:ℝ) 1, deriv F 0 < deriv (Phi q) x ∧ deriv (Phi q) x < 1) ∧
      (0 ≤ deriv F 0 → ∀ r ∈ Ioo (0:ℝ) 1,
        (2-5/2*j q)*delta q r + j q*(delta q r)^2 < 3-wStar q r) := by
  obtain ⟨F,ha,hf,hd,he⟩ := phi_series_exact hq
  refine ⟨F,ha,he,hf,hd.deriv,?_,?_⟩
  · rw [hd.deriv]
    exact fun _ hx => phi_deriv_strict hq hx
  rw [hd.deriv]
  exact fun hs _ hr => wStar_strict_sharp hq hs hr

end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.Y_lt
#print axioms Lp.Overlap.Manuscript.enhanced_lt
#print axioms Lp.Overlap.Manuscript.overlapbounds
