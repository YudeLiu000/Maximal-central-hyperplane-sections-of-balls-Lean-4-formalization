import PhiInv

/-!
# Polynomial barriers for the forward branch of the overlap

The barriers are written as A z² − (1−z²)P(u). These functions tend to
zero at the origin. This avoids analytic continuation of the auxiliary
quotient obtained by dividing by u².
-/
noncomputable section
open Real Set Filter Topology
namespace Lp.Overlap
variable {q z : ℝ}

theorem cCoef_id (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    cCoef q = (1+betaCoef q)*((1+q)*(2+q))/(10*(1-q)) := by
  have ha : 0 < 1-q := by linarith [hq.2]
  have hb : 0 < 2-q := by linarith [hq.2]
  unfold cCoef Acoef betaCoef
  field_simp
  ring

theorem coef_range (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    betaCoef q < 1/3 ∧ 0 < cCoef q ∧ cCoef q < 1 ∧ 4*cCoef q < 3+3*betaCoef q := by
  have h₀ := hq.1
  have ha : 0 < 1-q := by linarith [hq.2]
  have hb : 0 < 2-q := by linarith [hq.2]
  have hb₀ := betaCoef_pos hq
  have hβ : betaCoef q < 1/3 := (div_lt_iff₀ hb).mpr (by linarith [hq.2])
  have hc : 0 < cCoef q := by rw [cCoef_id hq]; positivity
  have hc' : cCoef q < 3/4*(1+betaCoef q) := by
    rw [cCoef_id hq,div_lt_iff₀ (by positivity)]
    have h₁ : (1+q)*(2+q) < 3/4*(10*(1-q)) := by nlinarith [hq.2]
    linarith only [mul_lt_mul_of_pos_left h₁ (by positivity : 0 < 1+betaCoef q)]
  exact ⟨hβ,hc,by linarith,by linarith⟩

theorem slope0_id (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    1+2*slope0 q = 3*(1-cCoef q-betaCoef q) := by
  have ha : 0 < 1-q := by linarith [hq.2]
  have hb : 0 < 2-q := by linarith [hq.2]
  have hq₀ := hq.1
  rw [cCoef_id hq]
  unfold slope0 j betaCoef
  field_simp
  ring

theorem barrier_nonpos {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h₀ : f 0 = 0)
    (hd : ∀ z ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ f z)
    (h : ∀ z ∈ Ioo (0:ℝ) 1, 0 < f z → deriv f z < 0)
    (hz : z ∈ Ioo (0:ℝ) 1) : f z ≤ 0 := by
  by_contra! hn
  have hc : ContinuousOn f (Icc 0 z) := by
    intro x hx
    rcases hx.1.eq_or_lt with he|he
    · subst x; exact hf.continuousWithinAt
    exact (hd x ⟨he,hx.2.trans_lt hz.2⟩).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hz.1.le) hc
  have hp := hn.trans_le (isMaxOn_iff.mp hm z (right_mem_Icc.mpr hz.1.le))
  have hx' : x ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hx.1 (fun he => hp.ne (h₀.symm.trans (congrArg f he))),hx.2.trans_lt hz.2⟩
  have hs := (hd x hx').hasDerivAt.tendsto_slope_zero_left
  have he : ∀ᶠ t in 𝓝[<] (0:ℝ), 0 ≤ t⁻¹ • (f (x+t)-f x) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (neg_neg_of_pos hx'.1))] with t ht ht'
    have ha : t < 0 := ht
    have hb : -x < t := ht'
    have hc' : x+t ∈ Icc 0 z := ⟨by linarith, by linarith [hx.2]⟩
    rw [smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ha.le)
      (sub_nonpos.mpr (isMaxOn_iff.mp hm _ hc'))
  exact (h x hx' hp).not_ge (ge_of_tendsto hs he)

def barrier (q : ℝ) (P : ℝ → ℝ) (z : ℝ) :=
  Acoef q*z^2 - (1-z^2)*P (stretch q z)

def flow (b u X : ℝ) := 3*(1+(1+b)*u)*X-u*(1+u)
def residual (b c u P D X : ℝ) := (2+(5*c+2+3*b)*P)*X - D*flow b u X

theorem barrier_id (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : z ∈ Ioo (0:ℝ) 1)
    {P : ℝ → ℝ} {D : ℝ} (hd : HasDerivAt P D (stretch q z)) :
    DifferentiableAt ℝ (barrier q P) z ∧
    z*deriv (barrier q P) z = (1-z^2)*residual (betaCoef q) (cCoef q) (stretch q z)
      (P (stretch q z)) D (Xcoord q z) := by
  have hs := stretch_deriv hq hz
  have h₁ := (hasDerivAt_id' z).fun_pow 2
  have h₂ := (h₁.const_mul (Acoef q)).sub ((h₁.const_sub 1).mul
    (hd.comp z hs.1.hasDerivAt))
  refine ⟨h₂.differentiableAt,?_⟩
  have ha := Acoef_pos hq
  have hx : 0 < 1-z^2 := sub_pos.mpr (pow_lt_one₀ hz.1.le hz.2 (by decide))
  have e₁ : (1-z^2)*Xcoord q z = Acoef q*z^2 := by rw [Xcoord,mul_div_cancel₀ _ hx.ne']
  have e₂ : (5*cCoef q+2+3*betaCoef q)*((1-z^2)*Xcoord q z) = 2*z^2 := by
    rw [e₁,cCoef]
    field_simp
    ring
  rw [show deriv (barrier q P) z = _ from h₂.deriv,residual,flow]
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub,pow_one,mul_one]
  linarith only [congrArg (fun a => (1-z^2)*D*a) hs.2,e₁,
    congrArg (fun a => P (stretch q z)*a) e₂]

theorem barrier_value (hz : z ∈ Ioo (0:ℝ) 1) (q : ℝ) (P : ℝ → ℝ) :
    barrier q P z = (1-z^2)*(Xcoord q z-P (stretch q z)) := by
  have hx : 0 < 1-z^2 := sub_pos.mpr (pow_lt_one₀ hz.1.le hz.2 (by decide))
  rw [barrier,Xcoord,mul_sub,mul_div_cancel₀ _ hx.ne']

theorem barrier_upper (hq : q ∈ Ioo (0:ℝ) (1/2)) {P D : ℝ → ℝ}
    (hc : ContinuousAt P 0) (h₀ : P 0 = 0)
    (hd : ∀ u, 0 < u → HasDerivAt P (D u) u)
    (hp : ∀ u, 0 < u → 0 < P u ∧ 0 < D u ∧
      residual (betaCoef q) (cCoef q) u (P u) (D u) (P u) ≤ 0)
    (hz : z ∈ Ioo (0:ℝ) 1) : Xcoord q z ≤ P (stretch q z) := by
  have he : stretch q 0 = 0 := by simp [stretch]
  have hb : ContinuousAt (barrier q P) 0 := by
    have h := (hasDerivAt_id' (0:ℝ)).continuousAt.pow 2
    exact (continuousAt_const.mul h).sub
      ((continuousAt_const.sub h).mul ((show ContinuousAt P (stretch q 0) by rw [he];exact hc).comp
        (stretch_at_zero hq)))
  have hneg : barrier q P z ≤ 0 := by
    apply barrier_nonpos hb (by simp [barrier,he,h₀])
      (fun x hx => (barrier_id hq hx (hd _ (stretch_pos hq hx))).1) _ hz
    intro x hx hpos
    have hx' : 0 < 1-x^2 := sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 (by decide))
    have h₁ := stretch_pos hq hx
    obtain ⟨hP,hD,hR⟩ := hp _ h₁
    rw [barrier_value hx] at hpos
    have hlt := sub_pos.mp (pos_of_mul_pos_right hpos hx'.le)
    apply neg_of_mul_neg_right _ hx.1.le
    rw [(barrier_id hq hx (hd _ h₁)).2]
    apply mul_neg_of_pos_of_neg hx'
    have haux (b c u t v X : ℝ) (hu : 0 < u) (ht : 0 < t) (hv : 0 < v)
        (htX : t < X) (hr : residual b c u t v t ≤ 0) : residual b c u t v X < 0 := by
      unfold residual flow at hr ⊢
      apply neg_of_mul_neg_left _ ht.le
      linarith only [mul_nonpos_of_nonneg_of_nonpos (ht.trans htX).le hr,
        mul_pos (sub_pos.mpr htX) (mul_pos hv (mul_pos hu (add_pos zero_lt_one hu)))]
    exact haux _ _ _ _ _ _ h₁ hP hD hlt hR
  rw [barrier_value hz] at hneg
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hneg
    (sub_pos.mpr (pow_lt_one₀ hz.1.le hz.2 (by decide))))


theorem X_lower (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : z ∈ Ioo (0:ℝ) 1) :
    stretch q z ≤ Xcoord q z := by
  have h₁ (x) (hx : x ∈ Ioo (0:ℝ) 1) := barrier_id hq hx (hasDerivAt_id (stretch q x))
  have hb : ContinuousAt (barrier q id) 0 := by
    have h := (hasDerivAt_id' (0:ℝ)).continuousAt.pow 2
    exact (continuousAt_const.mul h).sub
      ((continuousAt_const.sub h).mul (stretch_at_zero hq))
  have hpos : -(barrier q id z) ≤ 0 := by
    refine barrier_nonpos (f := fun x => -barrier q id x) hb.neg
      (by simp [barrier,stretch]) (fun x hx => (h₁ x hx).1.neg) ?_ hz
    intro x hx hn
    have hx' : 0 < 1-x^2 := sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 (by decide))
    have hu := stretch_pos hq hx
    change 0 < -(barrier q id x) at hn
    rw [barrier_value hx, id_eq] at hn
    have hlt := sub_neg.mp (neg_of_mul_neg_right (neg_pos.mp hn) hx'.le)
    rw [deriv.fun_neg]
    apply neg_neg_of_pos
    apply pos_of_mul_pos_right _ hx.1.le
    rw [(h₁ x hx).2,id_eq]
    apply mul_pos hx'
    have hc := (coef_range hq).2.1
    have hX : 0 < Xcoord q x := div_pos (mul_pos (Acoef_pos hq) (sq_pos_of_pos hx.1)) hx'
    unfold residual flow
    linarith only [mul_pos (add_pos zero_lt_one hu) (sub_pos.mpr hlt),
      mul_pos (mul_pos hc hu) hX]
  rw [barrier_value hz,id_eq] at hpos
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (neg_nonpos.mp hpos)
    (sub_pos.mpr (pow_lt_one₀ hz.1.le hz.2 (by decide))))

theorem residual_quadratic (b c u : ℝ) :
    residual b c u (u+c*u^2) (1+2*c*u) (u+c*u^2) =
      -c*u^3*((3+3*b-4*c)+c*u*(4+3*b-5*c)) := by
  unfold residual flow
  ring

theorem X_upper (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : z ∈ Ioo (0:ℝ) 1) :
    Xcoord q z ≤ stretch q z + cCoef q * stretch q z ^ 2 := by
  obtain ⟨_,hc,hc',hh⟩ := coef_range hq
  refine barrier_upper hq (P := fun u => u + cCoef q*u^2)
    (D := fun u => 1+2*cCoef q*u) (by fun_prop) (by simp) ?_ ?_ hz
  · intro u _
    convert (hasDerivAt_id' u).add (((hasDerivAt_id' u).fun_pow 2).const_mul (cCoef q)) using 1
    norm_num
    ring
  intro u hu
  refine ⟨by positivity,by positivity,?_⟩
  rw [residual_quadratic]
  have ha : 0 < 3+3*betaCoef q-4*cCoef q := by linarith
  have hb : 0 < 4+3*betaCoef q-5*cCoef q := by linarith
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hc.le) (by positivity)) (by positivity)

end Lp.Overlap
end

