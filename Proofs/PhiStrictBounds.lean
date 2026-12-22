import PhiExtension

/-! # Strict interior estimates, including the borderline case of zero slope -/
noncomputable section
open Real Set Filter Topology
namespace Lp.Overlap
variable {q r u z x : ℝ}

theorem model_residual_nonneg_slope (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : 0 ≤ slope0 q) (hu : 0 < u) :
    residual (betaCoef q) (cCoef q) u (model (betaCoef q) (cCoef q) u)
      (modelDeriv (betaCoef q) (cCoef q) u) (model (betaCoef q) (cCoef q) u) ≤ 0 := by
  let b := betaCoef q
  let h := cCoef q/divisor b u
  have hb := betaCoef_pos hq
  have hb₀ : 0 < b := hb
  obtain ⟨hb',hc,hc',_⟩ := coef_range hq
  have ht := divisor_pos hb hu
  have hh : 0 < h := div_pos hc ht
  have hh' : h ≤ cCoef q :=
    div_le_self hc.le (by unfold divisor; exact le_add_of_nonneg_right (by positivity))
  have he : cCoef q = h * divisor b u := (div_mul_cancel₀ _ ht.ne').symm
  have hw : h+b ≤ 2/3 := by unfold b; linarith [slope0_id hq]
  have h₁ : 8*b ≤ 3+3*b-4*h := by
    have : b < 1/3 := hb'
    linarith
  have h₂ : 5*b ≤ 4+3*b-5*h := by linarith
  change residual b _ u (u+h*u^2) (1+2*h*u-h*b*(u/(1+u))^2/divisor b u) (u+h*u^2) ≤ 0
  rw [residual_decomp]
  linarith only [model_error hb₀ hu hh (hh'.trans_lt hc') he,
    mul_le_mul_of_nonneg_left (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂
      (mul_pos hh hu).le)) (by positivity : 0 ≤ h*u^3)]

theorem X_sharp_nonneg_slope (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : 0 ≤ slope0 q)
    (hz : z ∈ Ioo (0:ℝ) 1) :
    Xcoord q z ≤ model (betaCoef q) (cCoef q) (stretch q z) := by
  have hb := betaCoef_pos hq
  have hc := (coef_range hq).2.1
  refine barrier_upper hq (D := modelDeriv (betaCoef q) (cCoef q)) ?_ ?_
    (fun _ hu => model_deriv hb _ hu) ?_ hz
  · have hd : ContinuousAt (divisor (betaCoef q)) 0 := by
      unfold divisor
      fun_prop (disch := norm_num)
    exact continuousAt_id.add ((continuousAt_const.div hd (by simp [divisor])).mul
      (continuousAt_id.pow 2))
  · simp [model]
  intro u hu
  exact ⟨(model_pos hb hc hu).1,(model_pos hb hc hu).2,model_residual_nonneg_slope hq hs hu⟩

theorem wStar_strict_lower (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    3*w q r < wStar q r := by
  have hd := (delta_range hq hr).1
  have hw := w_pos hq hr
  have hb := betaCoef_pos hq
  have h := X_lower hq (L_inside hq hr)
  rw [stretch_transform hq hr] at h
  apply lt_of_mul_lt_mul_left _ hd.le
  rw [wStar_formula hq hr]
  calc
    _ = 3*(w q r)^2*(delta q r/w q r) := by field_simp
    _ ≤ 3*(w q r)^2*Xcoord q (L q r) := mul_le_mul_of_nonneg_left h (by positivity)
    _ < _ := by
      have hx : 0 < Xcoord q (L q r) := (div_pos hd hw).trans_le h
      apply mul_lt_mul_of_pos_right _ hx
      exact mul_lt_mul_of_pos_right (lt_mul_of_one_lt_right (by norm_num)
        (lt_add_of_pos_right _ (mul_pos hb hd))) (sq_pos_of_pos hw)

theorem wStar_strict_upper (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    (1+2*slope0 q)*delta q r < 3-wStar q r := by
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
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [h₁,mul_pos (mul_pos hb (sub_pos.mpr hc))
    (pow_pos hd 3)]

theorem wStar_strict_sharp (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : 0 ≤ slope0 q) (hr : r ∈ Ioo (0:ℝ) 1) :
    c q * delta q r + j q*(delta q r)^2 < 3-wStar q r := by
  have hd := (delta_range hq hr).1
  have hw := w_pos hq hr
  have hb := betaCoef_pos hq
  have h₀ : 0 < 1+betaCoef q*delta q r := by positivity
  have hu := X_sharp_nonneg_slope hq hs (L_inside hq hr)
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
    have hh : j q < 3/7 := by
      rw [slope0,le_div_iff₀ (by positivity),zero_mul] at hs
      by_contra! hle
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) hj.le]
    unfold c slope0
    field_simp
    nlinarith [mul_pos hj (sub_pos.mpr hh)]
  rw [slope0_id hq] at h₃
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [h₁,mul_lt_mul_of_pos_right h₃ (sq_pos_of_pos hd),
    mul_lt_mul_of_pos_right h₂ (pow_pos hd 3)]


theorem phi_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (Phi q) ((3-wStar q (√x)-delta q (√x))/(2*delta q (√x))) x := by
  have hh := (shifted_deriv hq (sqrt_inside hx) 0).comp_of_eq x (Real.hasDerivAt_sqrt hx.1.ne') rfl
  have he : Phi q =ᶠ[𝓝 x] shifted q 0 ∘ Real.sqrt := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    simpa only [zero_mul,sub_zero] using phi_shift q 0 hy
  convert hh.congr_of_eventuallyEq he using 1
  have hp := (delta_range hq (sqrt_inside hx)).1
  have hr := (sqrt_inside hx).1
  field_simp
  ring

theorem phi_deriv_strict (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1) :
    slope0 q < deriv (Phi q) x ∧ deriv (Phi q) x < 1 := by
  have hr := sqrt_inside hx
  have hp := (delta_range hq hr).1
  have h₁ := wStar_strict_upper hq hr
  have h₂ := wStar_strict_lower hq hr
  rw [(phi_deriv hq hx).deriv,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor
  · linarith only [h₁]
  unfold delta
  linarith only [h₂]

theorem phi_delta_identity (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    3-wStar q r = (1+2*deriv (Phi q) (r^2))*delta q r := by
  have hr₂ : r^2 ∈ Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos hr.1,by nlinarith [hr.1,hr.2]⟩
  have hp := (delta_range hq hr).1
  rw [(phi_deriv hq hr₂).deriv,Real.sqrt_sq hr.1.le]
  field_simp
  ring

theorem delta_strictMono (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictMonoOn (delta q) (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hr => (delta_deriv hq hr).continuousAt.continuousWithinAt) ?_
  intro r hr
  rw [interior_Ioo] at hr
  rw [(delta_deriv hq hr).deriv]
  have hw : w q r < wStar q r := by linarith [w_pos hq hr,wStar_strict_lower hq hr]
  exact div_pos (mul_pos (delta_range hq hr).1 (sub_pos.mpr hw)) hr.1

theorem overlapbounds (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧ EqOn F (Phi q) (Ici 0) ∧
      F 0 = 3*(b q)^2/((1/q-1)*(2/q-1)) ∧
      deriv F 0 = (7-13*j q-9*(j q)^2)/(5*(2+j q)) ∧
      (∀ x ∈ Ioo (0:ℝ) 1, deriv F 0 < deriv (Phi q) x ∧ deriv (Phi q) x < 1) ∧
      (0 ≤ deriv F 0 → ∀ r ∈ Ioo (0:ℝ) 1,
        (2-5/2*j q)*delta q r + j q*(delta q r)^2 < 3-wStar q r) := by
  obtain ⟨F,ha,hf,hd,he⟩ := phi_extension hq
  refine ⟨F,ha,he,hf,hd.deriv,?_,?_⟩
  · rw [hd.deriv]
    exact fun _ hx => phi_deriv_strict hq hx
  rw [hd.deriv]
  exact fun hs _ hr => wStar_strict_sharp hq hs hr

end Lp.Overlap
end
#print axioms Lp.Overlap.overlapbounds
#print axioms Lp.Overlap.phi_delta_identity
#print axioms Lp.Overlap.delta_strictMono
