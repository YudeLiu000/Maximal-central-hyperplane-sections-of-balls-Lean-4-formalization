import PhiBarrier

/-! # The sharper barrier in the case of positive initial slope -/
noncomputable section
open Real Set Filter Topology
namespace Lp.Overlap
variable {q u b c h z : ℝ}

def divisor (b u : ℝ) := 1+b*(u/(1+u))
def model (b c u : ℝ) := u+c/divisor b u*u^2
def modelDeriv (b c u : ℝ) :=
  1+2*(c/divisor b u)*u - (c/divisor b u)*b*(u/(1+u))^2/divisor b u

theorem divisor_pos (hb : 0 < b) (hu : 0 < u) : 0 < divisor b u := by
  unfold divisor
  positivity

theorem model_deriv (hb : 0 < b) (c : ℝ) (hu : 0 < u) :
    HasDerivAt (model b c) (modelDeriv b c u) u := by
  have ht := divisor_pos hb hu
  have hd : HasDerivAt (divisor b) (b*(1*(1+u)-u*1)/(1+u)^2) u := by
    have hh := (((hasDerivAt_id' u).fun_div ((hasDerivAt_id' u).const_add 1)
      (by positivity)).const_mul b).const_add 1
    convert hh using 1
    ring
  have h := (hasDerivAt_id' u).add (((hasDerivAt_const u c).fun_div hd ht.ne').mul
    ((hasDerivAt_id' u).fun_pow 2))
  convert h using 1
  unfold modelDeriv
  norm_num
  field_simp
  ring

theorem model_pos (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) :
    0 < model b c u ∧ 0 < modelDeriv b c u := by
  have ht := divisor_pos hb hu
  have ha : u/(1+u) < u :=
    div_lt_self hu (by linarith)
  have hd : 0 < u/(1+u) := by positivity
  have he : b*(u/(1+u)) < divisor b u := by unfold divisor; linarith
  have hf : b*(u/(1+u))^2/divisor b u < u := by
    rw [div_lt_iff₀ ht, sq, ← mul_assoc]
    exact (mul_lt_mul_of_pos_right he hd).trans_le
      ((mul_le_mul_of_nonneg_left ha.le ht.le).trans_eq (mul_comm _ _))
  have hh := mul_lt_mul_of_pos_left hf (div_pos hc ht)
  unfold model modelDeriv
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc, ← mul_assoc] at hh
  linarith [mul_pos (div_pos hc ht) hu]

theorem residual_decomp (b c h u : ℝ) :
    residual b c u (u+h*u^2) (1+2*h*u-h*b*(u/(1+u))^2/divisor b u) (u+h*u^2) =
      -h*u^3*((3+3*b-4*h)+h*u*(4+3*b-5*h)) +
      5*(c-h)*(u+h*u^2)^2 +
      h*b*(u/(1+u))^2/divisor b u * flow b u (u+h*u^2) := by
  rw [← residual_quadratic]
  unfold residual
  ring

theorem flow_bound (b h : ℝ) (hu : 0 < u) :
    flow b u (u+h*u^2) ≤ 3*divisor b u*u*(1+u)*(1+h*u) := by
  have ht : divisor b u*(1+u) = 1+(1+b)*u := by
    rw [divisor,add_mul,mul_assoc,div_mul_cancel₀ _ (by positivity : 1+u ≠ 0)]
    ring
  rw [flow, ← ht]
  linarith only [mul_pos hu (by positivity : 0 < 1+u)]

theorem model_error (hb : 0 < b) (hu : 0 < u)
    (hh : 0 < h) (hh' : h < 1) (he : c = h * divisor b u) :
    5*(c-h)*(u+h*u^2)^2 +
      h*b*(u/(1+u))^2/divisor b u * flow b u (u+h*u^2) ≤ h*b*u^3*(8+5*h*u) := by
  have ht := divisor_pos hb hu
  have hr : (1+h*u)/(1+u) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by nlinarith)
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (flow_bound b h hu) (by positivity))) ?_
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right
    (by positivity : 0 ≤ h*b*u^3*(8+5*h*u)) hr)
  rw [he,show h*divisor b u-h = h*b*(u/(1+u)) by unfold divisor; ring]
  field_simp
  ring

theorem model_residual (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : 0 < slope0 q) (hu : 0 < u) :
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
  have hw : h+b < 2/3 := by unfold b; linarith [slope0_id hq]
  have h₁ : 8*b ≤ 3+3*b-4*h := by
    have : b < 1/3 := hb'
    linarith
  have h₂ : 5*b ≤ 4+3*b-5*h := by linarith
  change residual b _ u (u+h*u^2) (1+2*h*u-h*b*(u/(1+u))^2/divisor b u) (u+h*u^2) ≤ 0
  rw [residual_decomp]
  linarith only [model_error hb₀ hu hh (hh'.trans_lt hc') he,
    mul_le_mul_of_nonneg_left (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂
      (mul_pos hh hu).le)) (by positivity : 0 ≤ h*u^3)]

theorem X_sharp (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : 0 < slope0 q)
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
  exact ⟨(model_pos hb hc hu).1,(model_pos hb hc hu).2,model_residual hq hs hu⟩

end Lp.Overlap
end

