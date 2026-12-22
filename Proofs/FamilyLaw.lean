import Restore4Core
import ExactMeans
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # The probability law for S = V² and the first-lobe identities at zero -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier.LobeFamily
open Lp.Layers Lp.FourierTail

variable {q x : ℝ}

/-- The H member, including its first zero. -/
theorem H_signs (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Icc 0 (rho q^2/2)) :
    0 < -iteratedDerivWithin 1 (H q) (Ici 0) x ∧
    0 < iteratedDerivWithin 2 (H q) (Ici 0) x := by
  obtain ⟨R,hR,-,hf,-⟩ := slope_first hq
  have hr := half_pos ((sq_nonneg _).trans_lt hR)
  have hp (z : ℝ) (hz : z ∈ Ico (0:ℝ) (R/2)) : 0 < D q z :=
    mul_pos two_pos (hf _ ⟨mul_nonneg zero_le_two hz.1,by linarith [hz.2]⟩)
  have hx' : x ∈ Ico 0 (R/2) := ⟨hx.1,by linarith [hx.2]⟩
  rw [show H q = familyJet q 0 from rfl,jet_iterated hq _ _ hx.1,jet_iterated hq _ _ hx.1]
  norm_num
  exact ⟨jet_strict hq hr hp 0 hx',jet_strict hq hr hp 1 hx'⟩

theorem law_mean (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    (∫ v, v^2 ∂law q) = 1-theta q := by
  rw [expectation hq,mul_assoc,Scale.scale_second hq]
  ring

private theorem D_slope (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) :
    HasDerivWithinAt (D q) (-(4*slopeMean q (2*x))) (Ici 0) x := by
  have hf := profileSlope_cont hq
  have hg := slopeMean_cont hq
  refine within_right (g := fun u => -(4*slopeMean q (2*u))) (by unfold D; fun_prop)
    (by fun_prop) ?_ hx
  intro t ht
  have hd := (profileSlope_deriv hq (mul_pos two_pos ht)).comp t (h := fun u => 2*u)
    ((hasDerivAt_id' t).const_mul 2)
  apply (hd.const_mul 2).congr_deriv
  dsimp only
  ring

theorem D_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) :
    HasDerivWithinAt (D q) (-(∫ v, v^2 * D q (v^2*x) ∂law q)) (Ici 0) x := by
  have he : (∫ v, v^2 * D q (v^2*x) ∂law q) = 4*slopeMean q (2*x) := by
    rw [expectation hq,slopeMean]
    simp_rw [D,slopeTerm,show ∀ v : ℝ, v^2*(2*x) = 2*(v^2*x) from fun _ => by ring,
      show ∀ v z : ℝ, v^2*(2*z) = 2*(v^2*z) from fun _ _ => by ring,integral_const_mul]
    ring
  rw [he]
  exact D_slope hq hx

theorem D_zero (hq : q ∈ Ioo (0:ℝ) (1/2)) : D q 0 = 1 := by
  rw [D,mul_zero,profileSlope_zero hq]
  norm_num

/-- The three identities defining μ at the origin. -/
theorem origin_moment (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    (∫ v, v^2 ∂law q) = -derivWithin (D q) (Ici 0) 0 ∧
    -derivWithin (D q) (Ici 0) 0 = (∫ z, z^4 * standard q z) / 3 ∧
    (∫ z, z^4 * standard q z) / 3 = 1-theta q := by
  rw [(D_deriv hq le_rfl).derivWithin (uniqueDiffOn_Ici (0:ℝ) 0 left_mem_Ici)]
  simp only [mul_zero,D_zero hq,mul_one,neg_neg,law_mean hq,theta_moment hq.1,sub_sub_cancel,
    and_self]



/-- For the normalized D(y/μ), the slope at the origin of the logarithmic
derivative is exactly 1 − E S_{5/2}. -/
theorem F5_origin (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivWithinAt (fun x => -derivWithin (F5 q) (Ici 0) x / F5 q x)
      (1 - weighted5 q id) (Ici 0) 0 ∧ 0 < 1 - weighted5 q id := by
  have hm : FirstContact.scaling q 1 = 1-theta q := by
    simpa only [FirstContact.scaling,pow_one] using law_mean hq
  have hp : 0 < familyJet q 1 0 := by rw [jet_one hq,D_zero hq];norm_num
  have hd := FirstContact.scaled_origin hq hp
  have hpos := FirstContact.scale_loss hq 1
  simp only [pow_one,hm] at hd hpos
  refine ⟨?_,hpos⟩
  have h (x : ℝ) (hx : x ∈ Ici (0:ℝ)) :
      -derivWithin (F5 q) (Ici 0) x / F5 q x = FirstContact.scaledHazard q 1 x := by
    rw [(F5_first hq hx).derivWithin (uniqueDiffOn_Ici _ _ hx),
      FirstContact.scaledHazard,FirstContact.h,hm,jet_one hq,F5]
    ring
  exact hd.congr h (h 0 left_mem_Ici)


/-- Densities with respect to ds, in the manuscript coordinate s = V₀². -/
theorem law_density (hq : q ∈ Ioo (0:ℝ) (1/2)) {G : ℝ → ℝ} (hg : Measurable G) :
    (∫ v, G (v^2) ∂law q) =
      (2*intensity q * (1/(2*q))) *
      ∫ s in Ioo (0:ℝ) 1, s^((3:ℝ)/2-1) * omegaS q s * G s := by
  have h := scaled_density hq 0 hg
  simp only [pow_zero,one_mul,Nat.cast_zero,add_zero] at h
  rw [expectation hq,h]
  simp only [mul_assoc]

theorem weighted5_density (hq : q ∈ Ioo (0:ℝ) (1/2)) {G : ℝ → ℝ} (hg : Measurable G) :
    weighted5 q G =
      (2*intensity q * (1/(2*q))/(1-theta q)) *
      ∫ s in Ioo (0:ℝ) 1, s^((5:ℝ)/2-1) * omegaS q s * G s := by
  have h := scaled_density hq 1 hg
  simp only [pow_one,Nat.cast_one,show (3:ℝ)/2+1=5/2 by norm_num] at h
  rw [weighted5,expectation hq]
  simp only [div_mul_eq_mul_div,integral_div,h]
  ring

theorem F5_zero (hq : q ∈ Ioo (0:ℝ) (1/2)) : F5 q 0 = 1 := by
  rw [F5,zero_div,D_zero hq]

theorem weighted5_expectation (hq : q ∈ Ioo (0:ℝ) (1/2)) {G : ℝ → ℝ} (hg : Measurable G) :
    weighted5 q G = (∫ v, v^2 * G (v^2) ∂law q)/(1-theta q) := by
  have ht := law_density hq (G:=fun s => s * G s) (measurable_id.mul hg)
  have he : (∫ s in Ioo (0:ℝ) 1, s^((3:ℝ)/2-1) * omegaS q s * (s * G s)) =
      ∫ s in Ioo (0:ℝ) 1, s^((5:ℝ)/2-1) * omegaS q s * G s := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only
    rw [show (5:ℝ)/2-1 = 3/2-1+1 by norm_num,Real.rpow_add hs.1,Real.rpow_one]
    ring
  rw [weighted5_density hq hg,ht,he]
  ring

theorem weighted5_one (hq : q ∈ Ioo (0:ℝ) (1/2)) : weighted5 q (fun _ => 1) = 1 := by
  have hm : 0 < 1-theta q := by linarith [(theta_range hq).2]
  rw [weighted5_expectation hq (measurable_const)]
  simp only [mul_one]
  obtain ⟨h₁,h₂,h₃⟩ := origin_moment hq
  rw [h₁,h₂,h₃,div_self hm.ne']

theorem slopeNext_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Continuous (slopeNext q) := by
  have hc := slopeMean_cont hq
  haveI := scale_finite hq
  unfold slopeNext
  apply continuous_const.mul
  refine continuous_of_dominated (fun x => by fun_prop) ?_
    (integrable_const (1/2:ℝ)) (Eventually.of_forall fun v => by fun_prop)
  intro x
  filter_upwards [mix_range (q_domain hq)] with v hv
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ v^4)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hv.1.le hv.2.le)).trans
    (slopeMean_bound hq _)

theorem mean_origin (hq : q ∈ Ioo (0:ℝ) (1/2)) : slopeMean q 0 = (1-theta q)/4 := by
  have hm : 0 < 1-theta q := by linarith [(theta_range hq).2]
  have h₀ := F5_zero hq
  have hd := family5_ode hq (x:=0) le_rfl
  simp only [mul_zero,h₀,weighted5_one hq] at hd
  have ht := (D_slope hq (div_nonneg (le_refl (0:ℝ)) hm.le)).comp 0
    (h:=fun t => t/(1-theta q)) ((hasDerivAt_id' 0).div_const (1-theta q)).hasDerivWithinAt
    (fun _ hu => div_nonneg hu hm.le)
  have he := (ht.derivWithin (uniqueDiffOn_Ici (0:ℝ) 0 left_mem_Ici)).symm.trans
    (hd.derivWithin (uniqueDiffOn_Ici (0:ℝ) 0 left_mem_Ici))
  rw [zero_div,mul_zero] at he
  field_simp at he
  linarith

theorem next_origin (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    slopeNext q 0 = (1-eta q)*(1-theta q)^2/8 := by
  have hι := Scale.scale_second hq
  have hm := mix_power_pos hq 2
  have h : intensity q * (∫ v, v^4 ∂mix (1/q)) = (1-eta q)*(1-theta q)/2 := by
    rw [eta_moments hq,sub_sub_cancel,mul_div_assoc,← hι]
    field_simp
  simp only [slopeNext,mul_zero,mean_origin hq,integral_mul_const,← mul_assoc,h]
  ring

theorem hazard_origin (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivWithinAt (hazard q) (theta q * (hazard q 0)^2) (Ici 0) 0 ∧
    HasDerivWithinAt (slopeRate q) (eta q * (slopeRate q 0)^2) (Ici 0) 0 := by
  have h₁ := within_right (profile_cont hq.1) (profileSlope_cont hq).neg
    (fun _ ht => profile_deriv hq ht) le_rfl
  have h₂ := within_right (profileSlope_cont hq) (slopeMean_cont hq).neg
    (fun _ ht => profileSlope_deriv hq ht) le_rfl
  have h₃ := within_right (slopeMean_cont hq) (slopeNext_cont hq).neg
    (fun _ ht => slopeMean_deriv hq ht) le_rfl
  constructor
  · apply (h₂.div h₁ (by rw [profile_zero hq.1]; norm_num)).congr_deriv
    simp only [hazard,profile_zero hq.1,mean_origin hq,profileSlope_zero hq]
    ring
  apply (h₃.div h₂ (by rw [profileSlope_zero hq]; norm_num)).congr_deriv
  simp only [slopeRate,next_origin hq,mean_origin hq,profileSlope_zero hq]
  ring

end Lp.Arc.Fourier.LobeFamily
end

#print axioms Lp.Arc.Fourier.LobeFamily.H_signs
#print axioms Lp.Arc.Fourier.LobeFamily.F5_origin
#print axioms Lp.Arc.Fourier.LobeFamily.probability
#print axioms Lp.Arc.Fourier.LobeFamily.H_deriv
#print axioms Lp.Arc.Fourier.LobeFamily.D_deriv
#print axioms Lp.Arc.Fourier.LobeFamily.hazard_origin

