import Exact3Split
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Space
open Layers Mixing
variable {p a b q C : ℝ} {G : E 3 → ℝ}

abbrev radialLaw := Arc.Fourier.LobeFamily.law

theorem law_beta (hq : q ∈ Ioo (0:ℝ) (1/2)) {T : ℝ → ℝ} (hc : Continuous T) :
    (∫ v, T v ∂radialLaw q) = betaAvg (3*q) (1-2*q) (fun u => T (u^q)) := by
  letI := Arc.Fourier.LobeFamily.probability hq
  have ha : 0 < 3*q := by linarith [hq.1]
  have hb : 0 < 1-2*q := by linarith [hq.2]
  have h₁ : (∫ _v, (1:ℝ) ∂radialLaw q) = 1 := by simp [radialLaw]
  rw [radialLaw,Arc.Fourier.LobeFamily.expectation hq, Arc.Fourier.beta_subst hq measurable_const] at h₁
  have h₂ := betaAvg_one ha hb
  unfold betaAvg at h₂
  have hpos := div_pos (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hb))
    (Gamma_pos_of_pos (add_pos ha hb))
  have h₃ : 2*Arc.Fourier.intensity q = Gamma (3*q+(1-2*q))/(Gamma (3*q)*Gamma (1-2*q)) := by
    apply mul_right_cancel₀ hpos.ne'
    rw [← Arc.Fourier.beta_raw ha hb]
    simp only [mul_one] at h₁ h₂
    exact h₁.trans h₂.symm
  rw [radialLaw,Arc.Fourier.LobeFamily.expectation hq,Arc.Fourier.beta_subst hq hc.measurable,h₃]
  rfl

theorem scaled_origin (hp : 2 < p) (ha : 0 < a) (hv : 0 < b) (hG : Valid G) :
    convolve (vector p (a*b)) G 0 =
    ∫ z, vector p 1 z * kernel G ((a*(‖z‖*b))^2) := by
  have hu := mul_pos ha hv
  have he (z : E 3) : vector p 1 z * kernel G ((a*(‖z‖*b))^2) =
      (a*b)^3 * (vector p (a*b) ((a*b) • z) * G (0-((a*b) • z))) := by
    rw [← mul_assoc ((a*b)^3),vector_scale hp hu,radial_kernel hG.rad,zero_sub,norm_neg,
      norm_smul, Real.norm_of_nonneg hu.le,show a*b*‖z‖ = a*(‖z‖*b) by ring]
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
    (fun x => vector p (a*b) x * G (0-x)) (a*b) (hR := hu.le),
    smul_eq_mul,show Module.finrank ℝ (E 3) = 3 by simp [E],
    mul_inv_cancel_left₀ (pow_ne_zero _ hu.ne')]
  rfl

theorem square_test (hq : q ∈ Ioo (0:ℝ) (1/2)) (T : ℝ → ℝ) (he : ∀ x, T |x| = T x) :
    (∫ x, x^2 * f (1/q) 1 x * T x) =
    (sigma q)^2 * ((1/q) / Gamma (3*q) * ∫ r in Ioi (0:ℝ), r^2 * exp (-(r^(1/q))) * T r) := by
  have hx (x : ℝ) : x^2 * f (1/q) 1 x * T x =
      c (1/q) * (|x|^2 * exp (-(|x|^(1/q))) * T |x|) := by
    rw [he,f,div_one,div_one,sq_abs]
    ring
  simp_rw [hx]
  rw [integral_const_mul,integral_comp_abs (f := fun r => r^2 * exp (-(r^(1/q))) * T r)]
  have hq' := hq.1
  have h₀ := Gamma_pos_of_pos hq'
  have h₁ := Gamma_pos_of_pos (show 0 < 3*q by positivity)
  rw [c,Overlap.J,one_div_one_div,add_comm 1 q,Gamma_add_one hq'.ne',sigma,
    Real.sq_sqrt (div_pos h₁ h₀).le]
  field_simp

/-- The size-biased marginal of X is the radius of V₀ X in three dimensions. -/
theorem radius_average (hq : q ∈ Ioo (0:ℝ) (1/2)) (ha : 0 < a)
    (hG : Valid G) (hb : ∀ z, ‖G z‖ ≤ C) :
    Integrable (fun v => convolve (vector (1/q) (a*v)) G 0) (radialLaw q) ∧
    (∫ x, x^2 * f (1/q) 1 x * kernel G ((a*x)^2)) =
      (sigma q)^2 * ∫ v, convolve (vector (1/q) (a*v)) G 0 ∂radialLaw q := by
  let T := fun x : ℝ => kernel G ((a*x)^2)
  have he (x : ℝ) : T |x| = T x := by simp [T,mul_pow]
  have hc : Continuous T := (kernel_cont hG.cont).comp (by fun_prop : Continuous (fun x : ℝ => (a*x)^2))
  have ht : ∀ x, ‖T x‖ ≤ C := fun _ => hb _
  have hqi := hq.1
  have hi : IntegrableOn (fun t => gammaWeight (3*q) t * T (t^q)) (Ioi 0) := by
    have h₀ := gamma_int (show 0 < 3*q by positivity)
    exact (h₀.norm.mul_const C).mono' (h₀.aestronglyMeasurable.mul
      (hc.comp (Real.continuous_rpow_const hqi.le)).aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ht _) (norm_nonneg _))
  let μ := radialLaw q
  letI : IsProbabilityMeasure μ := Arc.Fourier.LobeFamily.probability hq
  let W := vector (1/q) 1
  let U := fun (z : E 3) (v : ℝ) => W z * T (‖z‖*v)
  have hW := vector_valid (q_domain hq) one_pos
  have hcW : Continuous W := hW.cont
  have hi' : Integrable (Function.uncurry U) (volume.prod μ) := by
    have hU : Continuous (Function.uncurry U) := by unfold U; fun_prop
    apply (hW.integ.norm.mul_prod (integrable_const (μ := μ) C)).mono' hU.aestronglyMeasurable
    filter_upwards with z
    change ‖W z.1 * T (‖z.1‖*z.2)‖ ≤ ‖W z.1‖ * C
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ht _) (norm_nonneg _)
  have he' : (fun v => convolve (vector (1/q) (a*v)) G 0) =ᵐ[μ]
      (fun v => ∫ z, U z v) := by
    filter_upwards [Arc.Fourier.LobeFamily.law_range hq] with v hv
    exact scaled_origin (q_domain hq) ha hv.1 hG
  refine ⟨hi'.integral_prod_right.congr he'.symm,?_⟩
  rw [square_test hq T he,← radius_beta hq T hi,integral_congr_ae he',
    ← integral_integral_swap (f := U) hi']
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  unfold U
  rw [integral_const_mul]
  exact congrArg (W x * ·) (law_beta hq (T := fun v => T (‖x‖*v))
    (hc.comp (continuous_const.mul continuous_id))).symm

end Lp.Space
end
