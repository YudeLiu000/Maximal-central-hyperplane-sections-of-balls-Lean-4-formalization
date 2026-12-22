import SpaceBlocks
import RadialBeta

/-! Section 3. The law of the radius, proved against real test functions. -/
noncomputable section
open Set MeasureTheory Real
namespace Lp.Space
open Mixing
variable {p q : ℝ}

theorem polar_integral (g : ℝ → ℝ) :
    (∫ z : E 3, g ‖z‖) = 4*π * ∫ r in Ioi (0:ℝ), r^2*g r := by
  have h := integral_fun_norm_addHaar (volume : Measure (E 3)) g
  norm_num [Measure.real_def,show 0 ≤ π*4/3 by positivity,smul_eq_mul,nsmul_eq_mul] at h
  rw [h]
  ring

theorem radius_gamma (hp : 2 < p) (F : ℝ → ℝ) :
    (∫ z, vector p 1 z * F (‖z‖^p)) = gammaAvg (1+1/p) F := by
  have hp' : 0 < p := by linarith
  have hπ := Real.pi_pos
  have hj := Real.Gamma_pos_of_pos (show 0 < 1+1/p by positivity)
  simp_rw [vector_formula,div_one,one_pow,mul_one]
  rw [polar_integral (fun r => p/(4*π*Overlap.J p)*r^(p-2)*exp (-r^p)*F (r^p)),
    gammaAvg,← integral_comp_rpow_Ioi_of_pos (g := fun t => gammaWeight (1+1/p) t * F t) hp',← integral_div,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  have he : r^2 * r^(p-2) = r^p := by
    rw [← Real.rpow_two,← Real.rpow_add hr',show 2+(p-2) = p by ring]
  have hf : r^(p-1) * r = r^p := by
    rw [show r^(p-1) * r = r^(p-1) * r^(1:ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hr',sub_add_cancel]
  dsimp only
  rw [gammaWeight,smul_eq_mul,add_sub_cancel_left,← Real.rpow_mul hr'.le,
    mul_one_div_cancel hp'.ne',Real.rpow_one,Overlap.J]
  linear_combination (norm := (field_simp; ring)) (p * exp (-(r^p)) * F (r^p) / Gamma (1+1/p)) * (he-hf)

theorem radius_beta (hq : q ∈ Ioo (0:ℝ) (1/2))
    (F : ℝ → ℝ) (hi : IntegrableOn (fun t => gammaWeight (3*q) t * F (t^q)) (Ioi 0)) :
    (∫ x, vector (1/q) 1 x * betaAvg (3*q) (1-2*q) (fun u => F (‖x‖*u^q))) =
    (1/q) / Gamma (3*q) * ∫ r in Ioi (0:ℝ), r^2 * exp (-(r^(1/q))) * F r := by
  have h := radius_gamma (q_domain hq)
    (fun t => betaAvg (3*q) (1-2*q) (fun u => F ((t*u)^q)))
  rw [one_div_one_div,radial_beta hq F hi] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  unfold betaAvg
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) hu.1.le,
    ← Real.rpow_mul (norm_nonneg _),one_div_mul_cancel hq.1.ne',Real.rpow_one]

end Lp.Space
end
#print axioms Lp.Space.radius_gamma
#print axioms Lp.Space.radius_beta
