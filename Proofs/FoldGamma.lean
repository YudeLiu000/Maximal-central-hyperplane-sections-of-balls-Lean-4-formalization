import Mathlib.Tactic.LinearCombination
import BetaGamma
import OverlapIntegrals

/-! Section 5. Split the exponential variable in each of the two terms. -/
noncomputable section
open Set MeasureTheory Real
namespace Lp.Overlap
open Mixing
variable {q : ℝ}

theorem fold_gamma {α : ℝ} (hα : 0 < α) (F : ℝ → ℝ)
    (hi : IntegrableOn (fun y => Real.exp (-y)*F y) (Ioi 0)) :
    Gamma (1+α) * (∫ y in Ioi (0:ℝ), Real.exp (-y)*F y) =
      ∫ x in Ioi (0:ℝ), Real.exp (-x)*x^α *
        (∫ z in Ioo (0:ℝ) 1, α * (1-z)^(α-1) * F (x*z)) := by
  have h : IntegrableOn (fun y => gammaWeight 1 y * F y) (Ioi 0) := by
    simpa [gammaWeight] using hi
  have he := beta_gamma F hα h
  rw [add_comm 1 α,Real.Gamma_add_one hα.ne']
  calc
    _ = α * ((∫ y in Ioi (0:ℝ), gammaWeight 1 y * F y) * Gamma α) := by
      simp only [gammaWeight,sub_self,Real.rpow_zero,mul_one]
      ring
    _ = _ := by
      rw [he,← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [gammaWeight,betaWeight,sub_self,Real.rpow_zero,one_mul,
        show 1+α-1=α by ring]
      rw [mul_left_comm,← integral_const_mul]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioo
      intro z _
      ring

theorem fold_U (_hq : 0 < q) (hq' : q < 1/2) (a : ℝ)
    (hi : IntegrableOn (fun y => Real.exp (-y)*(y^q * N q (a/y^q))) (Ioi 0)) :
    Gamma (1+(1-2*q)) * (∫ y in Ioi (0:ℝ), Real.exp (-y)*(y^q * N q (a/y^q))) =
      ∫ x in Ioi (0:ℝ), Real.exp (-x)*x^(1-q) * U q (a/x^q) := by
  rw [fold_gamma (show 0 < 1-2*q by linarith) _ hi]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  rw [U,← integral_const_mul,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  simp only [uTerm,weight,Real.mul_rpow hx'.le hz.1.le,
    show 1-2*q-1 = -2*q by ring,div_div]
  rw [show 1-q = 1-2*q+q by ring,Real.rpow_add hx']
  ring

theorem fold_V (hq' : q < 1/2) (a : ℝ)
    (hi : IntegrableOn (fun y => Real.exp (-y)*
      (2*q*y^(3*q-1) * M q (a*y^q))) (Ioi 0)) :
    Gamma (1+(1-2*q)) * (∫ y in Ioi (0:ℝ), Real.exp (-y)*
      (2*q*y^(3*q-1) * M q (a*y^q))) =
      ∫ x in Ioi (0:ℝ), Real.exp (-x)*x^q * V q (a*x^q) := by
  rw [fold_gamma (show 0 < 1-2*q by linarith) _ hi]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  rw [V,← integral_const_mul,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  simp only [vTerm,weight,Real.mul_rpow hx'.le hz.1.le,
    show 1-2*q-1 = -2*q by ring,mul_assoc]
  have he : x^(1-2*q)*x^(3*q-1)=x^q := by
    rw [← Real.rpow_add hx',show 1-2*q+(3*q-1)=q by ring]
  linear_combination Real.exp (-x)*(2*q)*((1-2*q)*((1-z)^(-2*q))) *
    z^(3*q-1) * M q (a*(x^q*z^q)) * he

end Lp.Overlap
end
