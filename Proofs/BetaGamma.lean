import MaximalSections
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Gamma

/-! Section 2, beta-gamma substitution tested against a function of the
product. No informal use of independence is needed. -/
noncomputable section
open MeasureTheory Set Real
namespace Lp.Mixing

def gammaWeight (a x : ℝ) := Real.exp (-x) * x^(a-1)
def betaWeight (a b z : ℝ) := z^(a-1) * (1-z)^(b-1)

theorem gamma_int {a : ℝ} (ha : 0 < a) : IntegrableOn (gammaWeight a) (Ioi 0) := by
  by_contra hn
  exact (Real.Gamma_pos_of_pos ha).ne' ((Real.Gamma_eq_integral ha).trans (integral_undef hn))

theorem rescale (F : ℝ → ℝ) (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ y in (0:ℝ)..x, gammaWeight a y * F y * gammaWeight b (x-y)) =
    gammaWeight (a+b) x * ∫ z in Ioo (0:ℝ) 1, betaWeight a b z * F (x*z) := by
  let H (y : ℝ) := gammaWeight a y * F y * gammaWeight b (x-y)
  have hs : (∫ y in (0:ℝ)..x, H y) = ∫ z in (0:ℝ)..1, x * H (x*z) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left H hx.ne',
      mul_zero,mul_one,smul_eq_mul,mul_inv_cancel_left₀ hx.ne']
  rw [hs,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  unfold H gammaWeight betaWeight
  have he : Real.exp (-x) = Real.exp (-(x*z)) * Real.exp (-(x-x*z)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hx' : x^(a+b-1) = x*(x^(a-1)*x^(b-1)) := by
    rw [show a+b-1 = 1+((a-1)+(b-1)) by ring,Real.rpow_add hx,Real.rpow_one,Real.rpow_add hx]
  rw [he,hx',show x-x*z=x*(1-z) by ring,Real.mul_rpow hx.le hz.1.le,
    Real.mul_rpow hx.le (sub_nonneg.mpr hz.2.le)]
  ring

theorem beta_gamma (F : ℝ → ℝ) {a b : ℝ} (hb : 0 < b)
    (hi : IntegrableOn (fun y => gammaWeight a y * F y) (Ioi 0)) :
    (∫ y in Ioi (0:ℝ), gammaWeight a y * F y) * Gamma b =
      ∫ x in Ioi (0:ℝ), gammaWeight (a+b) x *
        ∫ z in Ioo (0:ℝ) 1, betaWeight a b z * F (x*z) := by
  have h := integral_posConvolution hi (gamma_int hb) (ContinuousLinearMap.mul ℝ ℝ)
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [Real.Gamma_eq_integral hb]
  exact h.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun x hx => rescale F a b hx)

end Lp.Mixing
end
#print axioms Lp.Mixing.beta_gamma
