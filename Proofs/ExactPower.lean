import RadialBeta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
noncomputable section
open Real Set MeasureTheory Filter
namespace Lp
namespace Overlap
def J (p : ℝ) := Real.Gamma (1+1/p)

end Overlap
namespace Layers
def c (p : ℝ) := (2 * Overlap.J p)⁻¹
def f (p a x : ℝ) := c p / a * exp (-|x/a|^p)

end Layers
namespace Mixing
theorem abs_power_gamma_pos {p : ℝ} (hp₀ : 0 < p) (F : ℝ → ℝ) :
    (∫ x, Layers.f p 1 x * F (|x|^p)) = gammaAvg (1/p) F := by
  have hq : 0 < 1/p := by positivity
  have hg := Gamma_pos_of_pos hq
  simp only [Layers.f,Layers.c,div_one,Overlap.J,add_comm (1:ℝ) (1/p),Gamma_add_one hq.ne']
  rw [integral_comp_abs (f := fun x => (2*(1/p * Gamma (1/p)))⁻¹ * exp (-(x^p)) * F (x^p)),
    gammaAvg,← integral_comp_rpow_Ioi_of_pos (g := fun t => gammaWeight (1/p) t * F t) hp₀,
    ← integral_div,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have h : 0 < r := hr
  rw [smul_eq_mul,gammaWeight,← Real.rpow_mul h.le,
    show p*(1/p-1) = -(p-1) by field_simp;ring,Real.rpow_neg h.le]
  have hpow := Real.rpow_pos_of_pos h (p-1)
  field_simp


theorem density_moment {q s : ℝ} (hq : 0 < q) (hs : -1 < s) :
    (∫ x, Layers.f (1/q) 1 x * |x|^s) = Gamma ((s+1)*q) / Gamma q := by
  have hs' : 0 < (s+1)*q := mul_pos (by linarith) hq
  have ht := abs_power_gamma_pos (one_div_pos.mpr hq) (fun y => y^(q*s))
  simp only [← Real.rpow_mul (abs_nonneg _),← mul_assoc,one_div_mul_cancel hq.ne',
    one_mul,one_div_one_div,gammaAvg] at ht
  rw [ht]
  congr 1
  rw [Gamma_eq_integral hs']
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  rw [gammaWeight,mul_assoc,← Real.rpow_add hx',show q-1+q*s = (s+1)*q-1 by ring]

theorem raw_moment {q s : ℝ} (hq : 0 < q) (hs : -1 < s) :
    (∫ x : ℝ, |x|^s * exp (-|x|^(1/q))) = 2 * (q * Gamma ((s+1)*q)) := by
  have ht := density_moment hq hs
  simp only [Layers.f,Layers.c,div_one,Overlap.J,one_div_one_div,
    add_comm (1:ℝ) q,Gamma_add_one hq.ne',mul_assoc] at ht
  rw [integral_const_mul] at ht
  have hg := Gamma_pos_of_pos hq
  simp_rw [mul_comm (|_| ^ s)]
  field_simp at ht
  rw [mul_comm (s+1) q,← mul_assoc]
  exact ht
end Mixing
end Lp
end