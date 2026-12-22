import FoldGamma
import ThreeRaw

/-! Beta averaging of the two genuine three-dimensional terms. -/
noncomputable section
open Set Real MeasureTheory Filter
namespace Lp.Overlap
open Curv
variable {t q : ℝ}

def common (q t : ℝ) (F : ℝ → ℝ) (u v : ℝ) :=
  exp (-u-v)*u^q*v^(1-q)*F (t*(u/v)^q)

theorem raw_to_U (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    Gamma (1+(1-2*q)) * (∫ u in Ioi (0:ℝ), ∫ v in Ioi (0:ℝ), rawN q t u v) =
      ∫ u in Ioi (0:ℝ), ∫ v in Ioi (0:ℝ), common q t (U q) u v := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(rawN_int hq ht).prod_right_ae,ae_restrict_mem measurableSet_Ioi] with u hi hu
  have hu' : 0 < u := hu
  let c := exp (-u) * u^q
  have hc : 0 < c := by unfold c; positivity
  let f := fun v : ℝ => exp (-v) * (v^q * N q (t*u^q/v^q))
  have he : rawN q t u =ᵐ[posVol] fun v => c * f v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    dsimp only [rawN,c,f]
    rw [sub_eq_add_neg (-u), Real.exp_add,Real.div_rpow hu'.le hv'.le,
      Real.mul_rpow hu'.le hv'.le,← mul_div_assoc]
    ring
  have hi' : Integrable f posVol := by
    have h₁ : Integrable (fun v => c*f v) posVol := hi.congr he
    simpa only [inv_mul_cancel_left₀ hc.ne'] using h₁.const_mul c⁻¹
  rw [integral_congr_ae he,integral_const_mul,mul_left_comm,fold_U hq.1 hq.2 _ hi',
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  dsimp only [common,c]
  rw [sub_eq_add_neg (-u), Real.exp_add,Real.div_rpow hu'.le (le_of_lt hv),← mul_div_assoc]
  ring

theorem raw_to_V (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    Gamma (1+(1-2*q)) * (∫ u in Ioi (0:ℝ), ∫ v in Ioi (0:ℝ), rawM q t u v) =
      ∫ v in Ioi (0:ℝ), ∫ u in Ioi (0:ℝ), common q t (V q) u v := by
  rw [integral_integral_swap (rawM_int hq ht),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(rawM_int hq ht).prod_left_ae,ae_restrict_mem measurableSet_Ioi] with v hi hv
  have hv' : 0 < v := hv
  let c := exp (-v) * v^(1-q)
  have hc : 0 < c := by unfold c; positivity
  let f := fun u : ℝ => exp (-u) * (2*q*u^(3*q-1) * M q (t/v^q*u^q))
  have he : (fun u => rawM q t u v) =ᵐ[posVol] fun u => c * f u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    dsimp only [rawM,c,f]
    rw [sub_eq_add_neg (-u), Real.exp_add,Real.div_rpow hu'.le hv'.le,
      div_mul_eq_mul_div,← mul_div_assoc]
    ring
  have hi' : Integrable f posVol := by
    have h₁ : Integrable (fun u => c*f u) posVol := hi.congr he
    simpa only [inv_mul_cancel_left₀ hc.ne'] using h₁.const_mul c⁻¹
  rw [integral_congr_ae he,integral_const_mul,mul_left_comm,fold_V hq.2 _ hi',
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  dsimp only [common,c]
  rw [sub_eq_add_neg (-u), Real.exp_add,Real.div_rpow (le_of_lt hu) hv'.le,div_mul_eq_mul_div,
    ← mul_div_assoc]
  ring

end Lp.Overlap
end
#print axioms Lp.Overlap.raw_to_U
#print axioms Lp.Overlap.raw_to_V
