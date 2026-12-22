import ThreeDerivative
import CommonWeight
import RatioFubini
import RatioSub

/-! Integral representation of F' for the actual 3-dimensional section. -/
noncomputable section
open Set Real MeasureTheory Filter
namespace Lp.Overlap
open Curv
variable {t q p : ℝ}

theorem combine_terms (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    Gamma (1+(1-2*q)) * ((∫ u in Ioi (0:ℝ), ∫ v in Ioi (0:ℝ), rawN q t u v) -
      (∫ u in Ioi (0:ℝ), ∫ v in Ioi (0:ℝ), rawM q t u v)) =
      ∫ x in Ioi (0:ℝ), 2*x^q/(1+x)^3 * (U q (t*x^q) - V q (t*x^q)) := by
  let F := fun r => U q r - V q r
  have hc : ContinuousOn F (Ioi 0) :=
    (U_cont hq.1 hq.2).continuousOn.sub (V_cont_on hq)
  have hu := common_U hq ht
  have hv := common_V hq ht
  have he : Function.uncurry (common q t F) =
      Function.uncurry (common q t (U q)) - Function.uncurry (common q t (V q)) := by
    ext a
    simp only [Function.uncurry,common,F,Pi.sub_apply,mul_sub]
  have hi : Integrable (Function.uncurry (common q t F)) quad := he.symm ▸ (hu.sub hv)
  rw [mul_sub, raw_to_U hq ht, raw_to_V hq ht,← ratio_common (common_cont q ht hc) hi]
  refine (congrArg₂ (fun x y : ℝ => x-y) (integral_prod _ hu).symm
    (integral_prod_symm _ hv).symm).trans (?_ : _ = _)
  apply Eq.trans _ (integral_prod_symm _ hi)
  rw [he]
  exact (integral_sub hu hv).symm

theorem three_formula (hp : 2 < p) (ht : 0 < t) :
    deriv (Arc.normalized (fun s => sectionVol p (arc 3 s))) t =
      prefactor p t * Arc.weighted p (U (1/p)) (V (1/p)) 3 t := by
  have hq := reciprocal hp
  have hα : 0 < Gamma (1+(1-2*(1/p))) := Gamma_pos_of_pos (by linarith [hq.2])
  have hJ : 0 < J p := Gamma_pos_of_pos (by linarith [hq.1])
  have h0 := h_zero_pos (show 0 < p by linarith)
  have he := combine_terms hq ht
  rw [ratio_sub hp ht] at he
  rw [three_raw hp ht, (eq_div_iff hα.ne').mpr ((mul_comm _ _).trans he),
    prefactor,alpha,Real.rpow_sub ht, Real.rpow_one]
  field_simp

end Lp.Overlap
end
#print axioms Lp.Overlap.three_formula
