import FoldRaw

/-! The scale invariant variable in a quadrant integral. -/
noncomputable section
open Set MeasureTheory Real Filter
namespace Lp.Overlap
open Curv

theorem scale_Ioi (f : ℝ → ℝ) {v : ℝ} (hv : 0 < v) :
    (∫ x in Ioi (0:ℝ), v * f (v*x)) = ∫ u in Ioi (0:ℝ), f u := by
  rw [integral_const_mul, integral_comp_mul_left_Ioi f 0 hv,mul_zero,smul_eq_mul,
    mul_inv_cancel_left₀ hv.ne']

theorem change_scale (f : ℝ → ℝ → ℝ)
    (hc : ContinuousOn (Function.uncurry f) (Ioi 0 ×ˢ Ioi 0))
    (hi : Integrable (Function.uncurry f) quad) :
    (∫ v in Ioi (0:ℝ), ∫ u in Ioi (0:ℝ), f u v) =
      ∫ x in Ioi (0:ℝ), ∫ v in Ioi (0:ℝ), v * f (v*x) v := by
  let g := fun (x v : ℝ) => v*f (v*x) v
  have hm : AEStronglyMeasurable (Function.uncurry g) quad := by
    rw [quad,posVol,Measure.prod_restrict]
    apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Ioi.prod measurableSet_Ioi)
    apply continuous_snd.continuousOn.mul
    exact hc.comp (f := fun z : ℝ × ℝ => (z.2*z.1,z.2))
      (by fun_prop) (fun z hz => ⟨mul_pos (show 0 < z.2 from hz.2) (show 0 < z.1 from hz.1),hz.2⟩)
  have hg : Integrable (Function.uncurry g) quad := by
    apply (integrable_prod_iff' hm).mpr
    constructor
    · filter_upwards [hi.prod_left_ae, ae_restrict_mem measurableSet_Ioi] with v hv hv'
      have he := integrableOn_Ioi_comp_mul_left_iff (fun u => f u v) 0 (show 0 < v from hv')
      rw [mul_zero] at he
      exact (he.mpr hv).integrable.const_mul v
    apply hi.integral_norm_prod_right.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    simp only [Function.uncurry,g,norm_mul,Real.norm_of_nonneg hv'.le]
    exact (scale_Ioi (fun u => ‖f u v‖) hv').symm
  rw [integral_integral_swap (f := g) hg]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  exact (scale_Ioi (fun u => f u v) hv).symm

theorem exp_moment {x : ℝ} (hx : 0 < x) :
    (∫ v in Ioi (0:ℝ), wt 1 (1+x) 2 v) = 2 / (1+x)^3 := by
  rw [wt_integral one_pos (by positivity) (by norm_num)]
  norm_num [Real.rpow_neg (by positivity : 0 ≤ 1+x),Real.Gamma_nat_eq_factorial]
  ring

theorem ratio_common {F : ℝ → ℝ} {q t : ℝ}
    (hc : ContinuousOn (Function.uncurry (common q t F)) (Ioi 0 ×ˢ Ioi 0))
    (hi : Integrable (Function.uncurry (common q t F)) quad) :
    (∫ v in Ioi (0:ℝ), ∫ u in Ioi (0:ℝ), common q t F u v) =
      ∫ x in Ioi (0:ℝ), 2*x^q/(1+x)^3 * F (t*x^q) := by
  rw [change_scale _ hc hi]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  rw [mul_div_right_comm, ← exp_moment hx', ← integral_mul_const,← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hv' : 0 < v := hv
  rw [common,mul_div_cancel_left₀ _ hv'.ne',Real.mul_rpow hv'.le hx'.le,
    Real.rpow_sub hv',Real.rpow_one,wt,Real.rpow_one,show -(v*x)-v=-(1+x)*v by ring]
  norm_num
  field_simp

end Lp.Overlap
end
