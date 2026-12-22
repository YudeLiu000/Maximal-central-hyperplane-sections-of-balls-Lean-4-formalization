import OffsetKernel

/-! The density at the origin reconstructed from the second derivative
of the first marginal. The analytic kernel K is 2π times this density. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {p a b M B : ℝ}

def pairMarginal (p : ℝ) (ν : Measure ℝ) (a b x : ℝ) :=
  ∫ y, f p a y * offset ν (f p b) (x-y)

def originDensity (p : ℝ) (ν : Measure ℝ) (a b : ℝ) :=
  -deriv (deriv (pairMarginal p ν a b)) 0 / (2*Real.pi)

theorem offset_int (ν : Measure ℝ) [IsProbabilityMeasure ν] {H : ℝ → ℝ}
    (hc : Continuous H) (hi : Integrable H) : Integrable (offset ν H) := by
  have hF : Integrable (fun z : ℝ × ℝ => H (z.1+z.2)) (volume.prod ν) := by
    refine (integrable_prod_iff' (by fun_prop : AEStronglyMeasurable
      (fun z : ℝ × ℝ => H (z.1+z.2)) (volume.prod ν))).mpr ⟨?_,?_⟩
    · exact Eventually.of_forall fun z => hi.comp_add_right z
    simp_rw [integral_add_right_eq_self (fun x => ‖H x‖)]
    exact integrable_const _
  exact hF.integral_prod_left

theorem conv_deriv {F H H' : ℝ → ℝ}
    (hi : Integrable F) (hc : Continuous H) (hc' : Continuous H')
    (hb : ∀ y, ‖H y‖ ≤ B) (hb' : ∀ y, ‖H' y‖ ≤ M)
    (hd : ∀ x, HasDerivAt H (-H' x) x) (x : ℝ) :
    HasDerivAt (fun x => ∫ y, F y * H (x-y)) (-(∫ y, F y * H' (x-y))) x := by
  let g := fun x y => F y * H (x-y)
  let g' := fun x y => -(F y * H' (x-y))
  have hm (t : ℝ) : AEStronglyMeasurable (g t) volume :=
    hi.aestronglyMeasurable.mul
      (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hi' : Integrable (g x) :=
    (hi.norm.mul_const B).mono' (hm x) (Eventually.of_forall fun y => by
      rw [show g x y = F y * H (x-y) from rfl,norm_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
  have hm' : AEStronglyMeasurable (g' x) volume :=
    (hi.aestronglyMeasurable.mul
      (hc'.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).neg
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := g) (F' := g')
    one_pos (Eventually.of_forall hm) hi' hm' ?_ (hi.norm.mul_const M) ?_).2
  · filter_upwards with y
    intro t _
    rw [show g' t y = -(F y * H' (t-y)) from rfl,norm_neg,norm_mul]
    exact mul_le_mul_of_nonneg_left (hb' _) (norm_nonneg _)
  filter_upwards with y
  intro t _
  simpa only [g,g',Function.comp_def,mul_one,mul_neg] using
    ((hd (t-y)).comp t ((hasDerivAt_id' t).sub_const y)).const_mul (F y)

theorem pairMarginal_deriv (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) :
    deriv (pairMarginal p ν a b) =
      fun x => -(∫ y, offset ν (d p b) y * f p a (x-y)) := by
  funext x
  have he := conv_deriv (f_int hp ha) (offset_cont ν (f_cont hp b) (f_norm hp hb))
    (offset_cont ν (d_cont hp b) (d_norm hp b)) (offset_bound ν (f_norm hp hb))
    (offset_bound ν (d_norm hp b)) (offset_deriv ν hp hb) x
  unfold pairMarginal
  rw [he.deriv]
  congr 1
  rw [← integral_sub_left_eq_self _ volume x]
  apply integral_congr_ae
  filter_upwards with y
  rw [sub_sub_cancel,mul_comm]

theorem pairMarginal_second (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (deriv (pairMarginal p ν a b)) (-K p ν a b) 0 := by
  have he := conv_deriv (offset_int ν (d_cont hp b) (d_int hp hb)) (f_cont hp a)
    (d_cont hp a) (f_norm hp ha) (d_norm hp a) (f_deriv hp a) 0
  rw [pairMarginal_deriv hp ha hb]
  convert he.neg using 1
  rw [neg_neg,K,← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  rw [zero_sub,d_odd,mul_neg,mul_comm]

theorem originDensity_eq (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) :
    originDensity p ν a b = K p ν a b / (2*Real.pi) := by
  rw [originDensity,(pairMarginal_second hp ha hb).deriv,neg_neg]

end Lp.Layers
end
#print axioms Lp.Layers.originDensity_eq
