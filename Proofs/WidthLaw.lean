import WidthMix

/-!
## From the scalar density to interval widths

The width law has mass f(0) and its upper tails give the original density.
The first signed moment identity remains valid against bounded measurable
functions and supplies absolute integrability for both orders of integration.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Lp.Layers
variable {p a x : ℝ}

theorem first_int (hp : 2 < p) (ha : 0 < a) :
    Integrable (fun x => |x| * f p a x) := by
  have hp₀ : 0 < p := by linarith
  have hi : Integrable (fun x : ℝ => x * exp (-x^p)) Curv.posVol := by
    convert Curv.wt_int hp₀ one_pos (by norm_num : (-1:ℝ) < 1) using 1
    ext1 x
    simp [Curv.wt]
  apply (((Diagonal.integrate_abs hi).comp_mul_right' (inv_ne_zero ha.ne')).const_mul (c p)).congr
  filter_upwards with x
  rw [f, div_eq_mul_inv x a]
  simp only [abs_mul, abs_inv, abs_of_pos ha]
  ring

theorem f_tail (hp : 2 < p) (ha : 0 < a) (x : ℝ) :
    (∫ r in Ioi x, d p a r) = f p a x := by
  have hd (r : ℝ) (_ : r ∈ Ioi x) : HasDerivAt (f p a) (-d p a r) r := f_deriv hp a r
  have h₁ : IntegrableOn (fun r => -d p a r) (Ioi x) := (d_int hp ha).neg.integrableOn
  have h₂ : IntegrableOn (f p a) (Ioi x) := (f_int hp ha).integrableOn
  have hz := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd h₁ h₂
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    (f_cont hp a).continuousAt.continuousWithinAt hd h₁ hz
  rw [integral_neg, zero_sub, neg_inj] at he
  exact he

theorem width_int_iff (hp : 2 < p) (ha : 0 < a) (G : ℝ → ℝ) :
    Integrable G (Width.law p a) ↔ Integrable (fun w => d p a w * G w) Curv.posVol := by
  have hm : Measurable (fun w => ENNReal.ofReal (Width.rho p a w)) := by unfold Width.rho; fun_prop
  rw [Width.law, integrable_withDensity_iff_integrable_smul' hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  have hw₀ : 0 < w := hw
  have hh : 0 ≤ Width.rho p a w := by
    rw [← d_width hp ha hw₀, d_power hp ha hw₀]
    have := c_pos hp
    have : 0 < p := by linarith
    positivity
  rw [ENNReal.toReal_ofReal hh, smul_eq_mul, d_width hp ha hw₀]

theorem width_integral (hp : 2 < p) (ha : 0 < a) (G : ℝ → ℝ) :
    (∫ w, G w ∂Width.law p a) = ∫ w, d p a w * G w ∂Curv.posVol := by
  have hm : Measurable (fun w => ENNReal.ofReal (Width.rho p a w)) := by unfold Width.rho; fun_prop
  rw [Width.law, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  have hw₀ : 0 < w := hw
  have hh : 0 ≤ Width.rho p a w := by
    rw [← d_width hp ha hw₀, d_power hp ha hw₀]
    have hc := c_pos hp
    have : 0 < p := by linarith
    positivity
  rw [ENNReal.toReal_ofReal hh, smul_eq_mul, d_width hp ha hw₀]

theorem width_finite (hp : 2 < p) (ha : 0 < a) : IsFiniteMeasure (Width.law p a) := by
  have hi : Integrable (fun _ => (1:ℝ)) (Width.law p a) := by
    rw [width_int_iff hp ha]
    simp only [mul_one]
    exact (d_int hp ha).integrableOn
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp hi

theorem width_tail (hp : 2 < p) (ha : 0 < a) (x : ℝ) :
    (∫ w, (Ioi |x|).indicator (fun _ => (1:ℝ)) w ∂Width.law p a) = f p a x := by
  rw [width_integral hp ha, Curv.posVol]
  have he : (fun w => d p a w * (Ioi |x|).indicator (fun _ => (1:ℝ)) w) =
      (Ioi |x|).indicator (d p a) := by
    ext1 w
    by_cases hw : w ∈ Ioi |x| <;> simp [hw]
  rw [he]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi (abs_nonneg x)), f_tail hp ha]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  rw [abs_of_nonpos hx, f_even]

theorem mix_bounded (hp : 2 < p) (ha : 0 < a)
    {B : ℝ → ℝ} (hm : Measurable B) {C : ℝ} (_hC : 0 ≤ C) (hb : ∀ y, ‖B y‖ ≤ C) :
    Integrable (fun v => ∫ y, d p (a*v) y * B y) (mix p) ∧
    (∫ v, (∫ y, d p (a*v) y * B y) ∂mix p) =
      coeff p / a^2 * ∫ y, y * f p a y * B y := by
  haveI : SFinite (mix p) := by unfold mix; infer_instance
  let F := fun (v y : ℝ) => d p (a*v) y * B y
  have hFm : Measurable (Function.uncurry F) := by
    apply Measurable.mul _ (hm.comp measurable_snd)
    exact (d_meas p).comp
      (by fun_prop : Measurable (fun z : ℝ × ℝ => (a*z.1,z.2)))
  have hi : Integrable (Function.uncurry F) ((mix p).prod volume) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    have hf := (first_int hp ha).const_mul (coeff p / a^2 * C)
    refine ⟨Eventually.of_forall (fun y => ((mix_d hp ha y).1.mul_const (B y))), ?_⟩
    apply hf.mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact hFm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    · simp only [Function.uncurry, F, norm_mul, integral_mul_const, mix_abs_d hp ha]
      have hc := coeff_pos hp
      have hy := f_pos hp ha y
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ coeff p * |y| / a^2),
        Real.norm_of_nonneg hy.le, norm_norm]
      refine (mul_le_mul_of_nonneg_left (hb y)
        (by positivity : 0 ≤ coeff p * |y| / a^2 * f p a y)).trans_eq ?_
      ring
  refine ⟨hi.integral_prod_left, ?_⟩
  change (∫ v, (∫ y, F v y) ∂mix p) = _
  rw [integral_integral_swap hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold F
  rw [integral_mul_const, (mix_d hp ha y).2]
  ring

end Lp.Layers
end
#print axioms Lp.Layers.width_tail
#print axioms Lp.Layers.mix_bounded
