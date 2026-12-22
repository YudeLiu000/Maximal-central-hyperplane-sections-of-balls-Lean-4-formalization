import SpatialDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
## Beta mixing of the spatial derivative

For q = 1/p use w > 0 and v = (1+w)^(-q), so 0 < v < 1.
The unnormalized density of w is w^(-2q) (1+w)^(-(1+q)).
Cancellation with the spatial derivative reduces its mixture to one
Euler integral. No assumption about three-dimensional random vectors is used.
-/
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Lp.Layers

def shrink (q w : ℝ) := (1+w)^(-q)
def weight (q w : ℝ) := w^(-2*q) * (1+w)^(-(1+q))
def coeff (p : ℝ) := p * Gamma (1-2*(1/p))
def mix (p : ℝ) := (Curv.posVol.withDensity
  (fun w => ENNReal.ofReal (weight (1/p) w))).map (shrink (1/p))

variable {p q a x w : ℝ}

theorem shrink_range (hq : 0 < q) (hw : 0 < w) : shrink q w ∈ Ioo (0:ℝ) 1 := by
  unfold shrink
  exact ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)⟩

theorem weight_pos (q : ℝ) (hw : 0 < w) : 0 < weight q w := by
  unfold weight
  positivity

theorem coeff_pos (hp : 2 < p) : 0 < coeff p := by
  have hq := (Overlap.reciprocal hp).2
  exact mul_pos (by linarith) (Real.Gamma_pos_of_pos (by linarith))

theorem d_scaled (_hp : 2 < p) (ha : 0 < a) (hx : 0 < x) :
    d p a x = c p / a^2 * p * (x/a)^(p-1) * exp (-(x/a)^p) := by
  have ht := div_pos hx ha
  rw [d, Curv.D, abs_of_pos ht, show (x/a)^(p-1) = (x/a)^(p-2) * (x/a) by
    rw [← Real.rpow_add_one ht.ne', show p-2+1 = p-1 by ring]]
  ring

theorem cancellation (hp : 2 < p) (ha : 0 < a) (hx : 0 < x) (hw : 0 < w) :
    weight (1/p) w * d p (a * shrink (1/p) w) x =
      (c p / a^2 * p * (x/a)^(p-1) * exp (-(x/a)^p)) *
        (w^(-2*(1/p)) * exp (-((x/a)^p)*w)) := by
  have hp₀ : 0 < p := by linarith
  have ht := div_pos hx ha
  have hu : 0 < 1+w := by positivity
  have hv := (shrink_range (one_div_pos.mpr hp₀) hw).1
  have h₁ : (shrink (1/p) w)^p = (1+w)⁻¹ := by
    rw [shrink, ← Real.rpow_mul hu.le, neg_mul, one_div_mul_cancel hp₀.ne', Real.rpow_neg_one]
  have h₂ : (1+w)^(-(1+1/p)) = (shrink (1/p) w)^2 * (shrink (1/p) w)^(p-1) := by
    rw [← Real.rpow_two, ← Real.rpow_add hv, shrink, ← Real.rpow_mul hu.le]
    congr 1
    field_simp
    ring
  have he : -((x/a)^p / (1+w)⁻¹) = -((x/a)^p) + -((x/a)^p)*w := by
    rw [div_inv_eq_mul]
    ring
  rw [weight, d_scaled hp (mul_pos ha hv) hx, show x/(a * shrink (1/p) w) = x/a/shrink (1/p) w by ring,
    Real.div_rpow ht.le hv.le, Real.div_rpow ht.le hv.le, h₁, h₂, he, Real.exp_add, mul_pow]
  field_simp

theorem gamma_width (hp : 2 < p) (ha : 0 < a) (hx : 0 < x) :
    Integrable (fun w => weight (1/p) w * d p (a * shrink (1/p) w) x) Curv.posVol ∧
    (∫ w, weight (1/p) w * d p (a * shrink (1/p) w) x ∂Curv.posVol) =
      coeff p * x / a^2 * f p a x := by
  have hp₀ : 0 < p := by linarith
  have hq := Overlap.reciprocal hp
  have hr : -1 < -2*(1/p) := by linarith [hq.2]
  have ht := div_pos hx ha
  have hu := Real.rpow_pos_of_pos ht p
  let A := c p / a^2 * p * (x/a)^(p-1) * exp (-(x/a)^p)
  have he : (fun w => weight (1/p) w * d p (a * shrink (1/p) w) x)
      =ᵐ[Curv.posVol] (fun w => A * Curv.wt 1 ((x/a)^p) (-2*(1/p)) w) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with w hw
    rw [cancellation hp ha hx hw, Curv.wt, Real.rpow_one]
  refine ⟨((Curv.wt_int one_pos hu hr).const_mul A).congr he.symm, ?_⟩
  have hpow : (x/a)^(p-1) * ((x/a)^p)^(-(-2*(1/p)+1)/1) = x/a := by
    rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht,
      show p-1+p*(-(-2*(1/p)+1)/1) = 1 by field_simp; ring, Real.rpow_one]
  rw [integral_congr_ae he, integral_const_mul, Curv.wt_integral one_pos hu hr,
    f, abs_of_pos ht, coeff]
  rw [show (-2*(1/p)+1)/1 = 1-2*(1/p) by ring]
  unfold A
  calc
    _ = (x/a)^(p-1) * ((x/a)^p)^(-(-2*(1/p)+1)/1) *
        (c p / a^2 * p * exp (-(x/a)^p) * Gamma (1-2*(1/p))) := by ring
    _ = _ := by rw [hpow]; ring

theorem mix_range (hp : 2 < p) : ∀ᵐ v ∂mix p, v ∈ Ioo (0:ℝ) 1 := by
  have hs : Measurable (shrink (1/p)) := by unfold shrink; fun_prop
  rw [mix, ae_map_iff (p := fun v => v ∈ Ioo (0:ℝ) 1) hs.aemeasurable measurableSet_Ioo]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  exact shrink_range (Overlap.reciprocal hp).1 hw

theorem mix_mass (hp : 2 < p) : 0 < mix p (Ioo (0:ℝ) 1) := by
  have hs : Measurable (shrink (1/p)) := by unfold shrink; fun_prop
  have hm : Measurable (fun w => ENNReal.ofReal (weight (1/p) w)) := by unfold weight; fun_prop
  rw [mix, Measure.map_apply hs measurableSet_Ioo, withDensity_apply _ (hs measurableSet_Ioo),
    lintegral_pos_iff_support hm, Measure.restrict_apply (measurableSet_support hm),
    Curv.posVol, Measure.restrict_apply ((measurableSet_support hm).inter (hs measurableSet_Ioo))]
  refine (isOpen_Ioi.measure_pos volume (show (Ioi (0:ℝ)).Nonempty from nonempty_Ioi)).trans_le
    (measure_mono ?_)
  intro w hw
  exact ⟨⟨(ENNReal.ofReal_pos.mpr (weight_pos _ hw)).ne',
    shrink_range (Overlap.reciprocal hp).1 hw⟩, hw⟩

theorem mix_integral (p : ℝ) {G : ℝ → ℝ} (hG : Measurable G) :
    (∫ v, G v ∂mix p) = ∫ w, weight (1/p) w * G (shrink (1/p) w) ∂Curv.posVol := by
  have hs : Measurable (shrink (1/p)) := by unfold shrink; fun_prop
  have hm : Measurable (fun w => ENNReal.ofReal (weight (1/p) w)) := by unfold weight; fun_prop
  rw [mix, integral_map hs.aemeasurable hG.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  rw [ENNReal.toReal_ofReal (weight_pos _ hw).le, smul_eq_mul]

theorem mix_int_iff (p : ℝ) {G : ℝ → ℝ} (hG : Measurable G) :
    Integrable G (mix p) ↔
      Integrable (fun w => weight (1/p) w * G (shrink (1/p) w)) Curv.posVol := by
  have hs : Measurable (shrink (1/p)) := by unfold shrink; fun_prop
  have hm : Measurable (fun w => ENNReal.ofReal (weight (1/p) w)) := by unfold weight; fun_prop
  rw [mix, integrable_map_measure hG.aestronglyMeasurable hs.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  rw [ENNReal.toReal_ofReal (weight_pos _ hw).le, smul_eq_mul, Function.comp_apply]

theorem mix_d_pos (hp : 2 < p) (ha : 0 < a) (hx : 0 < x) :
    Integrable (fun v => d p (a*v) x) (mix p) ∧
    (∫ v, d p (a*v) x ∂mix p) = coeff p * x / a^2 * f p a x := by
  have hm : Measurable (fun v => d p (a*v) x) := by unfold d Curv.D; fun_prop
  rw [mix_int_iff p hm, mix_integral p hm]
  exact gamma_width hp ha hx

theorem mix_d (hp : 2 < p) (ha : 0 < a) (x : ℝ) :
    Integrable (fun v => d p (a*v) x) (mix p) ∧
    (∫ v, d p (a*v) x ∂mix p) = coeff p * x / a^2 * f p a x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · have h := mix_d_pos hp ha (neg_pos.mpr hx)
    simp_rw [d_odd, f_even] at h
    refine ⟨by apply integrable_neg_iff.mp; exact h.1, ?_⟩
    have he := h.2
    rw [integral_neg, mul_neg, neg_div, neg_mul, neg_inj] at he
    exact he
  · subst x
    simp [d, Curv.D]
  exact mix_d_pos hp ha hx

theorem mix_abs_d (hp : 2 < p) (ha : 0 < a) (x : ℝ) :
    (∫ v, ‖d p (a*v) x‖ ∂mix p) = coeff p * |x| / a^2 * f p a x := by
  have hf : f p a |x| = f p a x := by
    rcases le_total x 0 with hx|hx
    · rw [abs_of_nonpos hx, f_even]
    rw [abs_of_nonneg hx]
  rw [← hf, ← (mix_d hp ha |x|).2]
  apply integral_congr_ae
  filter_upwards [mix_range hp] with v hv
  rw [Real.norm_eq_abs, d_abs hp (mul_pos ha hv.1)]

end Lp.Layers
end
#print axioms Lp.Layers.mix_d
