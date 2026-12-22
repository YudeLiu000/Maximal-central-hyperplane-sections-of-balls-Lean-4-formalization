import MaximalSections
import Mathlib.MeasureTheory.Integral.Gamma

/-!
## Exponential integrals of nonnegative homogeneous functions

Integrate the identity exp(-u) = ∫_{r ≥ u} exp(-r) dr by Tonelli.
The homogeneity of u determines the measure of every positive sublevel.
-/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace Lp.Density

variable {n : ℕ} {q : ℝ} {u : E n → ℝ}

theorem level_scale (hq : 0 < q)
    (hs : ∀ (r : ℝ), 0 < r → ∀ x, u (r • x) = r ^ (1/q) * u x)
    {r : ℝ} (hr : 0 < r) :
    volume {x | u x ≤ r} =
      ENNReal.ofReal (r ^ ((n:ℝ)*q)) * volume {x | u x ≤ 1} := by
  have hc : 0 < (r ^ q)⁻¹ := by positivity
  have he : {x | u x ≤ r} = ((r ^ q)⁻¹ • ·) ⁻¹' {x | u x ≤ 1} := by
    ext x
    change u x ≤ r ↔ u ((r ^ q)⁻¹ • x) ≤ 1
    rw [hs _ hc, Real.inv_rpow (by positivity : 0 ≤ r ^ q), ← Real.rpow_mul hr.le,
      mul_one_div_cancel hq.ne', Real.rpow_one, inv_mul_le_iff₀ hr, mul_one]
  rw [he, Measure.addHaar_preimage_smul volume hc.ne', inv_pow, inv_inv, mul_comm (n:ℝ),
    Real.rpow_mul_natCast hr.le, abs_of_nonneg (by positivity)]
  simp [E]

private def slice (u : E n → ℝ) (x : E n) (r : ℝ) : ℝ≥0∞ :=
  if u x ≤ r then ENNReal.ofReal (exp (-r)) else 0

private theorem slice_height (hu : ∀ x, 0 ≤ u x) (x : E n) :
    ∫⁻ r in Ioi (0:ℝ), slice u x r = ENNReal.ofReal (exp (-u x)) := by
  have hf : slice u x = (Ici (u x)).indicator (fun r => ENNReal.ofReal (exp (-r))) := by
    ext1 r
    simp only [slice, Set.indicator, mem_Ici]
  rw [hf, restrict_Ioi_eq_restrict_Ici, lintegral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, inter_eq_left.mpr (Ici_subset_Ici.mpr (hu x)),
    ← restrict_Ioi_eq_restrict_Ici, ← integral_exp_neg_Ioi,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi _)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]

private theorem slice_base (hq : 0 < q) (hm : Measurable u)
    (hs : ∀ (r : ℝ), 0 < r → ∀ x, u (r • x) = r ^ (1/q) * u x)
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ x, slice u x r) = ENNReal.ofReal (exp (-r) * r ^ ((n:ℝ)*q)) *
      volume {x | u x ≤ 1} := by
  have hf : (fun x => slice u x r) = {x | u x ≤ r}.indicator
      (fun _ => ENNReal.ofReal (exp (-r))) := by
    ext1 x
    simp only [slice, Set.indicator, mem_setOf_eq]
  rw [hf, lintegral_indicator (measurableSet_le hm measurable_const),
    setLIntegral_const, level_scale hq hs hr, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

theorem homogeneous_integral (hq : 0 < q) (hm : Measurable u) (hu : ∀ x, 0 ≤ u x)
    (hs : ∀ (r : ℝ), 0 < r → ∀ x, u (r • x) = r ^ (1/q) * u x) :
    (∫ x, exp (-u x)) = Gamma (1 + (n:ℝ)*q) * (volume {x | u x ≤ 1}).toReal := by
  have hslic : Measurable (Function.uncurry (slice u)) := by
    unfold Function.uncurry slice
    exact Measurable.ite (measurableSet_le (hm.comp measurable_fst) measurable_snd)
      (by fun_prop) measurable_const
  have hk : Measurable (fun x => exp (-u x)) := by fun_prop
  have hw : Measurable (fun r : ℝ => exp (-r) * r ^ ((n:ℝ)*q)) := by fun_prop
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun r : ℝ => exp (-r) * r ^ ((n:ℝ)*q) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
    have hr' : 0 < r := hr
    change 0 ≤ exp (-r) * r ^ ((n:ℝ)*q)
    positivity
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun x => (Real.exp_pos _).le))
      hk.aestronglyMeasurable, Real.Gamma_eq_integral (by positivity), add_sub_cancel_left,
      integral_eq_lintegral_of_nonneg_ae hn hw.aestronglyMeasurable, ← ENNReal.toReal_mul,
      ← lintegral_mul_const _ hw.ennreal_ofReal]
  simp_rw [← slice_height hu]
  rw [lintegral_lintegral_swap hslic.aemeasurable]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
  exact slice_base hq hm hs hr

theorem gaussian_int (n : ℕ) :
    Integrable (fun x : E n => exp (-(‖x‖^2 / 2))) := by
  have hv : {x : E n | ‖x‖^2 / 2 ≤ 1} = Metric.closedBall 0 (√2) := by
    ext x
    rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (by norm_num)]
    simp only [mem_setOf_eq]
    constructor <;> intro hx <;> linarith
  have hvp : 0 < (volume (Metric.closedBall (0 : E n) (√2))).toReal :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ (by positivity)).ne'
      measure_closedBall_lt_top.ne
  have he := homogeneous_integral (u := fun x : E n => ‖x‖^2 / 2)
    (by norm_num : (0:ℝ) < 1/2) (by fun_prop) (by intro x; positivity) (by
      intro r hr x
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, show (1:ℝ)/(1/2) = 2 by norm_num,
        Real.rpow_two]
      ring)
  rw [hv] at he
  by_contra h
  exact (mul_pos (Real.Gamma_pos_of_pos (by positivity)) hvp).ne'
    (he.symm.trans (integral_undef h))

end Lp.Density
end
