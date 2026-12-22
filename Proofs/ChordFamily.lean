import Restore4Support
import ChordEndpoint

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}


theorem comparison_ext_layer (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) :
    √2 * comparisonExt q y = ∫ u in Ioi (0:ℝ),
      exp (-u)*√(∫ t in Ioo (0:ℝ) u, (phiLobe q (y*t))^2) := by
  rcases hy.eq_or_lt with he|he
  · subst y
    rw [comparisonExt_zero,← normZero_int.2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu' : 0 < u := hu
    simp only [zero_mul,phi_sq hq,speed_zero hq]
    rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioo,sub_zero,
      ENNReal.toReal_ofReal hu'.le,mul_comm u]
  rw [comparisonExt_pos q he,comparison_layer hq he]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [lens_norm hq he (show 0 < u from hu),sqrt_sq (lens_pos hq he hu).le]

theorem comparison_ext_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) :
    IntegrableOn (fun u => exp (-u)*√(∫ t in Ioo (0:ℝ) u, (phiLobe q (y*t))^2)) (Ioi 0) := by
  rcases hy.eq_or_lt with he|he
  · subst y
    apply normZero_int.1.integrable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    simp only [zero_mul,phi_sq hq,speed_zero hq]
    rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioo,sub_zero,
      ENNReal.toReal_ofReal hu'.le,mul_comm u]
  apply (lens_int hq he).integrable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [lens_norm hq he (show 0 < u from hu),sqrt_sq (lens_pos hq he hu).le]

theorem comparison_ext_anti (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    AntitoneOn (comparisonExt q) (Ici 0) := by
  intro y hy z hz h
  change 0 ≤ y at hy
  change 0 ≤ z at hz
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr (by norm_num : (0:ℝ)<2))
  rw [comparison_ext_layer hq hz,comparison_ext_layer hq hy]
  apply setIntegral_mono_on (comparison_ext_int hq hz) (comparison_ext_int hq hy) measurableSet_Ioi
  intro u hu
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply sqrt_le_sqrt
  apply setIntegral_mono_on (phi_square_int hq z u) (phi_square_int hq y u) measurableSet_Ioo
  intro t ht
  apply pow_le_pow_left₀ (phiLobe_pos hq _).le
  exact (phiLobe_anti hq).antitoneOn (mem_Ici.mpr (mul_nonneg hy ht.1.le))
    (mem_Ici.mpr (mul_nonneg hz ht.1.le)) (mul_le_mul_of_nonneg_right h ht.1.le)

theorem comparisonExt_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ContinuousOn (comparisonExt q) (Ici 0) := by
  intro y hy
  rcases (show 0 ≤ y from hy).eq_or_lt with he|he
  · subst y
    exact (comparisonExt_deriv hq).continuousWithinAt
  have ht := half_pos he
  have hc : ContinuousAt (fun y => ∫ u in Ioi (0:ℝ), exp (-u)*lens q y u) y := by
    refine continuousAt_of_dominated (F := fun y u => exp (-u)*lens q y u)
      (Eventually.of_forall fun t =>
        (continuous_id'.neg.rexp.mul (lens_cont hq t)).aestronglyMeasurable)
      ?_ ((integrableOn_exp_neg_Ioi 0).integrable.mul_const (√(rho q^2/(y/2)))) ?_
    · filter_upwards [Ioi_mem_nhds (half_lt_self he)] with t ht'
      have ht₀ := ht.trans (show y/2 < t from ht')
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (mul_pos (exp_pos _) (lens_pos hq ht₀ hu)).le]
      exact mul_le_mul_of_nonneg_left ((lens_bound hq ht₀ _).trans
        (sqrt_le_sqrt (div_le_div_of_nonneg_left (sq_nonneg _) ht
          (le_of_lt ht')))) (exp_pos _).le
    filter_upwards with u
    have hl := (invLobe_cont hq).continuousAt.comp (x := y)
      (continuousAt_id.mul_const u)
    exact continuousAt_const.mul (hl.div continuousAt_id he.ne').sqrt
  have hp : 0 < √(2:ℝ) := by positivity
  apply ContinuousAt.continuousWithinAt
  apply (hc.div_const (√2)).congr
  filter_upwards [Ioi_mem_nhds he] with z hz
  have hz' : 0 < z := hz
  rw [comparisonExt_pos q hz',← comparison_layer hq hz',mul_div_cancel_left₀ _ hp.ne']

variable {γ : ℝ}

theorem chart_mono (hγ : 0 < γ) : StrictMonoOn (chart γ) (Ici 1) := by
  intro x hx y _ h
  exact div_lt_div_of_pos_right (sub_lt_sub_left (one_div_lt_one_div_of_lt
    (zero_lt_one.trans_le hx) h) _) hγ

theorem curve_anti (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : 0 < γ) :
    AntitoneOn (curve q γ) (Ici 1) :=
  fun _ hx _ hy h => comparison_ext_anti hq
    (mem_Ici.mpr (chart_nonneg hγ hx)) (mem_Ici.mpr (chart_nonneg hγ hy))
    ((chart_mono hγ).monotoneOn hx hy h)

def chartDen (q γ x : ℝ) := (γ-gammaLobe q)*x+gammaLobe q

def chartMap (q γ x : ℝ) := γ*x/chartDen q γ x

theorem chartDen_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ) (hx : 1 ≤ x) :
    0 < chartDen q γ x :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hγ) (zero_le_one.trans hx))
    (gamma_pos hq)

theorem chartMap_range (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ) (hx : 1 ≤ x) :
    1 ≤ chartMap q γ x := by
  rw [chartMap,one_le_div (chartDen_pos hq hγ hx),chartDen]
  linarith only [mul_le_mul_of_nonneg_left hx (gamma_pos hq).le]

theorem chartMap_slope (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    chartMap q γ y - chartMap q γ x =
      (y-x)*(γ*gammaLobe q/(chartDen q γ x * chartDen q γ y)) := by
  have ha := chartDen_pos hq hγ hx
  have hb := chartDen_pos hq hγ hy
  unfold chartMap
  field_simp
  unfold chartDen
  ring

theorem chartMap_mono (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ) :
    StrictMonoOn (chartMap q γ) (Ici 1) := by
  intro x hx y hy h
  rw [← sub_pos,chartMap_slope hq hγ hx hy]
  exact mul_pos (sub_pos.mpr h) (div_pos (mul_pos ((gamma_pos hq).trans_le hγ) (gamma_pos hq))
    (mul_pos (chartDen_pos hq hγ hx) (chartDen_pos hq hγ hy)))

theorem chartMap_eq (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ) (hx : 1 ≤ x) :
    curve q γ x = curve q (gammaLobe q) (chartMap q γ x) := by
  have h₀ := gamma_pos hq
  have h₁ := h₀.trans_le hγ
  have h₂ := zero_lt_one.trans_le hx
  have ha := chartDen_pos hq hγ hx
  unfold curve chart chartMap
  congr 1
  field_simp
  unfold chartDen
  ring

theorem curve_slope (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (_hxy : x < y) :
    (curve q γ y - curve q γ x)/(y-x) =
      ((curve q (gammaLobe q) (chartMap q γ y) - curve q (gammaLobe q) (chartMap q γ x))/
        (chartMap q γ y - chartMap q γ x)) *
        (γ*gammaLobe q/(chartDen q γ x * chartDen q γ y)) := by
  have hp := div_pos (mul_pos ((gamma_pos hq).trans_le hγ) (gamma_pos hq))
    (mul_pos (chartDen_pos hq hγ hx) (chartDen_pos hq hγ hy))
  rw [chartMap_eq hq hγ hx,chartMap_eq hq hγ hy,chartMap_slope hq hγ hx hy,← div_div]
  exact (div_mul_cancel₀ _ hp.ne').symm

/-- The full family of reciprocal coordinates used for interpolation. -/
theorem curve_strict (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ) :
    StrictConvexOn ℝ (Ici 1) (curve q γ) := by
  exact ClosedLayer.comparison_strict hq hγ

/-- Lemma on extension, right derivative and strict convexity in reciprocal
coordinates.  The final assertion holds on a larger interval than needed. -/
theorem iconvex (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ContinuousOn (comparisonExt q) (Ici 0) ∧
    (∀ y : ℝ, 0 < y → comparisonExt q y = comparison q (rho q) y) ∧
    comparisonExt q 0 = √π/2 ∧
    HasDerivWithinAt (comparisonExt q) (-(3*√π*theta q/16)) (Ici 0) 0 ∧
    ∀ γ ∈ Icc (1-2*theta q) 1, StrictConvexOn ℝ (Ici 1)
      (fun z => comparisonExt q ((1-1/z)/γ)) :=
  ⟨comparisonExt_cont hq,fun _ => comparisonExt_pos q,comparisonExt_zero q,
    comparisonExt_deriv hq,fun _ hγ => curve_strict hq hγ.1⟩

end Lp.Arc.Fourier
end

#print axioms Lp.Arc.Fourier.curve_strict
#print axioms Lp.Arc.Fourier.comparisonExt_cont

#print axioms Lp.Arc.Fourier.iconvex


