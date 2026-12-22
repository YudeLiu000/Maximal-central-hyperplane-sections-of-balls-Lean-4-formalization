import ChordMinor
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}


def minorSlope (q v y r : ℝ) :=
  exp (-r)*tailJ q v r*((curvature q (y*r) * phiLobe q (y*r)/2)*r)

def invCoord (q z : ℝ) := (1 - 1/z)/gammaLobe q
def supportChord (q v z : ℝ) := minor q v (invCoord q z)

def rescaled (q v z x : ℝ) :=
  exp (-x)*x*(psiLobe q ((z-1)*x/gammaLobe q)*tailJ q v (z*x))

theorem invCoord_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : 1 < z) :
    0 < invCoord q z := div_pos (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hz)).mpr hz))
      (gamma_pos hq)

theorem invCoord_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : 1 < z) :
    HasDerivAt (invCoord q) (1/(gammaLobe q*z^2)) z := by
  have h₀ := zero_lt_one.trans hz
  have h₁ := gamma_pos hq
  apply ((((hasDerivAt_const z (1:ℝ)).fun_div (hasDerivAt_id' z) h₀.ne').const_sub 1).div_const
    (gammaLobe q)).congr_deriv
  field_simp
  norm_num

theorem minorSlope_meas (hq : q ∈ Ioo (0:ℝ) (1/2)) (v y : ℝ) :
    Measurable (minorSlope q v y) := by
  have ht := tailJ_meas hq v
  have hc := curvature_cont hq
  have hp := phiLobe_cont hq
  unfold minorSlope
  fun_prop

theorem minorSlope_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) (y : ℝ)
    (hx : 0 < x) : ‖-minorSlope q v y x‖ ≤ Mixing.gammaWeight (3/2) x := by
  have h₁ := curvature_pos hq (y*x)
  have h₂ := phiLobe_pos hq (y*x)
  have h₃ := tailJ_pos hq hv hx
  have ha : curvature q (y*x)*phiLobe q (y*x)/2 ≤ 1 := by
    rw [div_le_one two_pos]
    exact (mul_le_of_le_one_left h₂.le (curvature_range hq _).2).trans (phiLobe_bound hq _)
  rw [minorSlope,norm_neg,Real.norm_of_nonneg (by positivity),Mixing.gammaWeight,
    show (3:ℝ)/2-1 = -(1/2)+1 by norm_num,Real.rpow_add_one hx.ne',← mul_assoc (exp (-x)) (x^(-(1/2:ℝ)))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (tailJ_bound hq hv hx) (exp_pos _).le)
    (mul_le_of_le_one_left hx.le ha) (by positivity) (by positivity)

theorem minor_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) (hy : 0 < y) :
    HasDerivAt (minor q v) (-(∫ r in Ioi (0:ℝ), minorSlope q v y r)) y := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (Ioi_mem_nhds hy)
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := minorKernel q v) (F' := fun t r => -minorSlope q v t r)
    hε (Eventually.of_forall fun s => (minorKernel_int hq hv s).integrable.aestronglyMeasurable)
      (minorKernel_int hq hv y).integrable (minorSlope_meas hq v y).neg.aestronglyMeasurable ?_
      (Mixing.gamma_int (by norm_num : (0:ℝ) < 3/2)).integrable ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact fun t _ => minorSlope_bound hq hv t hr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  intro t ht
  have hp := mul_pos (show 0 < t from he ht) (show 0 < r from hr)
  have hd := (phiLobe_deriv hq hp).comp t ((hasDerivAt_id' t).mul_const r)
  apply (hd.const_mul (exp (-r)*tailJ q v r)).congr_deriv
  unfold minorSlope
  ring

theorem rescale_formula (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : 1 < z) (v x : ℝ) :
    rescaled q v z x = z * minorSlope q v (invCoord q z) (z*x) / z^2 := by
  have h₁ := gamma_pos hq
  have h₂ := zero_lt_one.trans hz
  have he : invCoord q z*(z*x) = (z-1)*x/gammaLobe q := by
    unfold invCoord
    field_simp
  rw [rescaled,minorSlope,he,psiLobe,show -gammaLobe q*((z-1)*x/gammaLobe q) =
    - (z*x) + x by field_simp; ring, exp_add,exp_neg x]
  have hx := exp_pos x
  field_simp

theorem chord_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) (hz : 1 < z) :
    HasDerivAt (supportChord q v)
      (-(∫ x in Ioi (0:ℝ), rescaled q v z x)/gammaLobe q) z := by
  have h₁ := gamma_pos hq
  have h₂ := zero_lt_one.trans hz
  have hd := (minor_deriv hq hv (invCoord_pos hq hz)).comp z (invCoord_deriv hq hz)
  apply hd.congr_deriv
  simp_rw [rescale_formula hq hz]
  rw [integral_div,integral_const_mul,integral_comp_mul_left_Ioi _ _ h₂,mul_zero,smul_eq_mul]
  field_simp

theorem psiLobe_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 < x) : psiLobe q x ≤ 1 := by
  rw [psiLobe,div_le_one two_pos]
  have he := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (gamma_pos hq).le) hx.le)
  exact (mul_le_of_le_one_left (phiLobe_pos hq _).le
    ((mul_le_of_le_one_left (curvature_pos hq _).le he).trans (curvature_range hq _).2)).trans
      (phiLobe_bound hq x)

theorem rescaled_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) (hz : 1 < z) :
    IntegrableOn (rescaled q v z) (Ioi 0) := by
  have ht := tailJ_meas hq v
  have hp := psiLobe_cont hq
  have hm : Measurable (rescaled q v z) := by unfold rescaled; fun_prop
  apply (Mixing.gamma_int (by norm_num : (0:ℝ) < 3/2)).integrable.mono'
    hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  have hz' := zero_lt_one.trans hz
  have hs := mul_pos hz' hx
  have h₀ := div_pos (mul_pos (sub_pos.mpr hz) hx) (gamma_pos hq)
  have h₁ := psiLobe_pos hq ((z-1)*x/gammaLobe q)
  have h₂ := tailJ_pos hq hv hs
  rw [rescaled,Real.norm_of_nonneg (by positivity),Mixing.gammaWeight,
    show (3:ℝ)/2-1 = -(1/2)+1 by norm_num,Real.rpow_add_one hx.ne',
    mul_comm (x^(-(1/2:ℝ))),← mul_assoc (exp (-x)) x]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ((mul_le_of_le_one_left h₂.le (psiLobe_bound hq h₀)).trans
    ((tailJ_anti hq hv).antitoneOn (mem_Ioi.mpr hx) (mem_Ioi.mpr hs)
      (le_mul_of_one_le_left hx.le hz.le))).trans (tailJ_bound hq hv hx)

end Lp.Arc.Fourier
end

