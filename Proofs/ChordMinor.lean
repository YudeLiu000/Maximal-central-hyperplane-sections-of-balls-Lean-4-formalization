import ChordLayers

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}


def cone (q v y u r : ℝ) :=
  (Iio u).indicator (fun r => phiLobe q (y*r)*phiLobe q (v*r) * (exp (-u)/lens q v u)) r

theorem cone_meas (hq : q ∈ Ioo (0:ℝ) (1/2)) (v y : ℝ) :
    Measurable (Function.uncurry (cone q v y)) := by
  have hl := lens_cont hq v
  have hp := phiLobe_cont hq
  have he : Function.uncurry (cone q v y) = {p : ℝ × ℝ | p.2 < p.1}.indicator
      (fun p => phiLobe q (y*p.2)*phiLobe q (v*p.2)*(exp (-p.1)/lens q v p.1)) := by
    ext p
    simp [Function.uncurry,cone,Set.indicator]
  rw [he]
  exact Measurable.indicator (by fun_prop) (measurableSet_lt measurable_snd measurable_fst)

theorem cone_nonneg (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) (y : ℝ)
    (hu : 0 < u) (r : ℝ) : 0 ≤ cone q v y u r := by
  apply indicator_nonneg
  exact fun x _ => (mul_pos (mul_pos (phiLobe_pos hq _) (phiLobe_pos hq _))
    (div_pos (exp_pos _) (lens_pos hq hv hu))).le

theorem cone_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (v y u : ℝ) :
    IntegrableOn (cone q v y u) (Ioi 0) := by
  unfold cone
  rw [IntegrableOn,integrable_indicator_iff measurableSet_Iio,IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio,inter_comm,Ioi_inter_Iio]
  exact (phi_cross_int hq y v u).integrable.mul_const _

theorem cone_inner (q v y u : ℝ) :
    (∫ r in Ioi (0:ℝ), cone q v y u r) =
      (∫ r in Ioo (0:ℝ) u, phiLobe q (y*r)*phiLobe q (v*r))*(exp (-u)/lens q v u) := by
  unfold cone
  rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    inter_comm,Ioi_inter_Iio,integral_mul_const]

theorem cone_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (hv : 0 < v) (hu : 0 < u) :
    (∫ r in Ioi (0:ℝ), cone q v y u r) ≤ exp (-u)*lens q y u := by
  have hl := lens_pos hq hv hu
  rw [cone_inner]
  apply le_trans (mul_le_mul_of_nonneg_right (lens_cross hq hy hv hu)
    (div_pos (exp_pos _) hl).le)
  exact le_of_eq (by field_simp)

theorem cone_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (hv : 0 < v) :
    Integrable (Function.uncurry (cone q v y))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hm := cone_meas hq v y
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall (fun u => (cone_int hq v y u).integrable),?_⟩
  apply (lens_int hq hy).integrable.mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change ‖∫ r in Ioi (0:ℝ), ‖cone q v y u r‖‖ ≤ exp (-u)*lens q y u
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp_rw [fun r => Real.norm_of_nonneg (cone_nonneg hq hv y hu r)]
  exact cone_bound hq hy hv hu

theorem cone_outer (q v y : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ u in Ioi (0:ℝ), cone q v y u r) = minorKernel q v y r := by
  have he : (fun u => cone q v y u r) = (Ioi r).indicator
      (fun u => phiLobe q (y*r)*phiLobe q (v*r)*(exp (-u)/lens q v u)) := by
    ext u
    simp [cone,Set.indicator]
  rw [he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hr.le), integral_const_mul,kernelJ_shift,
    minorKernel,tailJ]
  ring

theorem minor_repr (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (hv : 0 < v) :
    minor q v y = ∫ u in Ioi (0:ℝ), ∫ r in Ioi (0:ℝ), cone q v y u r := by
  rw [integral_integral_swap (f := cone q v y) (cone_integrable hq hy hv)]
  exact (setIntegral_congr_fun measurableSet_Ioi (fun _ hr => cone_outer q v y hr)).symm

theorem minor_le (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (hv : 0 < v) :
    minor q v y ≤ √2 * comparison q (rho q) y := by
  rw [minor_repr hq hy hv,comparison_layer hq hy]
  exact setIntegral_mono_on (cone_integrable hq hy hv).integral_prod_left (lens_int hq hy)
    measurableSet_Ioi (fun _ hu => cone_bound hq hy hv hu)

theorem minor_equal (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) :
    minor q v v = √2 * comparison q (rho q) v := by
  rw [minor_repr hq hv hv,comparison_layer hq hv]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hl := lens_pos hq hv (show 0 < u from hu)
  dsimp only
  rw [cone_inner]
  simp_rw [← sq,lens_norm hq hv (show 0 < u from hu)]
  field_simp

end Lp.Arc.Fourier
end

