import RadialLayer
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Convolve with an even kernel whose negative derivative divided by
radius is strictly decreasing. -/
noncomputable section
open Set Real Filter MeasureTheory Topology
namespace Lp.Radial

structure PairKernel (P w : ℝ → ℝ) (C : ℝ) : Prop where
  anti : StrictAntiOn w (Ioi 0)
  cont : ContinuousOn w (Ioi 0)
  vanish : Tendsto w atTop (𝓝 0)
  meas : Measurable w
  positive : ∀ s, 0 ≤ w |s|
  diff : ∀ s, HasDerivAt P (-(w |s| * s)) s
  bounded : ∀ s, ‖w |s| * s‖ ≤ C
  bound : ∀ s, ‖P s‖ ≤ C

variable {G P w : ℝ → ℝ} {C : ℝ}
def conv (P G : ℝ → ℝ) (t : ℝ) := ∫ x : ℝ, P (t-x) * G (x^2)
def rate (w G : ℝ → ℝ) (t s : ℝ) := w |s| * (s / t * G ((t-s)^2))

theorem conv_deriv (h : PairKernel P w C) (hc : Continuous G)
    (hi : Integrable (fun x : ℝ => G (x^2))) {t : ℝ} (ht : 0 < t) :
    Integrable (rate w G t) ∧ HasDerivAt (conv P G) (-(t * ∫ s, rate w G t s)) t := by
  let F := fun t x : ℝ => P (t-x) * G (x^2)
  let D := fun t x : ℝ => -(w |t-x| * (t-x)) * G (x^2)
  have hP : Continuous P := continuous_iff_continuousAt.mpr fun s => (h.diff s).continuousAt
  have hm (t : ℝ) : AEStronglyMeasurable (F t) volume := by unfold F; fun_prop
  have hf : Integrable (F t) := by
    apply (hi.norm.const_mul C).mono' (hm t)
    filter_upwards with x
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h.bound _) (norm_nonneg _)
  have hw := h.meas
  have hd : AEStronglyMeasurable (D t) volume := by
    apply Measurable.aestronglyMeasurable
    unfold D
    fun_prop
  have hh : Integrable (D t) ∧ HasDerivAt (conv P G) (∫ x, D t x) t := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
      (F' := D) (show (0:ℝ) < 1 by norm_num)
      (Eventually.of_forall hm) hf hd ?_ (hi.norm.const_mul C) ?_
    · refine Eventually.of_forall fun x r _ => ?_
      dsimp only [D]
      rw [norm_mul,norm_neg]
      exact mul_le_mul_of_nonneg_right (h.bounded _) (norm_nonneg _)
    · refine Eventually.of_forall fun x r _ => ?_
      simpa only [Function.comp_def,mul_one] using
        (((h.diff (r-x)).comp r ((hasDerivAt_id' r).sub_const x)).mul_const (G (x^2)))
  have he : (fun x => D t (t-x)) = fun x => -t * rate w G t x := by
    ext x
    dsimp only [D,rate]
    rw [sub_sub_cancel]
    field_simp
  have h' := hh.1.comp_sub_left t
  rw [he] at h'
  refine ⟨?_, ?_⟩
  · simpa only [inv_mul_cancel_left₀ (neg_ne_zero.mpr ht.ne')] using h'.const_mul (-t)⁻¹
  · have hg := hh.2
    rw [← integral_sub_left_eq_self (D t) volume t,he,integral_const_mul,neg_mul] at hg
    exact hg

end Lp.Radial
end
