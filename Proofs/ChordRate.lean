import ChordTilt

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}


def slopeNext (q x : ℝ) := intensity q * ∫ v, v^4 * slopeMean q (v^2*x) ∂mix (1/q)

theorem slopeMean_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    ‖slopeMean q x‖ ≤ 1/2 := by
  haveI := scale_finite hq
  have he := profileSlope_zero hq
  rw [profileSlope] at he
  simp only [mul_zero,profile_zero hq.1] at he
  rw [slopeMean,norm_mul,Real.norm_eq_abs,abs_of_pos (intensity_pos hq),← he]
  apply mul_le_mul_of_nonneg_left _ (intensity_pos hq).le
  apply le_trans (norm_integral_le_integral_norm _)
  apply integral_mono_ae (term_int hq x).norm (integrable_const _)
  filter_upwards [mix_range (q_domain hq)] with v hv
  rw [slopeTerm,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg v)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hv.1.le hv.2.le)).trans
    ((profileSlope_bound hq _).trans (by norm_num))

theorem meanQuad_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    Integrable (fun v => v^4 * slopeMean q (v^2*x)) (mix (1/q)) := by
  haveI := scale_finite hq
  have hc := slopeMean_cont hq
  apply mix_shift_int hq
  apply (integrable_const (1/2:ℝ)).mono' (by fun_prop)
  exact Eventually.of_forall (fun v => slopeMean_bound hq _)

theorem slopeMean_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 < x) :
    HasDerivAt (slopeMean q) (-slopeNext q x) x := by
  haveI := scale_finite hq
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (Ioi_mem_nhds hx)
  have hd : HasDerivAt (fun x => ∫ v, slopeTerm q x v ∂mix (1/q))
      (∫ v, -(v^4 * slopeMean q (v^2*x)) ∂mix (1/q)) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := slopeTerm q)
      (F' := fun t v => -(v^4 * slopeMean q (v^2*t))) hε
      (Eventually.of_forall fun t => (term_int hq t).aestronglyMeasurable)
      (term_int hq x) (meanQuad_int hq x).neg.aestronglyMeasurable ?_
      (integrable_const (1/2:ℝ)) ?_).2
    · filter_upwards [mix_range (q_domain hq)] with v hv
      intro t _
      rw [norm_neg,norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hv.1.le _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hv.1.le hv.2.le)).trans
        (slopeMean_bound hq _)
    · filter_upwards [mix_range (q_domain hq)] with v hv
      intro t ht
      have h := profileSlope_deriv hq (mul_pos (sq_pos_of_pos hv.1) (show 0 < t from he ht))
      apply ((h.comp t ((hasDerivAt_id' t).const_mul (v^2))).const_mul (v^2)).congr_deriv
      ring
  rw [integral_neg] at hd
  simpa only [slopeMean,slopeNext,mul_neg] using hd.const_mul (intensity q)

theorem slopeQuad_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    Integrable (fun v => v^4*profileSlope q (v^2*x)) (mix (1/q)) := by
  haveI := scale_finite hq
  have hc := profileSlope_cont hq
  apply mix_shift_int hq
  apply (integrable_const (1/2:ℝ)).mono' (by fun_prop)
  exact Eventually.of_forall (fun v => by rw [Real.norm_eq_abs]; exact profileSlope_bound hq _)

theorem next_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Icc (0:ℝ) (rho q^2)) :
    slopeNext q x ≤ (1-tiltEta q) * slopeRate q x * slopeMean q x := by
  have ht : 1-tiltEta q ∈ Ioo (0:ℝ) 1 := by
    constructor <;> linarith [(eta_range hq).1,(eta_range hq).2]
  have hm : (∫ v, v^4*profileSlope q (v^2*x) ∂mix (1/q)) ≤
      (1-tiltEta q) * (∫ v, slopeTerm q x v ∂mix (1/q)) := by
    exact mix_order hq ht (f := fun v => profileSlope q (v^2*x)) (n := 2)
      (fun u hu v hv h => profileSlope_anti hq (scaled_Icc hx hu) (scaled_Icc hx hv)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.1.le h _) hx.1))
      (fun _ hu => profileSlope_pos hq (scaled_Icc hx hu))
      (term_int hq x) (slopeQuad_int hq x) (mix_fourth hq)
  have hb : slopeNext q x ≤ slopeRate q x * intensity q *
      (∫ v, v^4*profileSlope q (v^2*x) ∂mix (1/q)) := by
    rw [slopeNext,mul_comm (slopeRate q x),mul_assoc,← integral_const_mul (slopeRate q x)]
    apply mul_le_mul_of_nonneg_left _ (intensity_pos hq).le
    apply integral_mono_ae (meanQuad_int hq x) ((slopeQuad_int hq x).const_mul _)
    filter_upwards [mix_range (q_domain hq)] with v hv
    have hxv := scaled_Icc hx hv
    have he := slopeRate_mono hq hxv hx (mul_le_of_le_one_left hx.1 (pow_le_one₀ hv.1.le hv.2.le))
    rw [slopeRate] at he
    rw [mul_left_comm (slopeRate q x)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (profileSlope_pos hq hxv)).mp he) (by positivity)
  apply hb.trans
  apply le_trans (mul_le_mul_of_nonneg_left hm (mul_nonneg (rate_nonneg hq hx)
    (intensity_pos hq).le))
  unfold slopeMean
  exact le_of_eq (by ring)

theorem slopeRate_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) (rho q^2)) :
    DifferentiableAt ℝ (slopeRate q) x ∧ tiltEta q * (slopeRate q x)^2 ≤ deriv (slopeRate q) x := by
  have hx' := Ioo_subset_Icc_self hx
  have hp := profileSlope_pos hq hx'
  have hd := (slopeMean_deriv hq hx.1).fun_div (profileSlope_deriv hq hx.1) hp.ne'
  refine ⟨hd.differentiableAt,?_⟩
  have hh := next_bound hq hx'
  rw [show deriv (slopeRate q) x = _ from hd.deriv]
  unfold slopeRate at hh ⊢
  field_simp at hh ⊢
  linarith only [hh]

end Lp.Arc.Fourier
end

