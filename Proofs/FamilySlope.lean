import FamilyConvex
import ChordInverse

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}


namespace LobeFamily
variable {R : ℝ}

/-- The exact parameter of the square-size-biased dilation law. -/
def eta (q : ℝ) := (∫ v, v^2*(1-v^2) ∂law q) / (∫ v, v^2 ∂law q)

theorem mix_power_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    0 < ∫ v, v^n ∂mix (1/q) := by
  have hn : 0 ≤ᵐ[mix (1/q)] (fun v => v^n) :=
    (mix_range (q_domain hq)).mono (fun _ hu => pow_nonneg hu.1.le n)
  apply (integral_pos_iff_support_of_nonneg_ae hn (mix_pow_int hq n)).mpr
  exact (mix_mass (q_domain hq)).trans_le (measure_mono fun v hv => (pow_pos hv.1 n).ne')

/-- Change from the probability law to the unnormalized mixing law. -/
theorem law_eta (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    eta q = (∫ v, v^2*(1-v^2) ∂mix (1/q)) / (∫ v, v^2 ∂mix (1/q)) := by
  have hi := intensity_pos hq
  rw [eta,expectation hq,expectation hq,mul_div_mul_left _ _ (by positivity : 2*intensity q ≠ 0)]

theorem eta_moments (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    eta q = 1 - (∫ v, v^4 ∂mix (1/q)) / (∫ v, v^2 ∂mix (1/q)) := by
  rw [law_eta hq]
  simp_rw [show ∀ v : ℝ, v^2*(1-v^2) = v^2-v^4 from fun _ => by ring]
  rw [integral_sub (mix_pow_int hq 2) (mix_pow_int hq 4),sub_div,
    div_self (mix_power_pos hq 2).ne']

theorem eta_bounds (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    tiltEta q ≤ eta q ∧ eta q ∈ Ioo (0:ℝ) 1 := by
  have h₂ := mix_power_pos hq 2
  have h₄ := mix_power_pos hq 4
  have h : tiltEta q ≤ eta q := by
    rw [eta_moments hq,le_sub_comm,div_le_iff₀ h₂]
    exact mix_fourth hq
  refine ⟨h,(eta_range hq).1.trans_le h,?_⟩
  rw [eta_moments hq]
  exact sub_lt_self _ (div_pos h₄ h₂)

theorem profile_law (hq : q ∈ Ioo (0:ℝ) (1/2)) (hR : R < rho q^2) :
    Law q R (profile q) (hazard q) (fun _ => 1) := by
  have hs : Icc 0 R ⊆ Ico 0 (rho q^2) := fun _ hx => ⟨hx.1,hx.2.trans_lt hR⟩
  refine ⟨profile_cont hq.1,(hazard_cont hq).mono hs,
    fun _ hx => profile_pos hq (hs hx),fun _ hx => hazard_pos hq (hs hx),
    fun _ _ => zero_lt_one,?_,?_,?_⟩
  · intro x hx
    rw [hazard,div_mul_cancel₀ _ (profile_pos hq (hs (Ioo_subset_Icc_self hx))).ne']
    exact profile_deriv hq hx.1
  · intro x
    simpa only [one_mul] using (profile_int hq x).div_const (profile q x)
  · intro x
    simpa only [one_mul] using hazard_eq hq x

theorem profileSlope_mean_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x)
    (hf : ∀ u ∈ Ico 0 x, 0 < profileSlope q u) : 0 < slopeMean q x := by
  have hp (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : 0 < slopeTerm q x v := by
    apply mul_pos (sq_pos_of_pos hv.1)
    rcases hx.eq_or_lt with he | he
    · rw [← he,mul_zero,profileSlope_zero hq]
      norm_num
    exact hf _ ⟨mul_nonneg (sq_nonneg _) hx,mul_lt_of_lt_one_left he
      (pow_lt_one₀ hv.1.le hv.2 (by decide))⟩
  have hn : 0 ≤ᵐ[mix (1/q)] (slopeTerm q x) :=
    (mix_range (q_domain hq)).mono fun _ hv => (hp _ hv).le
  apply mul_pos (intensity_pos hq)
  apply (integral_pos_iff_support_of_nonneg_ae hn (term_int hq x)).mpr
  exact (mix_mass (q_domain hq)).trans_le (measure_mono fun v hv => (hp _ hv).ne')

theorem slope_law (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hf : ∀ x ∈ Icc 0 R, 0 < profileSlope q x) :
    Law q R (profileSlope q) (slopeRate q) (fun v => v^2) := by
  refine ⟨profileSlope_cont hq,(slopeMean_cont hq).continuousOn.div
    (profileSlope_cont hq).continuousOn (fun _ hx => (hf _ hx).ne'), hf, ?_,
    fun _ hv => sq_pos_of_pos hv.1,?_,?_,?_⟩
  · intro x hx
    exact div_pos (profileSlope_mean_pos hq hx.1
      (fun _ hu => hf _ ⟨hu.1,hu.2.le.trans hx.2⟩)) (hf _ hx)
  · intro x hx
    rw [slopeRate,div_mul_cancel₀ _ (hf _ (Ioo_subset_Icc_self hx)).ne']
    exact profileSlope_deriv hq hx.1
  · intro x
    simpa only [slopeTerm,mul_div_assoc] using (term_int hq x).div_const (profileSlope q x)
  · intro x
    unfold slopeRate slopeMean slopeTerm
    simp_rw [← mul_div_assoc,integral_div,mul_div_assoc]

theorem slope_anti_lobe (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hf : ∀ x ∈ Icc 0 R, 0 < profileSlope q x) :
    AntitoneOn (profileSlope q) (Icc 0 R) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (profileSlope_cont hq).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (profileSlope_deriv hq hx.1).differentiableAt.differentiableWithinAt
  intro x hx
  rw [interior_Icc] at hx
  rw [((slope_law hq hf).fd _ hx).deriv]
  exact neg_nonpos.mpr (mul_pos ((slope_law hq hf).hp _ (Ioo_subset_Icc_self hx))
    (hf _ (Ioo_subset_Icc_self hx))).le

private theorem scaled_closed (hx : x ∈ Icc 0 R) (hu : u ∈ Ioo (0:ℝ) 1) :
    u^2*x ∈ Icc (0:ℝ) R :=
  ⟨mul_nonneg (sq_nonneg u) hx.1, (mul_le_of_le_one_left hx.1
    (pow_le_one₀ hu.1.le hu.2.le)).trans hx.2⟩

theorem next_bound (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hf : ∀ x ∈ Icc 0 R, 0 < profileSlope q x) (hx : x ∈ Icc (0:ℝ) R) :
    slopeNext q x ≤ (1-eta q) * slopeRate q x * slopeMean q x := by
  have ht : 1-eta q ∈ Ioo (0:ℝ) 1 := by
    constructor <;> linarith [(eta_bounds hq).2.1,(eta_bounds hq).2.2]
  have hm : (∫ v, v^4*profileSlope q (v^2*x) ∂mix (1/q)) ≤
      (1-eta q) * (∫ v, slopeTerm q x v ∂mix (1/q)) := by
    exact mix_order hq ht (f := fun v => profileSlope q (v^2*x)) (n := 2)
      (fun u hu v hv h => slope_anti_lobe hq hf (scaled_closed hx hu) (scaled_closed hx hv)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.1.le h _) hx.1))
      (fun _ hu => hf _ (scaled_closed hx hu))
      (term_int hq x) (slopeQuad_int hq x) (by
        rw [eta_moments hq,sub_sub_cancel,div_mul_cancel₀ _ (mix_power_pos hq 2).ne'])
  have hb : slopeNext q x ≤ slopeRate q x * intensity q *
      (∫ v, v^4*profileSlope q (v^2*x) ∂mix (1/q)) := by
    rw [slopeNext,mul_comm (slopeRate q x),mul_assoc,← integral_const_mul (slopeRate q x)]
    apply mul_le_mul_of_nonneg_left _ (intensity_pos hq).le
    apply integral_mono_ae (meanQuad_int hq x) ((slopeQuad_int hq x).const_mul _)
    filter_upwards [mix_range (q_domain hq)] with v hv
    have hxv := scaled_closed hx hv
    have he := (slopeRate_strict_first hq hf).monotoneOn hxv hx (mul_le_of_le_one_left hx.1 (pow_le_one₀ hv.1.le hv.2.le))
    rw [slopeRate] at he
    rw [mul_left_comm (slopeRate q x)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hf _ hxv)).mp he) (by positivity)
  apply hb.trans
  apply le_trans (mul_le_mul_of_nonneg_left hm (mul_nonneg (((slope_law hq hf).hp _ hx).le)
    (intensity_pos hq).le))
  unfold slopeMean
  exact le_of_eq (by ring)

theorem slopeRate_deriv (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hf : ∀ x ∈ Icc 0 R, 0 < profileSlope q x) (hx : x ∈ Ioo (0:ℝ) R) :
    DifferentiableAt ℝ (slopeRate q) x ∧ eta q * (slopeRate q x)^2 ≤ deriv (slopeRate q) x := by
  have hx' := Ioo_subset_Icc_self hx
  have hp := hf _ hx'
  have hd := (slopeMean_deriv hq hx.1).fun_div (profileSlope_deriv hq hx.1) hp.ne'
  refine ⟨hd.differentiableAt,?_⟩
  have hh := next_bound hq hf hx'
  rw [show deriv (slopeRate q) x = _ from hd.deriv]
  unfold slopeRate at hh ⊢
  field_simp at hh ⊢
  linarith only [hh]

end LobeFamily

end Lp.Arc.Fourier
end



