import WeightMoments
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Compute the two zero moments before applying the secant lemma. -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Diagonal
open Curv LogDerivative
variable {q : ℝ}

theorem gamma_deriv_explicit {u : ℝ} (hu : 0 < u) :
    HasDerivAt Gamma (Gamma u * psi u) u := by
  have hg := Gamma_pos_of_pos hu
  have hh := (psi_deriv hu).exp
  rw [Real.exp_log hg] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hu] with x hx
  exact (Real.exp_log (Gamma_pos_of_pos hx)).symm

theorem dMoment_value (hq : q ∈ Ioo (0:ℝ) (1/2)) (j : ℕ) :
    (∫ x, momentD j q x ∂posVol) =
      Gamma (((j:ℝ)+1)*q) * (1 + ((j:ℝ)+1)*q*psi (((j:ℝ)+1)*q)) := by
  have hd := (moment_diff hq j).2
  have ht := hq.1
  have hg := (gamma_deriv_explicit (show 0 < ((j:ℝ)+1)*q by positivity)).comp q
    ((hasDerivAt_id' q).const_mul ((j:ℝ)+1))
  have h := (hasDerivAt_id' q).mul hg
  refine hd.unique ?_
  have hh : (fun r => ∫ x, moment j r x ∂posVol) =ᶠ[𝓝 q]
      (fun r => r*Gamma (((j:ℝ)+1)*r)) := by
    filter_upwards [lt_mem_nhds ht] with r hr
    exact moment_value hr j
  convert h.congr_of_eventuallyEq hh using 1
  simp only [Function.comp_apply]
  ring

theorem sigma_slope (hq : 0 < q) :
    slopeSigma q = (3*psi (3*q) - psi q)/2 := by
  have hh := (((psi_deriv (show 0 < 3*q by positivity)).comp q
    ((hasDerivAt_id' q).const_mul 3)).sub (psi_deriv hq)).div_const 2
  have he : (fun x => Real.log (sigma x)) =ᶠ[𝓝 q]
      (fun x => (Real.log (Gamma (3*x))-Real.log (Gamma x))/2) := by
    filter_upwards [lt_mem_nhds hq] with x hx
    have h₁ := Gamma_pos_of_pos hx
    have h₂ := Gamma_pos_of_pos (show 0 < 3*x by positivity)
    rw [sigma,Real.log_sqrt (div_pos h₂ h₁).le,Real.log_div h₂.ne' h₁.ne']
  unfold slopeSigma
  rw [he.deriv_eq]
  convert hh.deriv using 1
  ring

theorem normal_slope (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    q*slopeC q = 3/2*q*(psi (3*q)-psi q)-1 := by
  have ht := hq.1
  have hv := psi_difference hq
  rw [psi_succ (show 0 < 3*q by positivity),psi_succ ht] at hv
  unfold slopeC
  field_simp at hv
  rw [mul_comm q 2] at hv
  linarith only [hv]


def powerMoment (j : ℕ) (q x : ℝ) := moment j q x * x^(1/q)

theorem powerMoment_eq (_hq : 0 < q) (j : ℕ) :
    powerMoment j q =ᵐ[posVol] wt (1/q) 1 ((j:ℝ)+1/q) := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  unfold powerMoment moment wt
  rw [Real.rpow_add (show 0 < x from hx),Real.rpow_natCast,neg_mul,one_mul]
  ring

theorem powerMoment_integral (hq : 0 < q) (j : ℕ) :
    Integrable (powerMoment j q) posVol ∧
    (∫ x, powerMoment j q x ∂posVol) = q * (((j:ℝ)+1)*q) * Gamma (((j:ℝ)+1)*q) := by
  have h : -1 < (j:ℝ) + 1/q := by
    have : 0 < (j:ℝ) + 1/q := by positivity
    linarith
  refine ⟨(wt_int (one_div_pos.mpr hq) one_pos h).congr (powerMoment_eq hq j).symm,?_⟩
  rw [integral_congr_ae (powerMoment_eq hq j),wt_integral (one_div_pos.mpr hq) one_pos h,
    Real.one_rpow, one_mul,show 1/(1/q) = q by simp,
    show ((j:ℝ)+1/q+1)/(1/q) = ((j:ℝ)+1)*q+1 by field_simp; ring,
    Real.Gamma_add_one (by positivity : ((j:ℝ)+1)*q ≠ 0)]
  ring

end Lp.Diagonal
end
