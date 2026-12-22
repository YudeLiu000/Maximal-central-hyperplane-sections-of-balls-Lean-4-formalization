import ZeroComparison
import Oscillation
import MomentConvexity

/-! # The zero and oscillation bounds from Section 4 -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail

variable {q : ℝ}

theorem forty_nine_fortieths (θ : ℝ) :
    (1-θ)*(1+5/2*θ) ≤ 49/40 := by
  nlinarith [sq_nonneg (θ-3/10)]

theorem fourzeros (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    2*π^2 / (3*(2+5*theta q)) ≤ rho q ^ 2 / 2 ∧
    13/4 < 8 / ((1-theta q)*(2+5*theta q)) ∧
    (∃ R : ℝ, profileSlope q R = 0 ∧ (∀ x ∈ Ico 0 R, 0 < profileSlope q x) ∧
      8 / ((1-theta q)*(2+5*theta q)) < R / 2) ∧
    Differentiable ℝ (fun t => t*chi q t) ∧
    (∀ t, |deriv (fun x => x*chi q x) t| ≤ 1) ∧
    1/√21 < 2/9 ∧
    ∀ t, rho q ≤ t → |chi q t| ≤ 1/√21 ∧ t*|chi q t| ≤ min (Lp.Moments.C q) (t-rho q) := by
  obtain ⟨ht,ht'⟩ := theta_range hq
  have hd : 0 < (1-theta q)*(2+5*theta q) := mul_pos (by linarith) (by positivity)
  refine ⟨first_radius_pi hq,?_,?_,chi_mul_differentiable hq,chi_mul_deriv_le hq,?_,?_⟩
  · rw [lt_div_iff₀ hd]
    linarith only [forty_nine_fortieths (theta q)]
  · obtain ⟨R,hR,he,hf,-⟩ := LobeFamily.slope_first hq
    refine ⟨R,he,hf,?_⟩
    have h : 16 / ((1-theta q)*(2+5*theta q)) < R := by
      by_contra! hle
      exact (slope_radius_bound hq R ⟨(sq_nonneg _).trans hR.le,hle⟩).ne' he
    rw [div_lt_iff₀ hd] at h ⊢
    linarith
  · change lam < 2/9
    nlinarith [lam_sq,sq_nonneg (lam-2/9)]
  intro t ht
  rw [← standard_zero_C hq]
  exact ⟨chi_oscillation hq ht,chi_beyond hq ht⟩

end Lp.Arc.Fourier
end

#print axioms Lp.Arc.Fourier.fourzeros