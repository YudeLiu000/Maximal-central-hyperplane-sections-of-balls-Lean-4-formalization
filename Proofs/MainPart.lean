import DiagonalLayer
import ChordZero

/-! # Two-sided estimates for the diagonal first-lobe integral in the Appendix -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail

variable {q : ℝ} {n : ℕ}

theorem main_identity (q : ℝ) (hn : 0 < n) :
    diagonalMain q n = FourierTail.main (chi q) (rho q) n := by
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : 2 / √π * (√(2*(1/(n:ℝ))))⁻¹ = FourierTail.coeff n := by
    unfold FourierTail.coeff
    have h₁ : 0 < π := Real.pi_pos
    have h₂ : 0 < 2 * (1/(n:ℝ)) := by positivity
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,div_pow,inv_pow,Real.sq_sqrt h₁.le,Real.sq_sqrt h₂.le,
      Real.sq_sqrt (by positivity)]
    field_simp
  unfold diagonalMain comparison FourierTail.main
  rw [← mul_assoc,he, one_div_one_div]
  simp_rw [Real.rpow_natCast]

theorem mainpart (hq : q ∈ Ioo (0:ℝ) (1/2)) (hn : 3 ≤ n) :
    Lp.Appendix.A (theta q)/(n:ℝ) - 315*(theta q)^3/(512*(n:ℝ)^3)
      ≤ 1 - FourierTail.main (chi q) (rho q) n ∧
    1 - FourierTail.main (chi q) (rho q) n < Lp.Appendix.A (theta q)/((n:ℝ)-1) := by
  rw [← main_identity q (show 0 < n by omega)]
  exact ⟨mainpart_lower hq hn, comparison_lower_n hq hn⟩

theorem first_data (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    FourierTail.Data q (chi q) (rho q) := by
  refine standard_data hq (first_zero hq).1 ?_ (diagonal_inversion hq)
  intro t ht
  exact (chi_oscillation hq (le_of_lt ht)).trans (by nlinarith [lam_sq])

theorem main_error (hq : q ∈ Ioo (0:ℝ) (1/2)) (hn : 4 ≤ n) :
    |W n q - diagonalMain q n| ≤ √((n:ℝ)/4) * (2/9)^(n-4) * (W 4 q - diagonalMain q 4) := by
  rw [main_identity q (show 0 < n by omega), main_identity q (by norm_num : 0 < 4)]
  exact (first_data hq).error n hn

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.mainpart
#print axioms Lp.Arc.Fourier.main_error

