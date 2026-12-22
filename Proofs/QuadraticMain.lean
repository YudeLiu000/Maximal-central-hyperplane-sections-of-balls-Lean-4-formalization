import QuadraticLobe
import MainPart

/-! # First-lobe estimate with quadratic error, integrated against gamma moments -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Appendix Quadratic

variable {q y : ℝ} {n : ℕ}

theorem comparison_quadratic (hq : q ∈ Ioo (0:ℝ) (1/2)) (hl : 10/27 < theta q)
    (hy : 0 < y) :
    1 - 2/√π * comparison q (rho q) y ≤ A (theta q)*y + 15*beta (theta q)*y^2/4 := by
  let a := theta q * y/4
  let b := beta (theta q)*y^2
  let f := fun t => gammaMonomial 0 t - a*gammaMonomial 1 t - b*gammaMonomial 2 t
  have h₀ := gammaMonomial_int 0
  have h₁ := (gammaMonomial_int 1).const_mul a
  have h₂ := (gammaMonomial_int 2).const_mul b
  have hg : IntegrableOn (fun t => gammaMonomial 0 t * lensRatio q y t) (Ioi 0) := by
    refine ((lens_int hq hy).div_const (√2)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change exp (-t)*lens q y t / √2 = _
    rw [lens_gamma hy ht,mul_div_cancel_left₀ _ (by positivity : (√2:ℝ) ≠ 0)]
  have h : (∫ t in Ioi (0:ℝ), f t) ≤
      ∫ t in Ioi (0:ℝ), gammaMonomial 0 t * lensRatio q y t := by
    refine integral_mono_ae ((h₀.sub h₁).sub h₂) hg ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change f t ≤ gammaMonomial 0 t * lensRatio q y t
    have ht' : 0 < t := ht
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (inverse_lobe_quadratic hq hl (mul_pos hy ht'))
      (show 0 ≤ gammaMonomial 0 t by unfold gammaMonomial; positivity))
    unfold f gammaMonomial a b Q poly
    ring
  have hi := integral_sub (h₀.sub h₁) h₂
  simp only [Pi.sub_apply] at hi
  unfold f at h
  rw [hi,integral_sub h₀ h₁,integral_const_mul,integral_const_mul] at h
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ 2/√π by positivity)
  rw [gamma_layer hq hy]
  unfold gammaMean Lp.Appendix.A
  unfold a b at he
  obtain ⟨h0,h1,h2,_⟩ := gamma_moments
  unfold gammaMean at h0 h1 h2
  simp only [mul_one] at h0
  simp_rw [show ∀ t : ℝ, gammaMonomial 0 t * t = gammaMonomial 1 t by
    intro t; simp [gammaMonomial]] at h1
  simp_rw [show ∀ t : ℝ, gammaMonomial 0 t * t^2 = gammaMonomial 2 t by
    intro t; simp [gammaMonomial]] at h2
  linarith only [he,h0,congrArg (theta q*y * ·) h1,congrArg (beta (theta q)*y^2 * ·) h2]

theorem main_quadratic (hq : q ∈ Ioo (0:ℝ) (1/2)) (hl : 10/27 < theta q)
    (hn : 0 < n) :
    1 - FourierTail.main (chi q) (rho q) n ≤
      A (theta q)/(n:ℝ) + 15*beta (theta q)/(4*(n:ℝ)^2) := by
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← main_identity q hn]
  refine (comparison_quadratic hq hl (one_div_pos.mpr hn₀)).trans_eq ?_
  ring

theorem even_remainder (hq : q ∈ Ioo (0:ℝ) (1/2)) (hn : 4 ≤ n) (he : Even n) :
    FourierTail.main (chi q) (rho q) n ≤ W n q := by
  rw [← sub_nonneg,(first_data hq).difference hn]
  exact mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => he.pow_nonneg _)

theorem uniform_of_tail (hq : q ∈ Ioo (0:ℝ) (1/2)) (hl : 10/27 < theta q)
    (hn : 6 ≤ n)
    (ht : (n:ℝ)^2 * |W n q - FourierTail.main (chi q) (rho q) n| ≤
      if n = 6 then (9:ℝ)/1000 else (1:ℝ)/400) :
    |A (theta q)/(1-W n q) - (n:ℝ)| < 1/8 := by
  refine uniform_bound (by exact_mod_cast hn) hl (theta_range hq).2
    (mainpart hq (by omega : 3 ≤ n)).1 (main_quadratic hq hl (by omega : 0 < n)) ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
      (ht.trans (by split <;> norm_num))
  by_cases h : Even n
  · apply le_trans _ (by norm_num : (0:ℝ) ≤ 1/400)
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (sub_nonpos.mpr (even_remainder hq (by omega) h))
  have h6 : n ≠ 6 := by rintro rfl; exact h (by decide)
  rw [if_neg h6,abs_sub_comm] at ht
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans ht

end Lp.Arc.Fourier
end
#print axioms Lp.Arc.Fourier.main_quadratic
#print axioms Lp.Arc.Fourier.uniform_of_tail
