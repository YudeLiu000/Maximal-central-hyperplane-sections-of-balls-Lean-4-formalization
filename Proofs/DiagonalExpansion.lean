import MainTheorem
import MainPart
import QuadraticMain

/-! # The uniform first-order expansion on the entire parameter interval -/
noncomputable section
open Set Real Filter Topology Asymptotics
namespace Lp.Appendix
open Lp.Arc.Fourier

variable {n : ℕ} {q : ℝ}

private theorem geometric (hn : 4 ≤ n) :
    (n:ℝ)^3*(2/9)^(n-4) ≤ 64 := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn₀ : (4:ℝ) ≤ n := by exact_mod_cast hn
    have h : ((n:ℝ)+1)^3*(2/9) ≤ (n:ℝ)^3 := by
      have ha := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1)
        (by linarith : (n:ℝ)+1 ≤ 5/4*n) 3
      linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]
    rw [show n+1-4 = n-4+1 by omega,Nat.cast_succ,pow_succ' (2/9:ℝ),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans ih

private theorem first_error (hq : q ∈ Ioo (0:ℝ) (1/2)) (hn : 4 ≤ n) :
    |1 - diagonalMain q n - A (theta q)/(n:ℝ)| ≤ theta q/(n:ℝ)^2 := by
  obtain ⟨h₁,h₂⟩ := mainpart hq (show 3 ≤ n by omega)
  have hn₀ : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  have hn₁ : 0 < (n:ℝ)-1 := by linarith
  have hθ := (theta_range hq).1
  rw [← main_identity q (by omega : 0 < n)] at h₁ h₂
  rw [abs_le]
  constructor
  · have h : 315*(theta q)^3/(512*(n:ℝ)^3) ≤ theta q/(n:ℝ)^2 := by
      field_simp
      nlinarith [(theta_range hq).2]
    linarith only [h,h₁]
  have h : A (theta q)/((n:ℝ)-1) - A (theta q)/(n:ℝ) ≤ theta q/(n:ℝ)^2 := by
    unfold A
    field_simp
    linarith
  linarith only [h,h₂]

/-- The strict chain for the fourth tail, before taking the uniform big-O bound. -/
theorem fourth_gap (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    0 ≤ W 4 q - diagonalMain q 4 ∧ W 4 q - diagonalMain q 4 < 1 - diagonalMain q 4 ∧
    1 - diagonalMain q 4 < theta q/8 := by
  have hu := (mainpart hq (by norm_num : 3 ≤ 4)).2
  have hv := (wn.2 q hq).2.1 4 (by decide)
  have he := even_remainder hq (by norm_num : 4 ≤ 4) (by decide)
  rw [← main_identity q (by norm_num : 0 < 4)] at hu he
  norm_num [A] at hu
  exact ⟨sub_nonneg.mpr he,sub_lt_sub_right hv _,by linarith only [hu]⟩

private theorem tail_error (hq : q ∈ Ioo (0:ℝ) (1/2)) (hn : 4 ≤ n) :
    |W n q - diagonalMain q n| ≤ 8*theta q/(n:ℝ)^2 := by
  have hθ := (theta_range hq).1
  have hn₀ : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  obtain ⟨_,h₁,h₂⟩ := fourth_gap hq
  have ht := (h₁.trans h₂).le
  have hs : √((n:ℝ)/4) ≤ (n:ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨hn'.le,by nlinarith⟩
  refine (main_error hq hn).trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (by positivity)) (by positivity)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (geometric hn) hθ.le]

theorem diagonal_uniform (hq : q ∈ Ioo (0:ℝ) (1/2)) (hn : 4 ≤ n) :
    |1 - W n q - A (theta q)/(n:ℝ)| ≤ 9*theta q/(n:ℝ)^2 := by
  have h := abs_sub (1-diagonalMain q n-A (theta q)/(n:ℝ)) (W n q-diagonalMain q n)
  rw [show 1-diagonalMain q n-A (theta q)/(n:ℝ)-(W n q-diagonalMain q n) =
    1-W n q-A (theta q)/(n:ℝ) by ring] at h
  exact h.trans ((add_le_add (first_error hq hn) (tail_error hq hn)).trans_eq (by ring))

end Lp.Appendix
end
#print axioms Lp.Appendix.diagonal_uniform
