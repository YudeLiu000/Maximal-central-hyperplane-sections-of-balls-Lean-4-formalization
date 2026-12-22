import TripleRatio
/-! Algebraic estimates for the uniform bound in the original Appendix.
All decimal constants here are exact rationals. -/
noncomputable section
open Set Real
namespace Lp.Appendix
variable {n θ : ℝ}

def A (θ : ℝ) := 3*θ/8
def beta (θ : ℝ) := (4*θ*(1-θ)/7 - 5*θ^2/8)/12

theorem upper_error (hn : 6 ≤ n) (hθ : 10/27 < θ) (hθ' : θ < 2/5) :
    315*θ^3/(512*n) + 9/1000 < A θ/(8+1/n) := by
  have hn' : 0 < n := by linarith
  have hθ₀ : 0 < θ := by linarith
  have he : θ^3 < (2/5:ℝ)^3 := pow_lt_pow_left₀ hθ' hθ₀.le (by norm_num)
  apply lt_trans (b := (1:ℝ)/60)
  · rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
    linarith
  rw [lt_div_iff₀ (by positivity)]
  unfold A
  have hl := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 6) hn
  linarith

theorem lower_error (hθ : 10/27 < θ) :
    15*beta θ/4 + 1/400 < A θ/8 := by
  have hθ₀ : 0 < θ := by linarith
  have hp : 0 < A θ := by unfold A; positivity
  have hratio : (15*beta θ/4 + 1/400) / A θ =
      10*(1-θ)/21 - 25*θ/48 + 1/(150*θ) := by
    unfold beta A
    field_simp
    ring
  have h₁ : 10*(1-θ)/21 - 25*θ/48 < 485/4536 := by linarith
  have h₂ : 1/(150*θ) < 9/500 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h₃ := (add_lt_add h₁ h₂).trans (by norm_num : (485:ℝ)/4536 + 9/500 < 1/8)
  rw [← hratio,div_lt_iff₀ hp] at h₃
  linarith

theorem uniform_bound {W P : ℝ} (hn : 6 ≤ n) (hθ : 10/27 < θ) (hθ' : θ < 2/5)
    (hmain : A θ/n - 315*θ^3/(512*n^3) ≤ 1-P)
    (hquad : 1-P ≤ A θ/n + 15*beta θ/(4*n^2))
    (htail : n^2*(W-P) ≤ 9/1000) (htail' : n^2*(P-W) ≤ 1/400) :
    |A θ/(1-W)-n| < 1/8 := by
  have hn' : 0 < n := by linarith
  have hn₁ : 0 < n-1/8 := by linarith
  have ha : 0 < A θ := by unfold A; linarith
  have hu : A θ/(n+1/8) < 1-W := by
    have he := upper_error hn hθ hθ'
    have hid : A θ/(8+1/n) = n^2*(A θ/n-A θ/(n+1/8)) := by
      field_simp
      ring
    rw [hid] at he
    have hs := mul_le_mul_of_nonneg_left hmain (sq_nonneg n)
    have heq : n^2*(315*θ^3/(512*n^3)) = 315*θ^3/(512*n) := by field_simp
    apply lt_of_mul_lt_mul_left _ (sq_nonneg n)
    linarith only [hs,he,heq,htail]
  have hl : 1-W < A θ/(n-1/8) := by
    have he := lower_error hθ
    have hn8 : 0 < n * 8 - 1 := by linarith
    have h8n : 0 < 8*n - 1 := by linarith
    have hcmp : A θ/8 < n^2*(A θ/(n-1/8)-A θ/n) := by
      rw [show n^2*(A θ/(n-1/8)-A θ/n) = A θ/8 * (n/(n-1/8)) by field_simp [hn8.ne',h8n.ne',hn₁.ne'];ring]
      exact lt_mul_of_one_lt_right (by positivity) ((one_lt_div hn₁).mpr (by linarith))
    have hs := mul_le_mul_of_nonneg_left hquad (sq_nonneg n)
    have heq : n^2*(15*beta θ/(4*n^2)) = 15*beta θ/4 := by field_simp
    apply lt_of_mul_lt_mul_left _ (sq_nonneg n)
    linarith only [hs,hcmp,heq,htail',he]
  have hw : 0 < 1-W := (div_pos ha (by positivity)).trans hu
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,add_comm,← sub_eq_add_neg,lt_div_iff₀ hw,mul_comm]
    exact (lt_div_iff₀ hn₁).mp hl
  rw [sub_lt_iff_lt_add,add_comm,div_lt_iff₀ hw]
  exact (div_lt_iff₀ (by positivity : 0 < n+1/8)).mp hu |>.trans_eq (mul_comm _ _)

end Lp.Appendix
end
#print axioms Lp.Appendix.uniform_bound
