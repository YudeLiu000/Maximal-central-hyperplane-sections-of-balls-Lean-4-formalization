import LowRadii

/-! Gamma recurrence for the factors from the ratio substitution. -/
noncomputable section
open MeasureTheory Filter Set Real
namespace Lp.Low
open Overlap (J)
open Curv
variable {p : ℝ}

def polyWeight (p : ℝ) (h i : ℕ) (r : ℝ) := (p*r^p)^i * r^h

theorem weight_gamma (hp : 2 < p) (h i : ℕ) :
    (∫ r, polyWeight p h i r ∂radii p) = p^i * Gamma (1+h/p+i) := by
  have hp₀ : 0 < p := by linarith
  rw [radii_eq hp]
  calc
    _ = p^(i+1) * ∫ x, wt p 1 (p-1+p*i+h) x ∂posVol := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := hx
      rw [dens,polyWeight,wt,Real.rpow_add hx',Real.rpow_add hx',
        Real.rpow_mul hx'.le,Real.rpow_natCast,Real.rpow_natCast,neg_one_mul,mul_pow,pow_succ]
      ring
    _ = _ := by
      have hr : -1 < p-1+p*i+h := by
        have hl : 0 ≤ p*i := by positivity
        linarith [Nat.cast_nonneg (α := ℝ) h]
      rw [wt_integral hp₀ one_pos hr,Real.one_rpow,pow_succ,
        show (p-1+p*i+h+1)/p = 1+h/p+i by field_simp; ring]
      field_simp

theorem weight_int (hp : 2 < p) (h i : ℕ) : Integrable (polyWeight p h i) (radii p) := by
  have hp₀ : 0 < p := by linarith
  by_contra hn
  have he := weight_gamma hp h i
  rw [integral_undef hn] at he
  exact (mul_pos (pow_pos hp₀ _) (Real.Gamma_pos_of_pos (by positivity))).ne he

def pref (p : ℝ) (h : ℕ) : ℕ → ℝ
  | 0 => 1
  | i+1 => pref p h i * (h + ((i:ℝ)+1)*p)

theorem weight_moment (hp : 2 < p) (h i : ℕ) :
    (∫ r, polyWeight p h i r ∂radii p) = pref p h i * (m p h * J p ^ h) := by
  have hp₀ : 0 < p := by linarith
  induction i with
  | zero =>
    rw [weight_gamma hp,pref,pow_zero,one_mul,one_mul,Nat.cast_zero,add_zero,m,
      div_mul_cancel₀ _ (pow_ne_zero _ (Jpos hp).ne')]
  | succ i ih =>
    rw [weight_gamma hp] at ih
    rw [weight_gamma hp,pref,Nat.cast_succ,← add_assoc,
      Real.Gamma_add_one (by positivity : 1+(h:ℝ)/p+i ≠ 0),mul_right_comm (pref p h i),
      ← ih,pow_succ]
    field_simp
    ring

end Lp.Low
end
