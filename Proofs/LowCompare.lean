import LowFormulas
import SmallEndpoints
noncomputable section
open Set Real
namespace Lp.Low
open Overlap (J)
variable {p : ℝ}

theorem m_numerical (p : ℝ) (n : ℕ) : m p n = Numerical.m (1/p) n := by
  rw [m,Numerical.m,J,show (n:ℝ)*(1/p) = n/p by ring, add_comm (1:ℝ) ((n:ℝ)/p),
    add_comm (1:ℝ) (1/p)]

theorem pair_eq (hp : 2 < p) : D p 2 = √2/(2:ℝ)^(1/p) := by
  rw [D,diagonal_identity,planar_pair hp,div_mul_cancel₀ _ (G_pos hp).ne',factor,inv_div]

theorem pair_interval (hp : 2 < p) {a b x y : ℝ} (h : a < (2:ℝ)^(1/p) ∧ (2:ℝ)^(1/p) < b)
    (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (h₁ : (x*b)^2 < 2) (h₂ : 2 < (y*a)^2) :
    x < D p 2 ∧ D p 2 < y := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hb := ha.trans (h.1.trans h.2)
  rw [pair_eq hp,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  exact ⟨(mul_lt_mul_of_pos_left h.2 hx).trans (by nlinarith [Real.sqrt_nonneg (2:ℝ)]),
    lt_trans (by nlinarith [mul_pos hy ha]) (mul_lt_mul_of_pos_left h.1 hy)⟩

theorem lower_D (p : ℝ) (j : ℕ) {x y : ℝ} (hx : 0 < x)
    (h : x < F p j)
    (he : ((2:ℝ)^j * (j.factorial:ℝ) * y)^2 < x^2*((j:ℝ)+1)) : y < D p (j+1) := by
  let c := (2:ℝ)^j * (j.factorial:ℝ)
  have hc : 0 < c := by unfold c;positivity
  have ht : 0 < (j:ℝ)+1 := by positivity
  have h₁ : c*y < x*√((j:ℝ)+1) := by
    have h' : (c*y)^2 < (x*√((j:ℝ)+1))^2 := by
      rw [mul_pow x,Real.sq_sqrt ht.le]
      exact he
    nlinarith [mul_pos hx (Real.sqrt_pos.mpr ht)]
  have h₂ : c/√((j:ℝ)+1)*y < x := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    exact h₁
  exact lt_of_mul_lt_mul_left (h₂.trans h) (by positivity)

theorem upper_D (p : ℝ) (j : ℕ) {x y : ℝ} (hy : 0 < y)
    (h : F p j < x)
    (he : x^2*((j:ℝ)+1) < ((2:ℝ)^j * (j.factorial:ℝ) * y)^2) : D p (j+1) < y := by
  let c := (2:ℝ)^j * (j.factorial:ℝ)
  have hc : 0 < c := by unfold c;positivity
  have ht : 0 < (j:ℝ)+1 := by positivity
  have h₁ : x*√((j:ℝ)+1) < c*y := by
    have h' : (x*√((j:ℝ)+1))^2 < (c*y)^2 := by
      rw [mul_pow x,Real.sq_sqrt ht.le]
      exact he
    nlinarith [mul_pos hc hy]
  have h₂ : x < c/√((j:ℝ)+1)*y := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    exact h₁
  exact lt_of_mul_lt_mul_left (h.trans h₂) (by positivity)

end Lp.Low
end
