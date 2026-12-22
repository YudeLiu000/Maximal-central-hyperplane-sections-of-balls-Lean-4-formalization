import RatioEuler
import MomentConvexity

noncomputable section
open Set Real
namespace Lp.Numerical
open Arc.Fourier
variable {q : ℝ}

theorem theta_eq (hq : 0 < q) :
    theta q = 1 - 3*m q 5/(5*(m q 3)^2) := by
  have hg := Gamma_pos_of_pos (show 0 < q+1 by positivity)
  have h₃ := Gamma_pos_of_pos (show 0 < 3*q+1 by positivity)
  simp only [theta,momentRatio,m,Nat.cast_ofNat]
  field_simp

theorem C_sq (hq : 0 ≤ q) : (Moments.C q)^2 = m q 3/3 := by
  have hg := Gamma_pos_of_pos (show 0 < q+1 by positivity)
  have h₃ := Gamma_pos_of_pos (show 0 < 3*q+1 by positivity)
  simp only [Moments.C,m,Nat.cast_ofNat]
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem W_sq (hq : q ∈ Ioo (0:ℝ) (1/2)) : (W 2 q)^2 = π*m q 3/(3*((2:ℝ)^q)^2) := by
  have hq' := hq.1
  have hg := Gamma_pos_of_pos (show 0 < q+1 by positivity)
  have h₃ := Gamma_pos_of_pos (show 0 < 3*q+1 by positivity)
  rw [W_two_eq hq,pairLimitFn,add_comm (1:ℝ) q]
  simp only [m,Nat.cast_ofNat,div_pow,inv_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (by positivity : 0 ≤ Gamma (3*q+1)/(3*Gamma (q+1))),
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2/π)]
  field_simp

theorem manuscript_pi : 3.141592 < π ∧ π < 3.141593 := by
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

theorem W_interval {u v a b x y : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hp : u < (2:ℝ)^q ∧ (2:ℝ)^q < v) (hm : a < m q 3 ∧ m q 3 < b)
    (hu : 0 < u) (ha : 0 < a) (hy : 0 < y)
    (hx' : x^2*(3*v^2) < 3.141592*a)
    (hy' : 3.141593*b < y^2*(3*u^2)) :
    x < W 2 q ∧ W 2 q < y := by
  have hz := W_two_positive hq
  have he := W_sq hq
  have hb := ha.trans (hm.1.trans hm.2)
  have hv := hu.trans (hp.1.trans hp.2)
  have h1 : x^2 < (W 2 q)^2 := by
    rw [he,lt_div_iff₀ (by positivity)]
    apply lt_of_le_of_lt _ (hx'.trans (mul_lt_mul_of_pos_left hm.1
      (by norm_num : 0 < (3.141592:ℝ)) |>.trans
        (mul_lt_mul_of_pos_right manuscript_pi.1 (ha.trans hm.1))))
    gcongr
    exact hp.2.le
  have h2 : (W 2 q)^2 < y^2 := by
    rw [he,div_lt_iff₀ (by positivity)]
    apply lt_of_lt_of_le (((mul_lt_mul_of_pos_left hm.2 Real.pi_pos).trans
      (mul_lt_mul_of_pos_right manuscript_pi.2 hb)).trans hy') _
    gcongr
    exact hp.1.le
  constructor <;> nlinarith

theorem theta_interval {a b c d x y : ℝ} (hq : 0 < q)
    (hm : a < m q 3 ∧ m q 3 < b) (hn : c < m q 5 ∧ m q 5 < d)
    (ha : 0 < a) (hc : 0 < c) (hy : y < 1)
    (hx' : 3*d < (1-x)*(5*a^2))
    (hy' : (1-y)*(5*b^2) < 3*c) :
    x < theta q ∧ theta q < y := by
  rw [theta_eq hq]
  have hp := ha.trans hm.1
  have h₀ : (1-x) > 0 := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (by positivity : 0 ≤ 5*a^2),hn.1,hn.2]
  have hy'₀ : 0 < 1-y := by linarith
  constructor
  · rw [lt_sub_comm,div_lt_iff₀ (by positivity)]
    apply lt_of_lt_of_le (((mul_lt_mul_of_pos_left hn.2 (by norm_num : (0:ℝ) < 3))).trans hx') _
    gcongr
    exact hm.1.le
  · rw [sub_lt_comm,lt_div_iff₀ (by positivity)]
    apply lt_of_le_of_lt _ (hy'.trans (mul_lt_mul_of_pos_left hn.1 (by norm_num)))
    gcongr
    exact hm.2.le

end Lp.Numerical
end
