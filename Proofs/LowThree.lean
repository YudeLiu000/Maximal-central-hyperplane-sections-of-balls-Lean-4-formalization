import LowTriangle
import LowWeight

/-! Explicit lower and upper estimates for the triangular correction. -/
noncomputable section
open MeasureTheory Set Real
namespace Lp.Low
open Overlap (J)
variable {p r : ℝ}

theorem weight_val (hp : 2 < p) (h i : ℕ) :
    Val (radii p) (polyWeight p h i) (pref p h i * (m p h * J p ^ h)) :=
  ⟨weight_int hp h i,weight_moment hp h i⟩

theorem tail_int (hp : 2 < p) (i h : ℕ) (hh : h ≤ 4) (a : ℝ) :
    Integrable (fun r => signed p 0 i (cut h) (a*r)) (radii p) := by
  simpa only [zero_add] using (signed_growth hp (cut_grows h hh) 0 i).int hp a 0

theorem L_one (p : ℝ) (n : ℕ) :
    L p (n+1) 1 = (∫ r, signed p 0 n (cut n) (1*r) ∂radii p) / J p^n := by
  simp [L,signed,move]

theorem lower_raw (hp : p ∈ Icc (4997/1000:ℝ) 5) :
    A*pref p 2 2 - (B+C)/p*pref p 2 3 ≤ L p 3 1 / m p 2 := by
  have hp' : 2 < p := by linarith [hp.1]
  have hp₀ : 0 < p := by linarith
  have hj := Jpos hp'
  have hm := m_pos hp' 2
  have h := ((weight_val hp' 2 2).scale A).sub ((weight_val hp' 2 3).scale ((B+C)/p))
  have hi := integral_mono_ae h.int (tail_int hp' 2 2 (by decide) 1)
  rw [h.eq] at hi
  have he : ∀ᵐ r ∂radii p,
      A*polyWeight p 2 2 r - (B+C)/p * polyWeight p 2 3 r ≤ signed p 0 2 (cut 2) (1*r) := by
    filter_upwards [radii_pos hp'] with r hr
    rw [mul_comm 1 r,scale_two hp' hr one_pos.le (by decide)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (tri_low hp hr) (by positivity))
    unfold polyWeight
    field_simp
    exact le_of_eq (by ring)
  rw [L_one p 2,le_div_iff₀ hm,le_div_iff₀ (by positivity : 0 < J p^2)]
  exact (le_of_eq (by ring)).trans (hi he)

theorem upper_raw : L 5 3 1 / m 5 2 ≤
    A*pref 5 2 2 - B/5*pref 5 2 3 + H/50*pref 5 2 4 := by
  have hp : (2:ℝ) < 5 := by norm_num
  have hj := Jpos hp
  have hm := m_pos hp 2
  have h := (((weight_val hp 2 2).scale A).sub ((weight_val hp 2 3).scale (B/5))).add
    ((weight_val hp 2 4).scale (H/50))
  have hi := integral_mono_ae (tail_int hp 2 2 (by decide) 1) h.int
  rw [h.eq] at hi
  have he : ∀ᵐ r ∂radii 5,
      signed 5 0 2 (cut 2) (1*r) ≤ A*polyWeight 5 2 2 r - B/5 * polyWeight 5 2 3 r +
        H/50 * polyWeight 5 2 4 r := by
    filter_upwards [radii_pos hp] with r hr
    rw [mul_comm 1 r,scale_two hp hr one_pos.le (by decide)]
    apply le_trans (mul_le_mul_of_nonneg_left (tri_high hr) (by positivity))
    unfold polyWeight
    exact le_of_eq (by ring)
  rw [L_one 5 2,div_le_iff₀ hm,div_le_iff₀ (by positivity : 0 < J 5^2)]
  apply (hi he).trans
  exact le_of_eq (by ring)

set_option maxHeartbeats 750000 in
theorem L3_upper : 4950 * L 5 3 1 / m 5 2 < 9/10 := by
  rw [mul_div_assoc]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left upper_raw (by norm_num))
  norm_num [A,B,H,pref,triCoeff,coeff,Nat.factorial]

set_option maxHeartbeats 750000 in
theorem L3_lower (hp : p ∈ Icc (4997/1000:ℝ) 5) :
    6/7 < 4950 * L p 3 1 / m p 2 := by
  rw [mul_div_assoc]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (lower_raw hp) (by norm_num))
  have hp₀ : 0 < p := by linarith [hp.1]
  have h₁ : 839/10 ≤ pref p 2 2 := by
    norm_num [pref]
    nlinarith [hp.1]
  have h₂ : pref p 2 3 ≤ 84*17 := by
    norm_num [pref]
    have hh := mul_le_mul (show 2+p ≤ 7 by linarith [hp.2])
      (show 2+2*p ≤ 12 by linarith [hp.2]) (by positivity) (by norm_num)
    have h' := mul_le_mul hh (show 2+3*p ≤ 17 by linarith [hp.2]) (by positivity) (by norm_num)
    norm_num at h'
    exact h'
  have h₃ : pref p 2 3 / p ≤ 286 := (div_le_iff₀ hp₀).mpr (by linarith [hp.1])
  rw [div_mul_eq_mul_div, mul_div_assoc]
  norm_num [A,B,C,triCoeff,coeff,Nat.factorial]
  linarith

end Lp.Low
end
#print axioms Lp.Low.L3_upper
#print axioms Lp.Low.L3_lower
