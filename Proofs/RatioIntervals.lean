import RatioEuler
import LogPolynomial

/-! Lines 1963–1966. Enclose the exponential directly at the logarithmic ratio. -/
noncomputable section
open Set Real
namespace Lp.Numerical
variable {j : ℕ} {q a b : ℝ}
def mainTerm (t : ℝ) := (9/2+t)*log (1+t/5) + 1/(12*(5+t))
def lowTerm (t : ℝ) := (9/2+t)*lower t + 1/(12*(5+t))
def highTerm (t : ℝ) := (9/2+t)*upper t + 1/(12*(5+t))

theorem R_eq (hq : 0 ≤ q) :
    R (5+q) = (9/2+q)*log 5 + mainTerm q := by
  rw [R,show 5+q=5*(1+q/5) by ring,Real.log_mul (by norm_num) (by positivity)]
  unfold mainTerm
  ring

theorem term_bounds (hq : 0 ≤ q) : lowTerm q ≤ mainTerm q ∧ mainTerm q ≤ highTerm q := by
  unfold lowTerm mainTerm highTerm
  exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left (log_bounds hq).1 (by positivity)) _,
    add_le_add_right (mul_le_mul_of_nonneg_left (log_bounds hq).2 (by positivity)) _⟩

def lo (q : ℝ) (j : ℕ) := lowTerm (j*q) - j*highTerm q +
  ((j:ℝ)-1)/60 - (j:ℝ)*((j:ℝ)-1)/2*q^2/(30*5^5)
def hi (q : ℝ) (j : ℕ) := highTerm (j*q) - j*lowTerm q + ((j:ℝ)-1)/60

theorem log_m_bounds (hj : 2 ≤ j) (hj' : j ≤ 5) (hq : 0 < q) (hq' : q < 1/4) :
    lo q j < log (m q j/P q j) ∧ log (m q j/P q j) < hi q j := by
  have h := error_bounds_full hj hj' hq (by linarith)
  have hn : 0 ≤ (j:ℝ) := by positivity
  have h₁ := term_bounds hq.le
  have h₂ := term_bounds (by positivity : 0 ≤ (j:ℝ)*q)
  have he : delta R j q = mainTerm (j*q) - j*mainTerm q + ((j:ℝ)-1)/60 := by
    rw [delta,R_eq hq.le,R_eq (by positivity : 0 ≤ (j:ℝ)*q),R]
    ring
  rw [he] at h
  unfold lo hi
  constructor <;> linarith only [h.1,h.2,h₂.1,h₂.2,
    mul_le_mul_of_nonneg_left h₁.1 hn,mul_le_mul_of_nonneg_left h₁.2 hn]

def expLo (x : ℝ) := expFive x
def expHi (x : ℝ) := expFive x+x^6/360

theorem exp_at (ha : 0 < a) (ha' : a < 1/2) :
    expLo a < exp a ∧ exp a < expHi a := by
  have h := exp_fifth ha ha'
  unfold expLo expHi
  constructor <;> linarith [h.1,h.2]

theorem manuscript_log2 : 0.693147 < log 2 ∧ log 2 < 0.693148 := by
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem check_m (hj : 2 ≤ j) (hj' : j ≤ 5) (hq : 0 < q) (hq' : q < 1/4)
    (hl : 0 < lo q j)
    (h1 : a ≤ P q j * expLo (lo q j))
    (h2 : P q j * expHi (hi q j) ≤ b) :
    a < m q j ∧ m q j < b := by
  have h := log_m_bounds hj hj' hq hq'
  have hp := P_pos hq.le j
  have hm := div_pos (m_pos hq.le j) hp
  have hv := numerical_log_range hj hj' hq hq'
  have he := exp_at hv.1 ((hv.2.1.trans hv.2.2).trans (by norm_num : (5:ℝ)/32 < 1/2))
  have h₁ : expLo (lo q j) < exp (log (m q j/P q j)) := by
    refine lt_of_le_of_lt ?_ he.1
    unfold expLo expFive
    gcongr
    exact h.1.le
  have h₂ : exp (log (m q j/P q j)) < expHi (hi q j) := by
    refine lt_of_lt_of_le he.2 ?_
    have hv' := hv.1
    unfold expHi expFive
    gcongr <;> exact h.2.le
  rw [Real.exp_log hm] at h₁ h₂
  constructor
  · refine h1.trans_lt ?_
    rw [mul_comm]; exact (lt_div_iff₀ hp).mp h₁
  · apply lt_of_lt_of_le _ h2
    rw [mul_comm]; exact (div_lt_iff₀ hp).mp h₂

theorem check_power (hq : 0 < q) (hu : q*0.693148 < 1/2)
    (h1 : a ≤ expLo (q*0.693147))
    (h2 : expHi (q*0.693148) ≤ b) :
    a < (2:ℝ)^q ∧ (2:ℝ)^q < b := by
  have hl := mul_lt_mul_of_pos_left manuscript_log2.1 hq
  have hr := mul_lt_mul_of_pos_left manuscript_log2.2 hq
  rw [Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2)]
  have hpos : 0 < q * log 2 := lt_trans (by positivity) hl
  have he := exp_at hpos (hr.trans hu)
  constructor
  · refine h1.trans_lt (lt_of_le_of_lt ?_ he.1)
    unfold expLo expFive
    gcongr
  refine (he.2.trans_le (show expHi (q*log 2) ≤ expHi (q*0.693148) by
    unfold expHi expFive
    gcongr)).trans_le h2

end Lp.Numerical
end
#print axioms Lp.Numerical.check_m
#print axioms Lp.Numerical.check_power
