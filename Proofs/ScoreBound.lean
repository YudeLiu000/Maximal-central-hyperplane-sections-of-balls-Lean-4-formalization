import DiagonalDensity
import TestDensity
import ScoreInt

/-! Domination of each differentiated factor of the normalized product. -/
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Lp.Density
open Diagonal LogDerivative

variable {n m : ℕ} {q : ℝ}

def factorScore (q u : ℝ) :=
  score (slopeSigma q) (q*slopeC q) (powerCoord q (u^2)) / q

theorem dg_score (hq : q ∈ Ioo (0:ℝ) (1/2)) (u : ℝ) :
    dg q u = factorScore q u * g q u := by
  rw [dg_formula hq]
  unfold factorScore
  ring

theorem score_bound {A B z t : ℝ} (hz : 0 ≤ z) (ht : z ≤ t) :
    |score A B z| ≤ (1 + |A| + |B|) * (1 + t^2) := by
  have hz₁ : z ≤ 1 + t^2 := by nlinarith [sq_nonneg (t-1)]
  have hlog : |z * log z| ≤ 1 + t^2 := by
    rcases hz.eq_or_lt with h|h
    · rw [← h, zero_mul, abs_zero]
      positivity
    rw [abs_mul, abs_of_pos h]
    rcases le_total 1 z with h₁|h₁
    · rw [abs_of_nonneg (Real.log_nonneg h₁)]
      nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) hz]
    · rw [abs_of_nonpos (Real.log_nonpos hz h₁), ← Real.log_inv]
      have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr h)) hz
      rw [mul_sub, mul_inv_cancel₀ h.ne'] at h₂
      nlinarith [sq_nonneg t]
  have hA : |A*z| ≤ |A| * (1+t^2) := by
    rw [abs_mul, abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_left hz₁ (abs_nonneg _)
  unfold score
  refine (abs_add_le _ _).trans ?_
  have hb := abs_sub (z * log z) (A*z)
  nlinarith [mul_nonneg (abs_nonneg B) (sq_nonneg t)]

theorem slope_eq (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    slopeC q = slopeSigma q - psi (q+1) := by
  have hq₀ := hq.1
  rw [sigma_slope hq₀, psi_succ hq₀]
  apply mul_left_cancel₀ hq₀.ne'
  rw [normal_slope hq]
  field_simp
  ring

theorem local_bounds (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ r in 𝓝 q,
      r ∈ Ioo (0:ℝ) (1/2) ∧ b ≤ sigma r ∧ r ≥ q/2 ∧
      1 + |slopeSigma r| + |r * slopeC r| ≤ B ∧ exp (logNormal r) ≤ B := by
  let c := |psi (q/2)| + |psi 2|
  have hc : 0 ≤ c := by unfold c; positivity
  have hb := sigma_pos hq.1
  have hs : ContinuousAt sigma q := by
    have he := (sigma_diff hq.1).continuousAt.rexp
    apply he.congr
    filter_upwards [lt_mem_nhds hq.1] with r hr
    exact Real.exp_log (sigma_pos hr)
  refine ⟨sigma q / 2, 1 + 6*c + exp (logNormal q), half_pos hb, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhds (half_lt_self hq.1) hq.2,
    hs.eventually (lt_mem_nhds (half_lt_self hb)),
    (normal_derivative hq).continuousAt.rexp.eventually
      (gt_mem_nhds (show exp (logNormal q) < 1 + 6*c + exp (logNormal q) by linarith))]
      with r hr hrb hry
  have hr' : r ∈ Ioo (0:ℝ) (1/2) := ⟨(half_pos hq.1).trans hr.1, hr.2⟩
  refine ⟨hr', le_of_lt hrb, hr.1.le, ?_, le_of_lt hry⟩
  have hp (s : ℝ) (hl : q/2 ≤ s) (hu : s ≤ 2) : |psi s| ≤ c := by
    have hv : s ∈ Ioi (0:ℝ) := (half_pos hq.1).trans_le hl
    have h₁ := psi_mono (show q/2 ∈ Ioi (0:ℝ) from half_pos hq.1) hv hl
    have h₂ := psi_mono hv (show (2:ℝ) ∈ Ioi (0:ℝ) by norm_num) hu
    unfold c
    rw [abs_le]
    constructor <;> linarith [le_abs_self (psi 2), neg_le_abs (psi (q/2)),
      abs_nonneg (psi 2), abs_nonneg (psi (q/2))]
  have hr₀ := hr'.1
  have hr₁ := hr'.2
  have h₁ := hp r hr.1.le (by linarith)
  have h₂ := hp (3*r) (by linarith [hr.1]) (by linarith)
  have h₃ := hp (r+1) (by linarith [hr.1]) (by linarith)
  have hσ : |slopeSigma r| ≤ 2*c := by
    rw [sigma_slope hr₀, abs_le]
    rw [abs_le] at h₁ h₂
    constructor <;> linarith
  have hd : |slopeC r| ≤ 3*c := by
    rw [slope_eq hr']
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul, abs_of_pos hr₀]
  nlinarith [Real.exp_pos (logNormal q), mul_le_mul_of_nonneg_left hd hr₀.le]

end Lp.Density
end
