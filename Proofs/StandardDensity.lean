import MomentSign
import LogDerivative

/-! Section 6. The derivative of the actual standardized exponential
density, including the value x=0. The normalization is expressed via W₂. -/
noncomputable section
open Set Real Filter Topology MeasureTheory
namespace Lp.Diagonal
variable {q : ℝ}

def logNormal (q : ℝ) := Real.log (W 2 q) + q * Real.log 2 - Real.log (2*√Real.pi)
def slopeC (q : ℝ) := 3*q*Bounds.S (2*q) (q^2)
def slopeSigma (q : ℝ) := deriv (fun r => Real.log (sigma r)) q
def powerCoord (q y : ℝ) := (sigma q * √y) ^ (1/q)
def g (q x : ℝ) := Real.exp (logNormal q - powerCoord q (x^2))
def dg (q x : ℝ) := deriv (fun r => g r x) q

theorem sigma_pos (hq : 0 < q) : 0 < sigma q :=
  Real.sqrt_pos.mpr (div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hq))

theorem sigma_diff (hq : 0 < q) :
    DifferentiableAt ℝ (fun r => Real.log (sigma r)) q := by
  have hG (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ Gamma x := by
    apply Real.differentiableAt_Gamma
    intro k
    exact ne_of_gt (lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg k)) hx)
  have h₁ : DifferentiableAt ℝ (fun r : ℝ => Gamma (3*r)) q :=
    (hG (3*q) (by positivity)).comp q (f := fun r => 3*r) (by fun_prop)
  have h₂ := Gamma_pos_of_pos hq
  have h₃ := Gamma_pos_of_pos (show 0 < 3*q by positivity)
  exact ((h₁.div (hG q hq) h₂.ne').sqrt (div_pos h₃ h₂).ne').log (sigma_pos hq).ne'

theorem slopeC_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) : 0 < slopeC q := by
  have ht := hq.1
  have hs := (Bounds.series_sum (x := 2*q) (y := q^2) (by positivity)
    (by nlinarith [hq.2])).1
  have hp (i : ℕ) : 0 < Bounds.summand (2*q) (q^2) i := by
    unfold Bounds.summand
    apply one_div_pos.mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  exact mul_pos (by positivity) (hs.tsum_pos (fun i => (hp i).le) 0 (hp 0))

theorem normal_derivative (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt logNormal (slopeC q) q := by
  have hd := ((log_deriv_full hq).add ((hasDerivAt_id' q).mul_const (Real.log 2))).sub_const
    (Real.log (2*√Real.pi))
  simpa only [one_mul,sub_add_cancel,slopeC,logNormal] using hd

theorem power_zero (hq : 0 < q) : powerCoord q 0 = 0 := by
  simp only [powerCoord,Real.sqrt_zero,mul_zero,Real.zero_rpow (one_div_pos.mpr hq).ne']

theorem power_cont (hq : 0 < q) : Continuous (powerCoord q) :=
  (continuous_const.mul Real.continuous_sqrt).rpow_const (fun _ => Or.inr (one_div_pos.mpr hq).le)

theorem power_increases (hq : 0 < q) : StrictMonoOn (powerCoord q) (Ici 0) := by
  intro x hx y _ hxy
  exact Real.rpow_lt_rpow (mul_nonneg (sigma_pos hq).le (Real.sqrt_nonneg _))
    (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hx hxy) (sigma_pos hq)) (one_div_pos.mpr hq)

theorem power_unbounded (hq : 0 < q) : Tendsto (powerCoord q) atTop atTop :=
  (tendsto_rpow_atTop (one_div_pos.mpr hq)).comp (f := fun y => sigma q * √y) (by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop ((b/sigma q)^2)] with y hy
    rw [mul_comm, ← div_le_iff₀ (sigma_pos hq)]
    exact Real.le_sqrt_of_sq_le hy)

theorem power_derivative (hq : 0 < q) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (fun r => powerCoord r y)
      (powerCoord q y * (slopeSigma q - Real.log (powerCoord q y)) / q) q := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [power_zero hq,zero_mul,zero_div]
    apply (hasDerivAt_const q (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hq] with r hr
    exact power_zero hr
  let L := fun r => (Real.log (sigma r) + Real.log (√y))/r
  have hL (r : ℝ) (hr : 0 < r) : powerCoord r y = Real.exp (L r) := by
    unfold powerCoord L
    rw [Real.rpow_def_of_pos (mul_pos (sigma_pos hr) (Real.sqrt_pos.mpr hy)),
      Real.log_mul (sigma_pos hr).ne' (Real.sqrt_pos.mpr hy).ne',mul_one_div]
  have hd := (((sigma_diff hq).hasDerivAt.add_const (Real.log (√y))).div
    (hasDerivAt_id' q) hq.ne').exp
  have he : powerCoord q y * (slopeSigma q - Real.log (powerCoord q y)) / q =
      Real.exp (L q) * ((slopeSigma q * q - (Real.log (sigma q) + Real.log (√y)) * 1) / q^2) := by
    rw [hL q hq,Real.log_exp]
    unfold L
    field_simp
  rw [he]
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hq] with r hr
  exact hL r hr

theorem dg_formula (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    dg q x = g q x / q * score (slopeSigma q) (q*slopeC q) (powerCoord q (x^2)) := by
  have hd := ((normal_derivative hq).sub (power_derivative hq.1 (sq_nonneg x))).exp
  simp only [Pi.sub_apply] at hd
  unfold dg
  rw [show (fun r => g r x) = (fun r => Real.exp (logNormal r - powerCoord r (x^2))) from rfl,
      hd.deriv]
  have := hq.1
  unfold score g
  field_simp
  ring

theorem dg_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) : Continuous (dg q) := by
  rw [funext (dg_formula hq)]
  have hc := (power_cont hq.1).comp (show Continuous (fun x : ℝ => x^2) by fun_prop)
  exact (((continuous_const.sub hc).rexp).div_const q).mul ((score_cont _ _).comp hc)

end Lp.Diagonal
end
