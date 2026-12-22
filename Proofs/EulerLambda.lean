import MaximalSections
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

noncomputable section
open Set Filter Topology Real
namespace Lp

/-!
### The second Euler identity of Lemma 6.2

The finite Euler products are combined at the logarithmic level.
The coefficients of both log n and log n! cancel before taking the limit.
-/

def lambdaZero (q : ℝ) :=
  (2 : ℝ) ^ (-(1-2*q)) *
    (Real.Gamma (3*q) * Real.Gamma (2-q) / (Real.Gamma (1+q))^2)

theorem lambdaZero_pos {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) (1/2)) : 0 < lambdaZero q := by
  have hq₀ := hq.1
  have ha := Real.Gamma_pos_of_pos (show 0 < 3*q by positivity)
  have hb := Real.Gamma_pos_of_pos (show 0 < 2-q by linarith [hq.2])
  have hc := Real.Gamma_pos_of_pos (show 0 < 1+q by positivity)
  unfold lambdaZero
  positivity

namespace EulerLambda

open Real.BohrMollerup

theorem euler_factor {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) (1/2)) (k : ℕ) :
    Bounds.eulerTerm q k =
      (2 * Real.log (1+q+k) - Real.log (3*q+k) - Real.log (2-q+k)) / (1-2*q) := by
  have hq₀ := hq.1
  have ha : 0 < 3*q+k := by positivity
  have hb : 0 < 2-q+k := by linarith [hq.2, Nat.cast_nonneg (α := ℝ) k]
  have hc : 0 < 1+q+k := by positivity
  have he : 1 - (1-2*q)^2 / ((k : ℝ) + 1 + q)^2 =
      ((3*q+k)*(2-q+k)) / (1+q+k)^2 := by
    rw [show (k : ℝ)+1+q = 1+q+k by ring, eq_div_iff (by positivity : (1+q+k)^2 ≠ 0),
      sub_mul, div_mul_cancel₀ _ (by positivity : (1+q+k)^2 ≠ 0)]
    ring
  rw [Bounds.eulerTerm, he, Real.log_div (mul_pos ha hb).ne' (by positivity),
    Real.log_mul ha.ne' hb.ne', Real.log_pow]
  push_cast
  ring

theorem euler_finite {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) (1/2)) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), Bounds.eulerTerm q k) =
    (logGammaSeq (3*q) n + logGammaSeq (2-q) n - 2*logGammaSeq (1+q) n) / (1-2*q) := by
  simp_rw [euler_factor hq]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold logGammaSeq
  ring

theorem log_ratio_sum {q : ℝ} (hq : q ∈ Ico (4/17 : ℝ) (1/2)) :
    (Real.log (Real.Gamma (3*q)) + Real.log (Real.Gamma (2-q))
      - 2*Real.log (Real.Gamma (1+q))) / (1-2*q) = ∑' k, Bounds.eulerTerm q k := by
  have hqr : q ∈ Ioo (0 : ℝ) (1/2) := ⟨by linarith [hq.1], hq.2⟩
  have hq₀ := hqr.1
  have ha := tendsto_log_gamma (show 0 < 3*q by positivity)
  have hb := tendsto_log_gamma (show 0 < 2-q by linarith [hq.2])
  have hc := tendsto_log_gamma (show 0 < 1+q by positivity)
  have hlim := ((ha.add hb).sub (hc.const_mul 2)).div_const (1-2*q)
  have hs := ((Bounds.euler_series_lt hq.1 hq.2).1.hasSum.tendsto_sum_nat).comp
    (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hlim
    (hs.congr' (Eventually.of_forall fun n => euler_finite hqr n))

end EulerLambda

theorem log_lambdaZero {q : ℝ} (hq : q ∈ Ico (4/17 : ℝ) (1/2)) :
    Real.log (lambdaZero q) / (1 - 2*q) + Real.log 2 = ∑' k, Bounds.eulerTerm q k := by
  have hq₀ : 0 < q := by linarith [hq.1]
  have ha := Real.Gamma_pos_of_pos (show 0 < 3*q by positivity)
  have hb := Real.Gamma_pos_of_pos (show 0 < 2-q by linarith [hq.2])
  have hc := Real.Gamma_pos_of_pos (show 0 < 1+q by positivity)
  have hα : 0 < 1-2*q := by linarith [hq.2]
  rw [← EulerLambda.log_ratio_sum hq, lambdaZero,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow two_pos,
    Real.log_div (mul_pos ha hb).ne' (by positivity), Real.log_mul ha.ne' hb.ne',
    Real.log_pow]
  push_cast
  rw [← eq_sub_iff_add_eq, div_eq_iff hα.ne', sub_mul, div_mul_cancel₀ _ hα.ne']
  ring

theorem lambdaZero_lt_one {q : ℝ} (hq : q ∈ Ico (4/17 : ℝ) (1/2)) :
    lambdaZero q < 1 :=
  Bounds.lambda_lt_one hq.1 hq.2 (lambdaZero_pos ⟨by linarith [hq.1], hq.2⟩)
    (log_lambdaZero hq)

theorem lambdaZero_formula (q : ℝ) :
    lambdaZero q = (2 : ℝ) ^ (-(1-2*q)) * (Real.Gamma (1+q-(1-2*q)) *
      Real.Gamma (1+q+(1-2*q)) / (Real.Gamma (1+q))^2) := by
  rw [lambdaZero, show 1+q-(1-2*q) = 3*q by ring, show 1+q+(1-2*q) = 2-q by ring]

end Lp
end
