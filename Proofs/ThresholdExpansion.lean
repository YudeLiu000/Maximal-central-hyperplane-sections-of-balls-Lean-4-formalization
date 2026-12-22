import RootExpansion
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! # Asymptotics of the true geometric crossover exponents -/
noncomputable section
open Set Real Filter Topology Asymptotics
namespace Lp.Appendix
open Lp.Arc.Fourier
variable {pn : ℕ → ℝ} {pInf : ℝ}

def leading (p : ℝ) : ℝ := 3*p^2*theta (1/p) / (-8*deriv (W 2) (1/p))

theorem leading_eq (h : Thresholds W pn pInf) :
    leading pInf = pInf^2 * (A (theta (1/pInf))/decay (1/pInf)) := by
  rw [leading,root_deriv h]
  unfold A
  ring

theorem leading_pos (h : Thresholds W pn pInf) : 0 < leading pInf := by
  have hp : 0 < pInf := by linarith [h.inf_gt_two]
  have hu := qInf_cutoff h
  have hθ := (theta_range ⟨hu.1,hu.2.trans_lt (by norm_num)⟩).1
  have hd := decay_pos hu
  rw [leading_eq h]
  unfold A
  positivity

theorem reciprocal_error (h : Thresholds W pn pInf) :
    (fun n => (pInf-pn n)-pInf^2*(1/pn n-1/pInf)) =O[atTop]
      (fun n : ℕ => (1/(n:ℝ))^2) := by
  refine IsBigO.trans ?_ ((q_order h).pow 2)
  refine isBigO_iff.mpr ⟨pInf^3,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  have hp : 0 < pInf := by linarith [h.inf_gt_two]
  have hpn : 0 < pn n := by linarith [h.gt_two hn]
  have he : (pInf-pn n)-pInf^2*(1/pn n-1/pInf) =
      -(pInf^2*pn n*(1/pn n-1/pInf)^2) := by
    field_simp
    ring
  rw [he,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity),
    abs_of_nonneg (sq_nonneg _),pow_succ pInf 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.bounded hn).le
    (sq_nonneg _)) (sq_nonneg _)

theorem threshold_expansion (h : Thresholds W pn pInf) :
    (fun n => pInf-pn n-leading pInf/(n:ℝ)) =O[atTop] (fun n : ℕ => 1/(n:ℝ)^2) := by
  rw [leading_eq h]
  refine ((reciprocal_error h).add ((q_expansion h).const_mul_left (pInf^2))).congr ?_ ?_
  · intro n
    ring
  intro n
  ring

theorem threshold_equivalent (h : Thresholds W pn pInf) :
    (fun n => pInf-pn n) ~[atTop] (fun n : ℕ => leading pInf/(n:ℝ)) := by
  have hc := leading_pos h
  have hk : (fun n : ℕ => 1/(n:ℝ)^2) =o[atTop] (fun n : ℕ => leading pInf/(n:ℝ)) := by
    refine (isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
      exact fun hz => ((div_pos hc hn₀).ne' hz).elim
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.div_const (leading pInf)
    rw [zero_div] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
    change (n:ℝ)⁻¹/leading pInf = 1/(n:ℝ)^2/(leading pInf/(n:ℝ))
    field_simp
  exact (threshold_expansion h).trans_isLittleO hk

theorem threshold_ratio (h : Thresholds W pn pInf) :
    Tendsto (fun n => (pInf-pn n)/(leading pInf/(n:ℝ))) atTop (𝓝 1) := by
  have hc := leading_pos h
  have hz : ∀ᶠ n : ℕ in atTop, leading pInf/(n:ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (div_pos hc (by exact_mod_cast hn)).ne'
  exact (isEquivalent_iff_tendsto_one hz).mp (threshold_equivalent h)

theorem asymptotic_thresholds :
    ∃ (pn : ℕ → ℝ) (pInf : ℝ), Thresholds W pn pInf ∧ 0 < leading pInf ∧
      ((fun n => pInf-pn n-leading pInf/(n:ℝ)) =O[atTop] (fun n : ℕ => 1/(n:ℝ)^2)) ∧
      ((fun n => pInf-pn n) ~[atTop] (fun n : ℕ => leading pInf/(n:ℝ))) := by
  obtain ⟨pn,pInf,h⟩ := thresholds_proved
  exact ⟨pn,pInf,h,leading_pos h,threshold_expansion h,threshold_equivalent h⟩

/-- The companion uniform estimate for all parameters in the open interval. -/
theorem Bn_uniform {n : ℕ} {q : ℝ} (hn : 48 ≤ n) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    |A (theta q)/(1-W n q)-(n:ℝ)| ≤ 48 := by
  have hn₀ : (48:ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (0:ℝ) < n := by linarith
  have hθ := (theta_range hq).1
  have hw := sub_pos.mpr ((wn.2 q hq).2.1 n (by omega))
  have h := diagonal_uniform hq (by omega : 4 ≤ n)
  have he : |(n:ℝ)*(1-W n q) - A (theta q)| ≤ 9*theta q/(n:ℝ) := by
    rw [show (n:ℝ)*(1-W n q)-A (theta q) = (n:ℝ)*(1-W n q-A (theta q)/(n:ℝ)) by
      rw [mul_sub (n:ℝ) (1-W n q),mul_div_cancel₀ _ hn₁.ne'],abs_mul,abs_of_pos hn₁]
    exact (mul_le_mul_of_nonneg_left h hn₁.le).trans_eq (by field_simp)
  have hs : |(n:ℝ)*(1-W n q)-A (theta q)| ≤ A (theta q)/2 := by
    refine he.trans ?_
    unfold A
    field_simp
    linarith
  rw [show A (theta q)/(1-W n q)-(n:ℝ) =
    (A (theta q)-(n:ℝ)*(1-W n q))/(1-W n q) by field_simp,
    abs_div,abs_of_pos hw,div_le_iff₀ hw,abs_sub_comm]
  refine he.trans ?_
  rw [div_le_iff₀ hn₁]
  unfold A at hs
  linarith only [(abs_le.mp hs).1]

theorem Bn_uniform_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ q ∈ Ioo (0:ℝ) (1/2), |A (theta q)/(1-W n q)-(n:ℝ)| ≤ 48 := by
  filter_upwards [eventually_ge_atTop (48:ℕ)] with n hn
  exact fun _ hq => Bn_uniform hn hq

end Lp.Appendix
end
#print axioms Lp.Appendix.asymptotic_thresholds
#print axioms Lp.Appendix.threshold_ratio
#print axioms Lp.Appendix.Bn_uniform
