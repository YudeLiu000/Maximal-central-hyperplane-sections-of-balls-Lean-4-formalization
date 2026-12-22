import PairExpansion
import DiagonalExpansion

/-! # Uniform error and its inversion at the crossing point -/
noncomputable section
open Set Real Filter Topology Asymptotics
namespace Lp.Appendix
open Lp.Arc.Fourier

variable {pn : ℕ → ℝ} {pInf : ℝ} {n : ℕ}

theorem q_limit (h : Thresholds W pn pInf) :
    Tendsto (fun n => 1/pn n) atTop (𝓝 (1/pInf)) := by
  exact tendsto_const_nhds.div h.limit (by linarith [h.inf_gt_two])

theorem q_cutoff (h : Thresholds W pn pInf) (hn : 3 ≤ n) :
    1/pn n ∈ Ioc (0:ℝ) (4/17) :=
  ⟨one_div_pos.mpr (by linarith [h.gt_two hn]),
   (by rw [div_le_iff₀ (by linarith [h.gt_two hn])]; linarith [h.lower hn])⟩

theorem q_lt (h : Thresholds W pn pInf) (hn : 3 ≤ n) :
    1/pInf < 1/pn n :=
  one_div_lt_one_div_of_lt (by linarith [h.gt_two hn]) (h.bounded hn)

theorem qInf_cutoff (h : Thresholds W pn pInf) :
    1/pInf ∈ Ioc (0:ℝ) (4/17) :=
  ⟨one_div_pos.mpr (by linarith [h.inf_gt_two]),
   (q_lt h (le_refl 3)).le.trans (q_cutoff h (le_refl 3)).2⟩

theorem root_eq (h : Thresholds W pn pInf) :
    W 2 (1/pInf) = 1 :=
  ((h.inf_tie h.inf_gt_two).mpr rfl).symm

theorem root_deriv (h : Thresholds W pn pInf) :
    deriv (W 2) (1/pInf) = -decay (1/pInf) := by
  rw [(pair_deriv (qInf_cutoff h)).deriv,root_eq h,mul_one]

private theorem crossing_error (h : Thresholds W pn pInf) (hn : 4 ≤ n) :
    |1-W 2 (1/pn n)-A (theta (1/pn n))/(n:ℝ)| ≤ 9/(n:ℝ)^2 := by
  have h₃ : 3 ≤ n := by omega
  have hq : 1/pn n ∈ Ioo (0:ℝ) (1/2) :=
    ⟨(q_cutoff h h₃).1,(q_cutoff h h₃).2.trans_lt (by norm_num)⟩
  rw [← (h.tie h₃ (h.gt_two h₃)).mpr rfl]
  exact (diagonal_uniform hq hn).trans (div_le_div_of_nonneg_right
    (by linarith [(theta_range hq).2]) (sq_nonneg _))

theorem crossing_expansion (h : Thresholds W pn pInf) :
    (fun n => 1-W 2 (1/pn n)-A (theta (1/pn n))/(n:ℝ)) =O[atTop]
      (fun n : ℕ => (1/(n:ℝ))^2) := by
  refine isBigO_iff.mpr ⟨9,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  have he := abs_of_nonneg (sq_nonneg (1/(n:ℝ)))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,he]
  exact (crossing_error h hn).trans_eq (by ring)

theorem crossing_order (h : Thresholds W pn pInf) :
    (fun n => W 2 (1/pn n) - W 2 (1/pInf)) =O[atTop] (fun n : ℕ => 1/(n:ℝ)) := by
  refine isBigO_iff.mpr ⟨10,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  have hn₀ : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (0:ℝ) < n := by linarith
  have h₃ : 3 ≤ n := by omega
  have hq : 1/pn n ∈ Ioo (0:ℝ) (1/2) :=
    ⟨(q_cutoff h h₃).1,(q_cutoff h h₃).2.trans_lt (by norm_num)⟩
  have hw := (h.inf_above (h.gt_two h₃)).mpr (h.bounded h₃)
  have he := (abs_le.mp (crossing_error h hn)).2
  have ha : A (theta (1/pn n))/(n:ℝ) ≤ 1/(n:ℝ) :=
    div_le_div_of_nonneg_right (by unfold A; linarith [(theta_range hq).2]) hn₁.le
  have hb : 9/(n:ℝ)^2 ≤ 9/(n:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hn₁ (by nlinarith)
  rw [root_eq h,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hn₁),
    abs_of_neg (sub_neg.mpr hw)]
  rw [show 9/(n:ℝ) = 9*(1/(n:ℝ)) by ring] at hb
  linarith only [he,ha,hb]

theorem q_order (h : Thresholds W pn pInf) :
    (fun n => 1/pn n-1/pInf) =O[atTop] (fun n : ℕ => 1/(n:ℝ)) := by
  have hd := pair_deriv (qInf_cutoff h)
  rw [root_eq h,mul_one] at hd
  have hh := HasDerivAtFilter.isBigO_sub_rev hd (neg_ne_zero.mpr (decay_pos (qInf_cutoff h)).ne')
  exact (hh.comp_tendsto (q_limit h)).trans (crossing_order h)

theorem theta_order (h : Thresholds W pn pInf) :
    (fun n => theta (1/pn n) - theta (1/pInf)) =O[atTop] (fun n : ℕ => 1/(n:ℝ)) := by
  have hd := (theta_differentiable (qInf_cutoff h).1).hasDerivAt
  exact ((HasDerivAtFilter.isBigO_sub hd).comp_tendsto (q_limit h)).trans (q_order h)

theorem theta_error (h : Thresholds W pn pInf) :
    (fun n => A (theta (1/pn n))/(n:ℝ) - A (theta (1/pInf))/(n:ℝ)) =O[atTop]
      (fun n : ℕ => (1/(n:ℝ))^2) := by
  have ht := theta_order h
  have hs := ht.mul (isBigO_refl (fun n : ℕ => 1/(n:ℝ)) atTop)
  exact (hs.const_mul_left (3/8)).congr
    (by intro n; simp only [A]; ring)
    (by intro n; ring)

theorem q_remainder (h : Thresholds W pn pInf) :
    (fun n => W 2 (1/pn n)-1+decay (1/pInf)*(1/pn n-1/pInf)) =O[atTop]
      (fun n : ℕ => (1/(n:ℝ))^2) := by
  refine IsBigO.trans ?_ ((q_order h).pow 2)
  refine isBigO_iff.mpr ⟨1/(1/pInf)+1,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  have he := abs_of_nonneg (sq_nonneg (1/pn n-1/pInf))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,he]
  exact pair_remainder (qInf_cutoff h) (q_cutoff h hn) (q_lt h hn) (root_eq h)

theorem q_expansion (h : Thresholds W pn pInf) :
    (fun n => (1/pn n-1/pInf) - A (theta (1/pInf))/decay (1/pInf)/(n:ℝ)) =O[atTop]
      (fun n : ℕ => (1/(n:ℝ))^2) := by
  have hd := decay_pos (qInf_cutoff h)
  have he := ((crossing_expansion h).add (theta_error h)).add (q_remainder h)
  refine (he.const_mul_left (decay (1/pInf))⁻¹).congr_left ?_
  intro n
  field_simp
  ring

end Lp.Appendix
end
#print axioms Lp.Appendix.q_expansion
