import LargeEndpoints
import NumericalForm
import MainTheorem
noncomputable section
open Set Real Filter Topology
namespace Lp.Numerical
open Arc.Fourier
theorem W_at0 : 0.9999994567 < W 2 (1/26.2645) ∧ W 2 (1/26.2645) < 0.9999996815 := by
  apply W_interval _ at0_0 at0_3 <;> norm_num [Set.mem_Ioo]

theorem W_at1 : 1.0000002164 < W 2 (1/26.2655) ∧ W 2 (1/26.2655) < 1.0000004412 := by
  apply W_interval _ at1_0 at1_3 <;> norm_num [Set.mem_Ioo]

theorem W_at2 : 0.9747883839 < W 2 (1/10) ∧ W 2 (1/10) < 0.9747887971 := by
  apply W_interval _ at2_0 at2_3 <;> norm_num [Set.mem_Ioo]

theorem theta_at2 : 0.3719463762 < theta (1/10) ∧ theta (1/10) < 0.3719474530 := by
  apply theta_interval _ at2_3 at2_5 <;> norm_num

theorem limit_interval {pn : ℕ → ℝ} {pInf : ℝ} (k : Thresholds W pn pInf) :
    26.2645 < pInf ∧ pInf < 26.2655 :=
  Bounds.limit_interval k (by linarith [W_at0.2]) (by linarith [W_at1.1])

theorem limit_exponent : ∃ pInf : ℝ, 26.2645 < pInf ∧ pInf < 26.2655 ∧
    (∀ p, 2 < p →
      (Tendsto (fun n => sectionVol p (diag n 2) / sectionVol p (diag n n))
        atTop (𝓝 1) ↔ p = pInf)) := by
  obtain ⟨pn,pInf,k⟩ := thresholds_proved
  refine ⟨pInf,(limit_interval k).1,(limit_interval k).2,fun p hp => ?_⟩
  have he : (fun n => sectionVol p (diag n 2) / sectionVol p (diag n n)) =ᶠ[atTop]
      (fun n => W 2 (1/p) / W n (1/p)) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    rw [diagonal_identity n p, ← padding hn hp, div_div_div_cancel_right₀ (scale_pos n hp).ne']
  exact (tendsto_congr' he).trans (k.ratio hp)

theorem theta_p10_strict {p : ℝ} (hp : 10 ≤ p) :
    10/27 < theta (1/p) ∧ theta (1/p) < 2/5 := by
  have hq : 1/p ∈ Ioo (0:ℝ) (1/2) :=
    ⟨one_div_pos.mpr (by linarith),one_div_lt_one_div_of_lt two_pos (by linarith)⟩
  have h := Moments.theta_strict.antitoneOn
    (show 1/p ∈ Icc (0:ℝ) (1/2) from ⟨hq.1.le,hq.2.le⟩)
    (show (1:ℝ)/10 ∈ Icc (0:ℝ) (1/2) by norm_num)
    (one_div_le_one_div_of_le (by norm_num) hp)
  exact ⟨by linarith [theta_at2.1],(theta_range hq).2⟩

theorem theta_p10 {p : ℝ} (hp : 10 ≤ p) :
    10/27 < theta (1/p) ∧ theta (1/p) ≤ 2/5 :=
  ⟨(theta_p10_strict hp).1,(theta_p10_strict hp).2.le⟩

theorem C_p10 {p : ℝ} (hp : 10 ≤ p) :
    1/√3 < Moments.C (1/p) ∧ Moments.C (1/p) < 0.59 := by
  have hq : 0 < 1/p := one_div_pos.mpr (by linarith)
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10) hp
  have hx : 1/p ∈ Icc (0:ℝ) (1/2) := ⟨hq.le,by linarith⟩
  have hy : (1:ℝ)/10 ∈ Icc (0:ℝ) (1/2) := by norm_num
  rw [← Moments.endpoints.1]
  refine ⟨Moments.C_strict (left_mem_Icc.mpr (by norm_num)) hx hq,
    (Moments.C_strict.monotoneOn hx hy h₁).trans_lt ?_⟩
  nlinarith [C_sq hy.1,at2_3.2]

end Lp.Numerical
end
#print axioms Lp.Numerical.limit_exponent
#print axioms Lp.Numerical.theta_p10
#print axioms Lp.Numerical.C_p10
