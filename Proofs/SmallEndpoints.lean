import LimitExponent
import ThirdNumerics
import FourthNumerics
import FifthNumerics

noncomputable section
open Real Set
namespace Lp.Numerical
open Arc.Fourier

def parameter (p : ℝ) := theta (1/p)
def diagW (n : ℕ) (p : ℝ) := W n (1/p)

theorem actual_crossings {pn : ℕ → ℝ} {pInf : ℝ} (h : Thresholds W pn pInf) :
    Bounds.Crossings parameter diagW pn pInf := by
  have hq {p : ℝ} (hp : 17/4 ≤ p) : 1/p ∈ Ioo (0:ℝ) (1/2) :=
    ⟨one_div_pos.mpr (by linarith),one_div_lt_one_div_of_lt two_pos (by linarith)⟩
  apply Bounds.of_thresholds manuscript_crossing h
  · exact fun _ hp => (theta_range (hq hp)).1
  intro a b ha hab
  have h₁ := hq ha
  have h₂ := hq (ha.trans hab.le)
  exact Moments.theta_strict ⟨h₂.1.le,h₂.2.le⟩ ⟨h₁.1.le,h₁.2.le⟩
    (one_div_lt_one_div_of_lt (by linarith) hab)

theorem W_at3 : 0.9571317060 < W 2 (1/4.997) ∧ W 2 (1/4.997) < 0.9571326853 := by
  apply W_interval _ at3_0 at3_3 <;> norm_num [Set.mem_Ioo]

theorem theta_at3 : 0.3098762347 < theta (1/4.997) ∧ theta (1/4.997) < 0.3098810166 := by
  apply theta_interval _ at3_3 at3_5 <;> norm_num

theorem W_at4 : 0.9571397969 < W 2 (1/5) ∧ W 2 (1/5) < 0.9571407753 := by
  apply W_interval _ at4_0 at4_3 <;> norm_num [Set.mem_Ioo]

theorem theta_at4 : 0.3099647902 < theta (1/5) ∧ theta (1/5) < 0.3099695656 := by
  apply theta_interval _ at4_3 at4_5 <;> norm_num

theorem W_at5 : 0.9662345572 < W 2 (1/7.5) ∧ W 2 (1/7.5) < 0.9662351206 := by
  apply W_interval _ at5_0 at5_3 <;> norm_num [Set.mem_Ioo]

theorem theta_at5 : 0.3541096794 < theta (1/7.5) ∧ theta (1/7.5) < 0.3541116472 := by
  apply theta_interval _ at5_3 at5_5 <;> norm_num

theorem W_at6 : 0.9671712107 < W 2 (1/7.75) ∧ W 2 (1/7.75) < 0.9671717527 := by
  apply W_interval _ at6_0 at6_3 <;> norm_num [Set.mem_Ioo]

theorem theta_at6 : 0.3565858808 < theta (1/7.75) ∧ theta (1/7.75) < 0.3565877164 := by
  apply theta_interval _ at6_3 at6_5 <;> norm_num

theorem W_at7 : 0.9717571748 < W 2 (1/9.048) ∧ W 2 (1/9.048) < 0.9717576316 := by
  apply W_interval _ at7_0 at7_3 <;> norm_num [Set.mem_Ioo]

theorem theta_at7 : 0.3666627925 < theta (1/9.048) ∧ theta (1/9.048) < 0.3666641182 := by
  apply theta_interval _ at7_3 at7_5 <;> norm_num

theorem W_at8 : 0.9717638438 < W 2 (1/9.05) ∧ W 2 (1/9.05) < 0.9717643005 := by
  apply W_interval _ at8_0 at8_3 <;> norm_num [Set.mem_Ioo]

theorem theta_at8 : 0.3666754430 < theta (1/9.05) ∧ theta (1/9.05) < 0.3666767681 := by
  apply theta_interval _ at8_3 at8_5 <;> norm_num

theorem B_lower {p w a r : ℝ} (h₁ : w < W 2 (1/p)) (h₂ : W 2 (1/p) < 1)
    (h₃ : a < theta (1/p)) (hr : 0 < r) (he : r*(1-w) < 3*a/8) :
    r < Bounds.B parameter diagW p := by
  unfold Bounds.B Bounds.A parameter diagW
  rw [lt_div_iff₀ (sub_pos.mpr h₂)]
  nlinarith

theorem B_upper {p w a r : ℝ} (h₁ : W 2 (1/p) < w) (hw : w < 1)
    (h₃ : theta (1/p) < a) (hr : 0 < r) (he : 3*a/8 < r*(1-w)) :
    Bounds.B parameter diagW p < r := by
  unfold Bounds.B Bounds.A parameter diagW
  rw [div_lt_iff₀ (sub_pos.mpr (h₁.trans hw))]
  nlinarith

theorem ten : diagW 2 10 < 1 ∧ Bounds.B parameter diagW 10 < 5.54 := by
  exact ⟨W_at2.2.trans (by norm_num), B_upper W_at2.2 (by norm_num) theta_at2.2
    (by norm_num) (by norm_num)⟩

theorem endpoints3 : 2.7106 < Bounds.B parameter diagW 4.997 ∧
    Bounds.B parameter diagW 5 < 2.7122 := by
  exact ⟨B_lower W_at3.1 (W_at3.2.trans (by norm_num)) theta_at3.1 (by norm_num) (by norm_num),
    B_upper W_at4.2 (by norm_num) theta_at4.2 (by norm_num) (by norm_num)⟩

theorem endpoints4 : 3.932 < Bounds.B parameter diagW 7.5 ∧
    Bounds.B parameter diagW 7.75 < 4.074 := by
  exact ⟨B_lower W_at5.1 (W_at5.2.trans (by norm_num)) theta_at5.1 (by norm_num) (by norm_num),
    B_upper W_at6.2 (by norm_num) theta_at6.2 (by norm_num) (by norm_num)⟩

theorem endpoints5 : 4.868 < Bounds.B parameter diagW 9.048 ∧
    Bounds.B parameter diagW 9.05 < 4.870 := by
  exact ⟨B_lower W_at7.1 (W_at7.2.trans (by norm_num)) theta_at7.1 (by norm_num) (by norm_num),
    B_upper W_at8.2 (by norm_num) theta_at8.2 (by norm_num) (by norm_num)⟩

end Lp.Numerical
end
#print axioms Lp.Numerical.ten
#print axioms Lp.Numerical.endpoints3
#print axioms Lp.Numerical.endpoints4
#print axioms Lp.Numerical.endpoints5
