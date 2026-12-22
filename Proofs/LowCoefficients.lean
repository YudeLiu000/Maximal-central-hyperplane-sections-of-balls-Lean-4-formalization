import LowCompare
import ExactCubic
noncomputable section
open Set Real
namespace Lp.Low
open Numerical (at3_2 at4_2 at5_2 at5_3 at6_2 at6_3 at6_4 at7_2 at7_3 at7_4 at8_2 at8_3 at8_4)

theorem F_left3 (h : 6/7 < 4950 * L 4.997 3 1 / m 4.997 2) : 5.685954570 < F 4.997 2 := by
  have hp : (2:ℝ) < 4.997 := by norm_num
  rw [lt_div_iff₀ (m_pos hp 2),m_numerical] at h
  rw [F3 hp,m_numerical]
  linarith [at3_2.1,at3_2.2]

theorem F_right3 (h : 4950 * L 5 3 1 / m 5 2 < 9/10) : F 5 2 < 5.686357198 := by
  have hp : (2:ℝ) < 5 := by norm_num
  rw [div_lt_iff₀ (m_pos hp 2),m_numerical] at h
  rw [F3 hp,m_numerical]
  linarith [at4_2.1,at4_2.2]

theorem F_left4 (h : -20/100000 < -8 * L 7.5 4 1) : 30.948540725 < F 7.5 3 := by
  have hp : (2:ℝ) < 7.5 := by norm_num
  have he : (0.222849:ℝ)^2 ≤ 2*v 7.5 := by
    rw [v,m_numerical]
    linarith [at5_2.1]
  have hv := Cubic.lower_eval hp (by norm_num : (0:ℝ) < 0.222849) he
  rw [F4 hp,v,m_numerical,m_numerical]
  linarith [at5_2.2,at5_3.2]

theorem F_right4 (h : -8 * L 7.75 4 1 ≤ 0) : F 7.75 3 < 31.036431399 := by
  have hp : (2:ℝ) < 7.75 := by norm_num
  have hv := Cubic.upper_eval hp (by norm_num : (0:ℝ)<0.536)
  have hs : (v 7.75)^2 ≤ (0.0233583051:ℝ)^2 := by
    apply pow_le_pow_left₀ _ _ 2
    · rw [v,m_numerical]
      linarith [at6_2.1]
    rw [v,m_numerical]
    linarith [at6_2.2]
  rw [F4 hp]
  unfold d at hv
  simp only [v,m_numerical] at hv hs ⊢
  linarith [at6_2.1,at6_2.2,at6_3.1,at6_4.2]

theorem F_left5 (h : -20/100000 < 10 * L 9.048 5 1 - 20 * L 9.048 5 2) :
    224.953130237 < F 9.048 4 := by
  have hp : (2:ℝ) < 9.048 := by norm_num
  have hs : (0.0174769802:ℝ)^2 ≤ (v 9.048)^2 := by
    apply pow_le_pow_left₀ (by norm_num)
    rw [v,m_numerical]
    linarith [at7_2.1]
  rw [F5 hp,m_numerical,m_numerical]
  linarith [at7_3.2,at7_4.1]

theorem F_right5 (h : 10 * L 9.05 5 1 - 20 * L 9.05 5 2 ≤ 0) :
    F 9.05 4 < 224.955461355 := by
  have hp : (2:ℝ) < 9.05 := by norm_num
  have hs : (v 9.05)^2 ≤ (0.0174698529:ℝ)^2 := by
    apply pow_le_pow_left₀ _ _ 2
    · rw [v,m_numerical]
      linarith [at8_2.1]
    rw [v,m_numerical]
    linarith [at8_2.2]
  rw [F5 hp,m_numerical,m_numerical]
  linarith [at8_3.1,at8_4.2]

end Lp.Low
end
#print axioms Lp.Low.F_left4
#print axioms Lp.Low.F_right4
