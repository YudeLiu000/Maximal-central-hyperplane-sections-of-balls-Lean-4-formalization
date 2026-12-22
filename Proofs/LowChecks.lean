import LowTable
import LowTails
import ExactDirichlet
import ExactTetra

noncomputable section
open Set Real
namespace Lp.Low
open Numerical (diagW parameter)

theorem low_table :
    3 < 10^6*(D 4.997 3-D 4.997 2) ∧ 10^6*(D 5 3-D 5 2) < -11 ∧
    150 < 10^6*(D 7.5 4-D 7.5 2) ∧ 10^6*(D 7.75 4-D 7.75 2) < -35 ∧
    3 < 10^6*(D 9.048 5-D 9.048 2) ∧ 10^6*(D 9.05 5-D 9.05 2) < -4 := by
  have h₃ : 6/7 < 4950 * L 4.997 3 1 / m 4.997 2 :=
    D_lower_near (by norm_num) (by norm_num)
  have h₄ : L 7.5 4 1 < 1/100000 := by
    have h : m 7.5 3 < 6/5 := by
      rw [m_numerical]
      linarith [Numerical.at5_3.2]
    rw [show (7.5:ℝ) = 15/2 by norm_num] at h ⊢
    exact L4_dirichlet h
  have h₅ : L 9.048 5 2 < 1/100000 := by
    have h : m 9.048 4 < 6/5 := by
      rw [m_numerical]
      linarith [Numerical.at7_4.2]
    rw [show (9.048:ℝ) = 9048/1000 by norm_num] at h ⊢
    exact L5_dirichlet h
  obtain ⟨u₄,u₅⟩ := corrections_lower h₄ h₅
  exact ⟨table3 (F_left3 h₃),table4 (F_right3 DY_bounds.2),table5 (F_left4 u₄),
    table6 (F_right4 (corrections_upper (by norm_num : (2:ℝ)<7.75)).1.2),
    table7 (F_left5 u₅),
    table8 (F_right5 (corrections_upper (by norm_num : (2:ℝ)<9.05)).2.2)⟩

theorem low_tests : Bounds.LowTests parameter diagW := by
  obtain ⟨a,b,c,d,e,f⟩ := low_table
  exact ⟨left (by norm_num) (by linarith only [a]),right (by norm_num) (by linarith only [b]),
    left (by norm_num) (by linarith only [c]),right (by norm_num) (by linarith only [d]),
    left (by norm_num) (by linarith only [e]),right (by norm_num) (by linarith only [f]),
    Numerical.endpoints3,Numerical.endpoints4,Numerical.endpoints5,Numerical.ten⟩

end Lp.Low
end
#print axioms Lp.Low.low_table
#print axioms Lp.Low.low_tests
