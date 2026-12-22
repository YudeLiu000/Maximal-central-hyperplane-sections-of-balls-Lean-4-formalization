import LowThree
import LowTetra
import LowJensen

noncomputable section
open Set
namespace Lp.Low

set_option maxHeartbeats 1200000 in
theorem L4_bound (hm : m (15/2) 3 < 6/5) :
    L (15/2) 4 1 < 1/100000 := by
  rw [L_one _ 3]
  apply lt_of_le_of_lt (tet_integral (by norm_num : (2:ℝ) < 15/2)
    (show (1:ℝ) ∈ Icc (0:ℝ) 2 by norm_num)
    (i := 6) (by norm_num) (h := 3) (by decide))
  norm_num [tetCoeff,triCoeff,coeff,pref,Nat.factorial]
  linarith

set_option maxHeartbeats 1200000 in
theorem L5_bound (hm : m (9048/1000) 4 < 6/5) :
    L (9048/1000) 5 2 < 1/100000 := by
  have hp : (2:ℝ) < 9048/1000 := by norm_num
  apply lt_of_le_of_lt (L5_jensen hp)
  apply lt_of_le_of_lt (tet_integral hp
    (show (2:ℝ) ∈ Icc (0:ℝ) 2 by norm_num)
    (i := 8) (by norm_num) (h := 4) (by decide))
  norm_num [tetCoeff,triCoeff,coeff,pref,Nat.factorial]
  linarith

end Lp.Low
end
#print axioms Lp.Low.L3_lower
#print axioms Lp.Low.L3_upper
#print axioms Lp.Low.L4_bound
#print axioms Lp.Low.L5_bound
#print axioms Lp.Low.L_order
#print axioms Lp.Low.L_nonneg
