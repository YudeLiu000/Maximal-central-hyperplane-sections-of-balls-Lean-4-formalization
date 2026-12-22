import RatioIntervals

noncomputable section
open Real Set
namespace Lp.Numerical
set_option maxHeartbeats 5600000

theorem at3_0 : 1.14879391076 < (2:ℝ)^((1:ℝ)/4.997) ∧ (2:ℝ)^((1:ℝ)/4.997) < 1.14879416048 := by
  apply check_power <;> norm_num [expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at3_2 : 1.0525227096 < m (1/4.997) 2 ∧ m (1/4.997) 2 < 1.0525231597 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at3_3 : 1.1545143059 < m (1/4.997) 3 ∧ m (1/4.997) 3 < 1.1545157889 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at3_5 : 1.53310704030 < m (1/4.997) 5 ∧ m (1/4.997) 5 < 1.53311371578 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at4_0 : 1.14869830344 < (2:ℝ)^((1:ℝ)/5) ∧ (2:ℝ)^((1:ℝ)/5) < 1.14869855293 := by
  apply check_power <;> norm_num [expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at4_2 : 1.0524651580 < m (1/5) 2 ∧ m (1/5) 2 < 1.0524656075 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at4_3 : 1.1543416624 < m (1/5) 3 ∧ m (1/5) 3 < 1.1543431434 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at4_5 : 1.53245190131 < m (1/5) 5 ∧ m (1/5) 5 < 1.53245856558 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

end Lp.Numerical
end
