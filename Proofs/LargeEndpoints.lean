import RatioIntervals

noncomputable section
open Real Set
namespace Lp.Numerical
set_option maxHeartbeats 5600000

theorem at0_0 : 1.02674234893 < (2:ℝ)^((1:ℝ)/26.2645) ∧ (2:ℝ)^((1:ℝ)/26.2645) < 1.02674238805 := by
  apply check_power <;> norm_num [expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at0_3 : 1.0066859004 < m (1/26.2645) 3 ∧ m (1/26.2645) 3 < 1.0066859474 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at1_0 : 1.02674131728 < (2:ℝ)^((1:ℝ)/26.2655) ∧ (2:ℝ)^((1:ℝ)/26.2655) < 1.02674135640 := by
  apply check_power <;> norm_num [expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at1_3 : 1.0066854070 < m (1/26.2655) 3 ∧ m (1/26.2655) 3 < 1.0066854539 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at2_0 : 1.07177344301 < (2:ℝ)^((1:ℝ)/10) ∧ (2:ℝ)^((1:ℝ)/10) < 1.07177355053 := by
  apply check_power <;> norm_num [expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at2_3 : 1.0423131938 < m (1/10) 3 ∧ m (1/10) 3 < 1.0423135276 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at2_5 : 1.13721212305 < m (1/10) 5 ∧ m (1/10) 5 < 1.13721333701 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

end Lp.Numerical
end
