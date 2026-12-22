import RatioIntervals

noncomputable section
open Real Set
namespace Lp.Numerical
set_option maxHeartbeats 5600000

theorem at5_0 : 1.09682495240 < (2:ℝ)^((1:ℝ)/7.5) ∧ (2:ℝ)^((1:ℝ)/7.5) < 1.09682510040 := by
  apply check_power <;> norm_num [expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at5_2 : 1.0248309870 < m (1/7.5) 2 ∧ m (1/7.5) 2 < 1.0248311817 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at5_3 : 1.0725347375 < m (1/7.5) 3 ∧ m (1/7.5) 3 < 1.0725353481 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at5_4 : 1.1431624640 < m (1/7.5) 4 ∧ m (1/7.5) 4 < 1.1431637664 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at5_5 : 1.23831015013 < m (1/7.5) 5 ∧ m (1/7.5) 5 < 1.23831250521 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at6_0 : 1.09355988255 < (2:ℝ)^((1:ℝ)/7.75) ∧ (2:ℝ)^((1:ℝ)/7.75) < 1.09356002510 := by
  apply check_power <;> norm_num [expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at6_2 : 1.0233581231 < m (1/7.75) 2 ∧ m (1/7.75) 2 < 1.0233583051 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at6_3 : 1.0682267473 < m (1/7.75) 3 ∧ m (1/7.75) 3 < 1.0682273168 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at6_4 : 1.1345553266 < m (1/7.75) 4 ∧ m (1/7.75) 4 < 1.1345565370 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at6_5 : 1.22367322676 < m (1/7.75) 5 ∧ m (1/7.75) 5 < 1.22367540537 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

end Lp.Numerical
end
