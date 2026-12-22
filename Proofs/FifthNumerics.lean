import RatioIntervals

noncomputable section
open Real Set
namespace Lp.Numerical
set_option maxHeartbeats 5600000

theorem at7_0 : 1.07961852197 < (2:ℝ)^((1:ℝ)/9.048) ∧ (2:ℝ)^((1:ℝ)/9.048) < 1.07961864189 := by
  apply check_power <;> norm_num [expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at7_2 : 1.0174769802 < m (1/9.048) 2 ∧ m (1/9.048) 2 < 1.0174771131 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at7_3 : 1.0510605501 < m (1/9.048) 3 ∧ m (1/9.048) 3 < 1.0510609613 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at7_4 : 1.1004374635 < m (1/9.048) 4 ∧ m (1/9.048) 4 < 1.1004383245 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at7_5 : 1.16610768168 < m (1/9.048) 5 ∧ m (1/9.048) 5 < 1.16610920290 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at8_0 : 1.07960024430 < (2:ℝ)^((1:ℝ)/9.05) ∧ (2:ℝ)^((1:ℝ)/9.05) < 1.07960036419 := by
  apply check_power <;> norm_num [expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at8_2 : 1.0174697201 < m (1/9.05) 2 ∧ m (1/9.05) 2 < 1.0174698529 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at8_3 : 1.0510393880 < m (1/9.05) 3 ∧ m (1/9.05) 3 < 1.0510397990 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at8_4 : 1.1003955714 < m (1/9.05) 4 ∧ m (1/9.05) 4 < 1.1003964320 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

theorem at8_5 : 1.16603743452 < m (1/9.05) 5 ∧ m (1/9.05) 5 < 1.16603895497 := by
  apply check_m <;> norm_num [P,factors,lo,hi,lowTerm,highTerm,upper,lower,L,E,expLo,expHi,expFive,Finset.sum_range_succ,Nat.factorial]

end Lp.Numerical
end
