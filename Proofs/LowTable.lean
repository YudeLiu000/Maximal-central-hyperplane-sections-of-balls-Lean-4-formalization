import LowCoefficients
noncomputable section
open Set Real
namespace Lp.Low

theorem table3 (h : 5.685954570 < F 4.997 2) :
    3 < 10^6*(D 4.997 3-D 4.997 2) := by
  have h₂ : 1.2310417400 < D 4.997 2 ∧ D 4.997 2 < 1.2310420079 := by
    apply pair_interval (by norm_num) Numerical.at3_0 <;> norm_num
  have hn : 1.231045275 < D 4.997 3 := by
    apply lower_D 4.997 2 (by norm_num) h
    norm_num [Nat.factorial]
  linarith only [hn,h₂.2]

theorem table4 (h : F 5 2 < 5.686357198) :
    10^6*(D 5 3-D 5 2) < -11 := by
  have h₂ : 1.2311442011 < D 5 2 ∧ D 5 2 < 1.2311444688 := by
    apply pair_interval (by norm_num) Numerical.at4_0 <;> norm_num
  have hn : D 5 3 < 1.231132448 := by
    apply upper_D 5 2 (by norm_num) h
    norm_num [Nat.factorial]
  linarith only [hn,h₂.1]

theorem table5 (h : 30.948540725 < F 7.5 3) :
    150 < 10^6*(D 7.5 4-D 7.5 2) := by
  have h₂ : 1.2893701664 < D 7.5 2 ∧ D 7.5 2 < 1.2893703407 := by
    apply pair_interval (by norm_num) Numerical.at5_0 <;> norm_num
  have hn : 1.289522529 < D 7.5 4 := by
    apply lower_D 7.5 3 (by norm_num) h
    norm_num [Nat.factorial]
  linarith only [hn,h₂.2]

theorem table6 (h : F 7.75 3 < 31.036431399) :
    10^6*(D 7.75 4-D 7.75 2) < -35 := by
  have h₂ : 1.2932198780 < D 7.75 2 ∧ D 7.75 2 < 1.2932200468 := by
    apply pair_interval (by norm_num) Numerical.at6_0 <;> norm_num
  have hn : D 7.75 4 < 1.293184643 := by
    apply upper_D 7.75 3 (by norm_num) h
    norm_num [Nat.factorial]
  linarith only [hn,h₂.1]

theorem table7 (h : 224.953130237 < F 9.048 4) :
    3 < 10^6*(D 9.048 5-D 9.048 2) := by
  have h₂ : 1.3099195469 < D 9.048 2 ∧ D 9.048 2 < 1.3099196927 := by
    apply pair_interval (by norm_num) Numerical.at7_0 <;> norm_num
  have hn : 1.309923152 < D 9.048 5 := by
    apply lower_D 9.048 4 (by norm_num) h
    norm_num [Nat.factorial]
  linarith only [hn,h₂.2]

theorem table8 (h : F 9.05 4 < 224.955461355) :
    10^6*(D 9.05 5-D 9.05 2) < -4 := by
  have h₂ : 1.3099417239 < D 9.05 2 ∧ D 9.05 2 < 1.3099418697 := by
    apply pair_interval (by norm_num) Numerical.at8_0 <;> norm_num
  have hn : D 9.05 5 < 1.309936729 := by
    apply upper_D 9.05 4 (by norm_num) h
    norm_num [Nat.factorial]
  linarith only [hn,h₂.1]

theorem left {p : ℝ} {n : ℕ} (hp : 2 < p) (h : 0 < 10^6*(D p n-D p 2)) :
    Numerical.diagW 2 p < Numerical.diagW n p := by
  have hh : D p 2 < D p n := by linarith
  exact lt_of_mul_lt_mul_right hh (G_pos hp).le

theorem right {p : ℝ} {n : ℕ} (hp : 2 < p) (h : 10^6*(D p n-D p 2) < 0) :
    Numerical.diagW n p < Numerical.diagW 2 p := by
  have hh : D p n < D p 2 := by linarith
  exact lt_of_mul_lt_mul_right hh (G_pos hp).le

end Lp.Low
end
#print axioms Lp.Low.table3
#print axioms Lp.Low.table8
