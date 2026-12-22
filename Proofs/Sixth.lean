import UniformTail
import SmallEndpoints
import Introduction

noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Numerical
open Arc.Fourier FourierTail

def principal (n : ℕ) (p : ℝ) := FourierTail.main (chi (1/p)) (rho (1/p)) n

theorem high_tests : Bounds.HighTests parameter diagW principal := highTests

def Bn (n : ℕ) (p : ℝ) := Bounds.A (parameter p) / (1 - diagW n p)

def diagonalArea (n : ℕ) (p : ℝ) := Introduction.A p (diag n n)

theorem diagonalArea_eq {p : ℝ} (hp : 2 < p) (n : ℕ) :
    diagonalArea n p = diagW n p * G p := by
  rw [diagonalArea,Introduction.normalization hp,diagW,diagonal_identity]

theorem Bn_sign {pn : ℕ → ℝ} {pInf p : ℝ} (h : Thresholds W pn pInf)
    {n : ℕ} (hn : 3 ≤ n) (hp : 17/4 ≤ p) (hu : p < pInf) :
    ∃ c : ℝ, 0 < c ∧ Bn n p - Bounds.B parameter diagW p =
      c * (diagonalArea n p - diagonalArea 2 p) := by
  have hc := actual_crossings h
  have ha : 0 < Bounds.A (parameter p) := by
    unfold Bounds.A
    linarith [hc.thetaPos p hp]
  have h₂ := sub_pos.mpr ((hc.twoLt p hp).mpr hu)
  have hₙ := sub_pos.mpr (hc.diagLt n p hn hp)
  have hg := G_pos (show 2 < p by linarith)
  refine ⟨Bounds.A (parameter p)/((1-diagW n p)*(1-diagW 2 p)*G p),by positivity,?_⟩
  rw [diagonalArea_eq (by linarith),diagonalArea_eq (by linarith),Bn,Bounds.B]
  field_simp
  ring

theorem Bn_at_crossing {pn : ℕ → ℝ} {pInf : ℝ} (h : Thresholds W pn pInf)
    {n : ℕ} (hn : 3 ≤ n) :
    Bn n (pn n) = Bounds.B parameter diagW (pn n) := by
  have hc := actual_crossings h
  obtain ⟨hl,hu⟩ := hc.range n hn
  obtain ⟨c,_,he⟩ := Bn_sign h hn hl hu
  rw [diagonalArea_eq (by linarith),diagonalArea_eq (by linarith),
    hc.root n hn,sub_self,mul_zero] at he
  exact sub_eq_zero.mp he
theorem sixth {pn : ℕ → ℝ} {pInf : ℝ} (h : Thresholds W pn pInf) : 10 < pn 6 := by
  have h₁ := (abs_lt.mp (uniformdiag (n:=6) (p:=10) (by decide) le_rfl)).1
  norm_num at h₁
  have c := actual_crossings h
  apply c.left 6 10 (by decide) (by norm_num)
  by_contra! hn
  have hp : (17:ℝ)/4 ≤ 10 := by norm_num
  obtain ⟨d,hd,he⟩ := Bn_sign h (by decide : 3 ≤ 6) hp ((c.twoLt 10 hp).mp ten.1)
  have hle : Bn 6 10 ≤ Bounds.B parameter diagW 10 := by
    rw [← sub_nonpos,he,diagonalArea_eq (by norm_num),diagonalArea_eq (by norm_num)]
    exact mul_nonpos_of_nonneg_of_nonpos hd.le
      (sub_nonpos.mpr (mul_le_mul_of_nonneg_right hn (G_pos (by norm_num : (2:ℝ)<10)).le))
  have hlow : -(1/8:ℝ) < Bn 6 10-6 := by
    unfold Bn parameter diagW
    norm_num
    exact h₁
  linarith only [ten.2,hlow,hle]

end Lp.Numerical
end
#print axioms Lp.Numerical.high_tests
#print axioms Lp.Numerical.sixth
