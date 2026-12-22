import LogDerivative
noncomputable section
open Set Real
namespace Lp.Numerical
variable {z t : ℝ}

def L (x : ℝ) := 2*(x+x^3/3+x^5/5)
def E (x : ℝ) := 2*x^7/(7*(1-x^2))
def A (x : ℝ) := log (1+x)-log (1-x)-L x

theorem A_diff (hz : z ∈ Ico (0:ℝ) 1) : HasDerivAt A (2*z^6/(1-z^2)) z := by
  have h := hasDerivAt_id' z
  have hz₀ : 0 < 1+z := by linarith [hz.1]
  have hz₁ : 0 < 1-z := by linarith [hz.2]
  have hz₂ : 0 < 1-z^2 := by nlinarith [hz.1,hz.2]
  have hl := ((h.add ((h.pow 3).div_const 3)).add ((h.pow 5).div_const 5)).const_mul 2
  have he := (((h.const_add 1).log hz₀.ne').sub ((h.const_sub 1).log hz₁.ne')).sub hl
  convert he using 1
  field_simp
  ring

theorem E_diff (hz : z ∈ Ico (0:ℝ) 1) :
    HasDerivAt (E-A) (4*z^8/(7*(1-z^2)^2)) z := by
  have h := hasDerivAt_id' z
  have hz₂ : 0 < 1-z^2 := by nlinarith [hz.1,hz.2]
  have hd := ((h.pow 7).const_mul 2).div (((h.pow 2).const_sub 1).const_mul 7)
    (by simp only [Pi.pow_apply];positivity)
  convert hd.sub (A_diff hz) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem A_bounds (hz : z ∈ Ico (0:ℝ) 1) : 0 ≤ A z ∧ A z ≤ E z := by
  have hs : Icc (0:ℝ) z ⊆ Ico (0:ℝ) 1 := fun _ hx => ⟨hx.1,hx.2.trans_lt hz.2⟩
  have h₁ : MonotoneOn A (Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun _ hx => (A_diff (hs hx)).continuousAt.continuousWithinAt)
      (fun _ hx => (A_diff (hs (interior_subset hx))).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' := hs (interior_subset hx)
    rw [(A_diff hx').deriv]
    exact div_nonneg (by positivity) (by nlinarith [hx'.1,hx'.2])
  have h₂ : MonotoneOn (E-A) (Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun _ hx => (E_diff (hs hx)).continuousAt.continuousWithinAt)
      (fun _ hx => (E_diff (hs (interior_subset hx))).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(E_diff (hs (interior_subset hx))).deriv]
    positivity
  have h₃ := h₁ (left_mem_Icc.mpr hz.1) (right_mem_Icc.mpr hz.1) hz.1
  have h₄ := h₂ (left_mem_Icc.mpr hz.1) (right_mem_Icc.mpr hz.1) hz.1
  simp only [Pi.sub_apply,show A 0 = 0 by simp [A,L],show E 0 = 0 by simp [E]] at h₃ h₄
  exact ⟨h₃,by linarith⟩

def lower (t : ℝ) := L (t/(10+t))
def upper (t : ℝ) := lower t + E (t/(10+t))

theorem log_bounds (ht : 0 ≤ t) : lower t ≤ log (1+t/5) ∧ log (1+t/5) ≤ upper t := by
  have hz : t/(10+t) ∈ Ico (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  have h := A_bounds hz
  rw [artanh_log ht]
  unfold A at h
  unfold upper lower artanh
  constructor <;> linarith

end Lp.Numerical
end
#print axioms Lp.Numerical.log_bounds
