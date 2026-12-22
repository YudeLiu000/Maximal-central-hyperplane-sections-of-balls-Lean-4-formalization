import Restore4Sturm
import FamilyZeros
import S4Products

/-! §4.3. The two sharp intermediate bounds in the pairing window follow
by differentiating r₀ and B + r₀ on [5/9, 1]. -/
noncomputable section
open Set Real
namespace Lp.Arc.Fourier.Window
variable {k₀ q R : ℝ}

theorem gap_precise (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    let y := rho q ^ 2 / 2
    let r := centerBound (theta q) - 4/5 * (y-1)
    r ≤ 17/18 ∧ centerBound (theta q) + r ≤ 43/15 := by
  have h₀ := (theta_range hq).1
  have hk : k (theta q) ∈ Icc (5/9:ℝ) 1 := Ioo_subset_Icc_self (k_range (theta_range hq))
  have hy : 13*k (theta q)/(5-k (theta q)) ≤ rho q^2/2 := by
    refine le_trans (le_of_eq ?_) (first_radius_bound hq)
    rw [div_eq_div_iff (by linarith [hk.2]) (by positivity),k]
    field_simp
    ring
  have hr : centerBound (theta q) - 4/5 * (rho q^2/2-1) ≤ r₀ (k (theta q)) := by
    unfold r₀ B centerBound
    rw [show 52*k (theta q)/(5*(5-k (theta q))) =
      4/5*(13*k (theta q)/(5-k (theta q))) by rw [← div_div]; ring]
    linarith
  exact ⟨hr.trans (gap_bounds hk).1,(add_le_add le_rfl hr).trans (gap_bounds hk).2⟩


open LobeFamily

theorem slope_strict_polynomial {θ : ℝ} (hθ : 0 < θ) :
    0 < 2-17*θ+133*θ^2 ∧ 0 < 2-17*θ+133*θ^2+170*θ^3 := by
  have h : 0 < 2-17*θ+133*θ^2 := by
    nlinarith [sq_nonneg (θ-17/266)]
  exact ⟨h,add_pos h (by positivity)⟩

theorem slope_strict_fraction {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) (2/5)) :
    5/4*centerBound θ + 1 < 8 / ((1-θ)*(2+5*θ)) := by
  have h0 := hθ.1
  have hm : 0 < 1-θ := by linarith [hθ.2]
  rw [lt_div_iff₀ (by positivity),centerBound,k]
  field_simp
  linarith only [(slope_strict_polynomial h0).2]

/-- Both first-zero bounds of the manuscript, in the y-coordinate. -/
theorem first_zero_bounds (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    2*π^2 / (3*(2+5*theta q)) ≤ rho q^2/2 ∧
    13/4 < 8 / ((1-theta q)*(2+5*theta q)) ∧
    ∃ yD : ℝ, D q yD = 0 ∧ (∀ z ∈ Ico 0 yD, 0 < D q z) ∧
      8 / ((1-theta q)*(2+5*theta q)) ≤ yD := by
  obtain ⟨hH,hl,⟨t,he,hp,ht⟩,-⟩ := fourzeros hq
  refine ⟨hH,hl,t/2,?_,?_,ht.le⟩
  · rw [D,mul_div_cancel₀ _ two_ne_zero,he,mul_zero]
  intro z hz
  exact mul_pos two_pos (hp (2*z) ⟨by linarith [hz.1],by linarith [hz.2]⟩)

theorem paired_window (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ yD : ℝ, rho q^2/2 < yD ∧ D q yD = 0 ∧ (∀ z ∈ Ico 0 yD, 0 < D q z) ∧
      StrictMonoOn (FirstContact.h q 1) (Ico 0 yD) ∧
      StrictConvexOn ℝ (Ico 0 yD) (FirstContact.h q 1) ∧
      (let y := rho q^2/2
       let r := centerBound (theta q) - 4/5*(y-1)
       0 < r → r ≤ 17/18 ∧ centerBound (theta q)+r ≤ 43/15 ∧
         y+r+r^2/(2*y) < yD) := by
  obtain ⟨yD,hyD,hz,hp,_,_,hminimum,_⟩ := first_minimum hq
  obtain ⟨-,hl,z,_,hpz,hz'⟩ := first_zero_bounds hq
  have hy : 0 < yD := by nlinarith [sq_nonneg (rho q)]
  have hzD : z ≤ yD := by
    by_contra! hlt
    have hd := (chi_deriv_D hq (√(2*yD))).deriv
    rw [sq_sqrt (by positivity),mul_div_cancel_left₀ _ two_ne_zero] at hd
    exact (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity : 0 < √(2*yD)))
      (hpz _ ⟨hy.le,hlt⟩)).ne (hd.symm.trans hminimum.deriv_eq_zero)
  have hD := hz'.trans hzD
  have hs := FirstContact.D_strict hq hp
  refine ⟨yD,hyD,hz,hp,hs.1,hs.2,?_⟩
  intro y r hr
  have hg := gap_precise hq
  have hr' : r ≤ 17/18 := hg.1
  refine ⟨hr',hg.2,?_⟩
  obtain ⟨h₀,h₁⟩ := theta_range hq
  have hB := (slope_strict_fraction (theta_range hq)).trans_le hD
  have hy : 13/8 ≤ y := by
    refine le_trans ?_ (first_radius_bound hq)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hy' : 0 < y := by linarith
  rcases le_total 2 y with h|h
  · have hq' : r^2/(2*y) ≤ r/4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h hr.le]
    exact (show y+r+r^2/(2*y) ≤ 5/4*centerBound (theta q)+1 by
      linarith only [hq',show r = centerBound (theta q)-4/5*(y-1) from rfl]).trans_lt
      hB

  have hu : y+1+r^2/(2*y) ≤ 13/4 := by
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 4*y-1 by linarith)]
  linarith

end Lp.Arc.Fourier.Window
end
#print axioms Lp.Arc.Fourier.Window.gap_precise

#print axioms Lp.Arc.Fourier.Window.paired_window
