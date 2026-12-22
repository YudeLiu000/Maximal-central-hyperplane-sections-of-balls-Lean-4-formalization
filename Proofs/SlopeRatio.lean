import SlopeODE

/-! # Monotonicity of the logarithmic derivative of the slope -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y v C : ℝ}


open LobeFamily

theorem slopeRate_strict_first (hq : q ∈ Ioo (0:ℝ) (1/2)) {R : ℝ}
    (hf : ∀ x ∈ Icc 0 R, 0 < profileSlope q x) :
    StrictMonoOn (slopeRate q) (Icc 0 R) := by
  have he (x : ℝ) : FirstContact.h q 1 x = 2*slopeRate q (2*x) := by
    rw [FirstContact.h_D hq]
    have he : (∫ v, v^2 * D q (v^2*x) ∂law q) = 4*slopeMean q (2*x) := by
      rw [LobeFamily.expectation hq,slopeMean]
      simp_rw [D,slopeTerm,show ∀ v : ℝ, v^2*(2*x) = 2*(v^2*x) from fun _ => by ring,
        show ∀ v z : ℝ, v^2*(2*z) = 2*(v^2*z) from fun _ _ => by ring,integral_const_mul]
      ring
    rw [he,D,mul_div_mul_comm,show (4:ℝ)/2=2 by norm_num,slopeRate]

  have hp (t : ℝ) (ht : t ∈ Icc 0 (R/2)) : 0 < familyJet q 1 t := by
    rw [jet_one hq]
    exact mul_pos two_pos (hf _ ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have hm : StrictMonoOn (FirstContact.h q 1) (Icc 0 (R/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((jet_cont_bound hq 2).1.continuousOn.div (jet_cont_bound hq 1).1.continuousOn
        (fun _ ht => (hp _ ht).ne'))
    intro t ht
    rw [interior_Icc] at ht
    change 0 < deriv (FirstContact.h q 1) t
    rw [((FirstContact.first hq ht.1.le (hp t (Ioo_subset_Icc_self ht))).hasDerivAt
      (Ici_mem_nhds ht.1)).deriv]
    exact ((FirstContact.on_first_lobe hq (m:=1) (R:=R/2)
      (fun _ hy => hp _ (Ico_subset_Icc_self hy))).1 t (Ioo_subset_Ico_self ht)).1
  intro x hx y hy hxy
  have hx' : x/2 ∈ Icc (0:ℝ) (R/2) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hy' : y/2 ∈ Icc (0:ℝ) (R/2) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hz := hm hx' hy' (by linarith)
  rw [he,he,mul_div_cancel₀ _ two_ne_zero,mul_div_cancel₀ _ two_ne_zero] at hz
  linarith

theorem slopeRate_mono (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    MonotoneOn (slopeRate q) (Icc 0 (rho q ^ 2)) :=
  (slopeRate_strict_first hq (fun _ hx => profileSlope_pos hq hx)).monotoneOn

end Lp.Arc.Fourier
end

