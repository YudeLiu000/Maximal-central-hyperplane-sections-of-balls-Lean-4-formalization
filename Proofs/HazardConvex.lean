import LobeODE
/-! §4.1. Convexity follows from the first-contact argument. -/
noncomputable section
open MeasureTheory Set Filter Real Topology

namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z a b u R C D T s : ℝ}


theorem rescale_strict {A B : ℝ → ℝ} (he : ∀ t, A t = 2*B (2*t))
    (hh : StrictMonoOn A (Ico 0 (R/2)) ∧ StrictConvexOn ℝ (Ico 0 (R/2)) A) :
    StrictConvexOn ℝ (Ico 0 R) B ∧ StrictMonoOn B (Ico 0 R) := by
  have hv {z : ℝ} (hz : z ∈ Ico 0 R) : z/2 ∈ Ico 0 (R/2) :=
    ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have he' (t : ℝ) : A (t/2) = 2*B t := by rw [he,mul_div_cancel₀ _ two_ne_zero]
  refine ⟨⟨convex_Ico _ _,?_⟩,?_⟩
  · intro x hx y hy hxy a b ha hb hab
    have ht := hh.2.2 (hv hx) (hv hy) (show x/2 ≠ y/2 from fun h => hxy (by linarith)) ha hb hab
    simp only [smul_eq_mul] at ht ⊢
    rw [show a*(x/2)+b*(y/2)=(a*x+b*y)/2 by ring, he',he',he'] at ht
    linarith only [ht]
  intro x hx y hy hxy
  have ht := hh.1 (hv hx) (hv hy) (by linarith)
  rw [he',he'] at ht
  linarith only [ht]


theorem hazard_first_contact (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictConvexOn ℝ (Ico (0:ℝ) (rho q^2)) (hazard q) ∧
    StrictMonoOn (hazard q) (Ico (0:ℝ) (rho q^2)) := by
  have he (t : ℝ) : LobeFamily.FirstContact.h q 0 t = 2*hazard q (2*t) := by
    rw [LobeFamily.FirstContact.h_H hq,LobeFamily.D,LobeFamily.H,hazard,mul_div_assoc]
  exact rescale_strict he (LobeFamily.FirstContact.H_strict hq)

theorem hazard_convex (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    ConvexOn ℝ (Ico (0:ℝ) (rho q ^ 2)) (hazard q) :=
  (hazard_first_contact hq).1.convexOn

theorem hazard_mono (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    MonotoneOn (hazard q) (Ico (0:ℝ) (rho q ^ 2)) :=
  (hazard_first_contact hq).2.monotoneOn

theorem potential_of_convex (hq : q ∈ Ioo (0 : ℝ) (1/2))
    (hc : ConvexOn ℝ (Ico (0:ℝ) (rho q ^ 2)) (hazard q)) :
    ConvexOn ℝ (Ioo (0:ℝ) (rho q ^ 2)) (potential q) := by
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : a*x+b*y ∈ Ioo (0:ℝ) (rho q ^ 2) :=
    (convex_Ioo _ _) hx hy ha hb hab
  simp only [smul_eq_mul]
  rw [potential_repr hq hz, potential_repr hq hx, potential_repr hq hy]
  have hs := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hi₁ := (hazard_int hq ⟨hx.1.le,hx.2⟩ hs).const_mul a
  have hi₂ := (hazard_int hq ⟨hy.1.le,hy.2⟩ hs).const_mul b
  have hi₃ := hazard_int hq ⟨hz.1.le,hz.2⟩ hs
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi₁ hi₂]
  apply intervalIntegral.integral_mono_on zero_le_one hi₃ (hi₁.add hi₂)
  intro u hu
  have h := hc.2
    (scaled_mem (show x ∈ Ico (0:ℝ) (rho q ^ 2) from ⟨hx.1.le,hx.2⟩) hu)
    (scaled_mem (show y ∈ Ico (0:ℝ) (rho q ^ 2) from ⟨hy.1.le,hy.2⟩) hu) ha hb hab
  rw [show u * (a*x+b*y) = a*(u*x)+b*(u*y) by ring]
  exact h

theorem potential_convex (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    ConvexOn ℝ (Ioo (0:ℝ) (rho q ^ 2)) (potential q) :=
  potential_of_convex hq (hazard_convex hq)

/-- All estimates here are at the canonical first zero and fourth moment.
The first-lobe potential and oscillation no longer require hypotheses. -/
structure ArcShape (m : ℕ) (q : ℝ) : Prop where
  strict : StrictConvexOn ℝ (Icc (coord m (theta q) 1) (coord m (theta q) 0))
    (major q (rho q) (theta q))
  boundary : Boundary q
  mgf : ∀ u : ℝ, 0 < u → expectation q (rho q)
    (fun t => exp (-u * Y (rho q) t)) ≤ mgfBound (theta q) u

theorem ArcShape.estimates {m : ℕ}
    (h : ArcShape m q) (hq : q ∈ Ioo (0 : ℝ) (1/2)) : ShapeEstimates m q where
  potential_convex := Lp.Arc.Fourier.potential_convex hq
  strict := h.strict
  boundary := h.boundary
  mgf := h.mgf

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.hazard_convex
#print axioms Lp.Arc.Fourier.potential_convex


