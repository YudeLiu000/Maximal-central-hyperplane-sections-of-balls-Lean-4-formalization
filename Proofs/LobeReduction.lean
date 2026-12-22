import FirstZero
import FourthParameter

/-! # Remaining estimates for the first lobe at the canonical parameters -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail

variable {m : ℕ} {q : ℝ}

/-- The parameter is 1 minus one third of the fourth moment, and the
cutoff is the first positive zero. Both are fixed by q. -/
structure LobeEstimates (m : ℕ) (q : ℝ) : Prop where
  potential_convex : ConvexOn ℝ (Ioo 0 (rho q ^ 2)) (potential q)
  strict : StrictConvexOn ℝ (Icc (coord m (theta q) 1) (coord m (theta q) 0))
    (major q (rho q) (theta q))
  oscillation : ∀ t ∈ Ioi (rho q), |chi q t| ≤ lam
  envelope : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioi (rho q), √s * t ≤ rho q →
    |chi q (√s * t)| ≤ (1 - s) * exp (-s * Y (rho q) t)
  mgf : ∀ u : ℝ, 0 < u → expectation q (rho q)
    (fun t => exp (-u * Y (rho q) t)) ≤ mgfBound (theta q) u

theorem LobeEstimates.lobe (h : LobeEstimates m q) (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    Lobe m q (rho q) (theta q) where
  radius := (first_zero hq).1
  zero := (first_zero hq).2.1
  positive := (first_zero hq).2.2
  moment := theta_range hq
  potential_convex := h.potential_convex
  strict := h.strict
  oscillation := h.oscillation
  envelope := h.envelope
  mgf := h.mgf

theorem chord_reduced {n : ℕ} {p : ℝ} (hn : 4 ≤ n) (hp : 2 < p)
    (h : LobeEstimates (n - 2) (1/p)) :
    ∃ m θ C P R B J, ChordEstimates n (fun s => sectionVol p (arc n s)) m θ C P R B J := by
  have hq : 1/p ∈ Ioo (0 : ℝ) (1/2) :=
    ⟨one_div_pos.mpr (by linarith), one_div_lt_one_div_of_lt two_pos hp⟩
  exact chord_of_lobe hn hp ⟨rho (1/p), theta (1/p), h.lobe hq⟩

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.chord_reduced

