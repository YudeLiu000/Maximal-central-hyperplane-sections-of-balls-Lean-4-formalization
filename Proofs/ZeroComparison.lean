import Restore4Peak

/-! §4. The upper bound uses both first-zero estimates.
Consequently the final chord corollaries follow them in dependency order. -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Arc.Fourier

open Lp.FourierTail
variable {q t : ℝ}

theorem first_radius_gt_one (hq : q ∈ Ioo (0:ℝ) (1/2)) : 1 < rho q ^ 2 / 2 := by
  obtain ⟨h₀,h₁⟩ := theta_range hq
  apply lt_of_lt_of_le _ (first_radius_bound hq)
  rw [lt_div_iff₀ (by positivity)]
  linarith

theorem boundary (hq : q ∈ Ioo (0:ℝ) (1/2)) : Boundary q :=
  boundary_of_radius hq (first_radius_gt_one hq)

theorem ChordInputs.estimates {m : ℕ}
    (h : ChordInputs m q) (hq : q ∈ Ioo (0 : ℝ) (1/2)) : ArcShape m q where
  strict := h.strict
  boundary := Lp.Arc.Fourier.boundary hq
  mgf := h.mgf

theorem chi_upper (hq : q ∈ Ioo (0 : ℝ) (1/2)) (ht : rho q ≤ t) :
    chi q t ≤ lam := chi_cap hq ht

theorem chi_oscillation (hq : q ∈ Ioo (0 : ℝ) (1/2)) (ht : rho q ≤ t) :
    |chi q t| ≤ lam :=
  abs_le.mpr ⟨chi_lower hq t, chi_upper hq ht⟩

theorem ShapeEstimates.estimates {m : ℕ}
    (h : ShapeEstimates m q) (hq : q ∈ Ioo (0 : ℝ) (1/2)) : BoundaryEstimates m q where
  potential_convex := h.potential_convex
  strict := h.strict
  oscillation := fun _ ht => chi_oscillation hq (le_of_lt ht)
  boundary := h.boundary
  mgf := h.mgf

theorem chord_shape {n : ℕ} {p : ℝ} (hn : 4 ≤ n) (hp : 2 < p)
    (h : ShapeEstimates (n - 2) (1/p)) :
    ∃ m θ C P R B J, ChordEstimates n (fun s => sectionVol p (arc n s)) m θ C P R B J := by
  have hq : 1/p ∈ Ioo (0 : ℝ) (1/2) :=
    ⟨one_div_pos.mpr (by linarith), one_div_lt_one_div_of_lt two_pos hp⟩
  exact chord_boundary hn hp (h.estimates hq)

theorem chord_arc_shape {n : ℕ} {p : ℝ} (hn : 4 ≤ n) (hp : 2 < p)
    (h : ArcShape (n - 2) (1/p)) :
    ∃ m θ C P R B J, ChordEstimates n (fun s => sectionVol p (arc n s)) m θ C P R B J := by
  have hq : 1/p ∈ Ioo (0 : ℝ) (1/2) :=
    ⟨one_div_pos.mpr (by linarith), one_div_lt_one_div_of_lt two_pos hp⟩
  exact chord_shape hn hp (h.estimates hq)

theorem chord_inputs {n : ℕ} {p : ℝ} (hn : 4 ≤ n) (hp : 2 < p)
    (h : ChordInputs (n - 2) (1/p)) :
    ∃ m θ C P R B J, ChordEstimates n (fun s => sectionVol p (arc n s)) m θ C P R B J := by
  have hq : 1/p ∈ Ioo (0 : ℝ) (1/2) :=
    ⟨one_div_pos.mpr (by linarith), one_div_lt_one_div_of_lt two_pos hp⟩
  exact chord_arc_shape hn hp (h.estimates hq)

theorem chord_bounds {n : ℕ} {p : ℝ} (hn : 4 ≤ n) (hp : 2 < p)
    (h : ArcBounds (n - 2) (1/p)) :
    ∃ m θ C P R B J, ChordEstimates n (fun s => sectionVol p (arc n s)) m θ C P R B J := by
  have hq : 1/p ∈ Ioo (0 : ℝ) (1/2) :=
    ⟨one_div_pos.mpr (by linarith), one_div_lt_one_div_of_lt two_pos hp⟩
  exact chord_inputs hn hp (h.inputs hq)

theorem chord_convex {n : ℕ} {p : ℝ} (hn : 4 ≤ n) (hp : 2 < p)
    (h : MainConvexity (n - 2) (1/p)) :
    ∃ m θ C P R B J, ChordEstimates n (fun s => sectionVol p (arc n s)) m θ C P R B J := by
  have hq : 1/p ∈ Ioo (0 : ℝ) (1/2) :=
    ⟨one_div_pos.mpr (by linarith), one_div_lt_one_div_of_lt two_pos hp⟩
  exact chord_bounds hn hp ⟨zero_bounds hq,h⟩

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.zero_bounds
#print axioms Lp.Arc.Fourier.tail_mgf
#print axioms Lp.Arc.Fourier.chord_convex

#print axioms Lp.Arc.Fourier.chi_oscillation
#print axioms Lp.Arc.Fourier.chord_shape
#print axioms Lp.Arc.Fourier.chord_arc_shape
#print axioms Lp.Arc.Fourier.chord_inputs
#print axioms Lp.Arc.Fourier.chord_bounds
#print axioms Lp.Arc.Fourier.boundary
