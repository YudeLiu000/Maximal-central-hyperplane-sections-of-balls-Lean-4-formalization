import PairExpansion
import SphereLocal
import Exact3Supplement

/-! Results of the saved manuscript stated without the intermediate analytic data. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp

theorem average {n : ℕ} {p : ℝ} {a : E n} {i j : Fin n}
    (hp : 2 < p) (ha : ‖a‖ = 1) (ha' : ∀ k, 0 ≤ a k) (hij : i ≠ j)
    (hlt : a j < a i) (hs : Split p a (a j) (rest i j)) :
    StrictMonoOn (fun t => sectionVol p (balance a i j t)) (Icc 0 (halfGap a i j)) ∧
    (0 < a j → 0 < deriv (fun t => sectionVol p (balance a i j t)) 0) :=
  coordinate_balancing (Space.exact_radial hp) hp ha ha' hij hlt hs

theorem signcondition {p t : ℝ} (hp : 2 < p) (ht : t ∈ Ioo (0:ℝ) 1)
    (hz : deriv (Arc.normalized (fun s => sectionVol p (arc 3 s))) t = 0) :
    0 < deriv (deriv (Arc.normalized (fun s => sectionVol p (arc 3 s)))) t := by
  have h := all_inputs.arc_estimates (n := 3) le_rfl hp
  rw [ArcInputs,if_pos rfl] at h
  obtain ⟨U,V,C,hO,hI⟩ := h
  exact Arc.critical_from_sign hO hI ht hz

end Lp
end
#print axioms Lp.average
#print axioms Lp.signcondition
#print axioms Lp.wn
#print axioms Lp.wtwo
