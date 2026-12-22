import Statements
import ThreeArcCritical
import Introduction

/-! # Critical points on the three-dimensional arc
A critical point is a strict minimum on the whole parameter interval.
In particular, it is the only interior critical point. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Arc

variable {p s t : ℝ}


theorem normalized_minimum (hp : 2 < p) (ht : t ∈ Ioo (0:ℝ) 1)
    (hz : deriv (normalized (fun s => sectionVol p (arc 3 s))) t = 0) :
    CriticalMinimum (normalized (fun s => sectionVol p (arc 3 s))) t :=
  criticalMinimum (cont le_rfl hp) (fun _ hi => signcondition hp hi) ht hz

theorem three_sphere_local {a : E 3} (hp : 2 < p) (ha : ‖a‖ = 1)
    (hm : IsLocalMaxOn (fun x => sectionVol p x) (Metric.sphere 0 1) a) :
    Orbit a (diag 3 2) ∨ Orbit a (diag 3 3) := by
  obtain ⟨s,hs,ho,hl⟩ := (sphere_local_iff le_rfl hp ha).mp hm
  rcases hs.1.eq_or_lt with he|h₀
  · rw [← he,arc_zero] at ho
    exact .inl ho
  rcases hs.2.eq_or_lt with he|h₁
  · rw [he,arc_one] at ho
    exact .inr ho
  exact (no_max (arc_derivative (by decide : 2 ≤ 3) hp h₀).continuousAt
    (original_positive hp ⟨h₀,h₁⟩) (hl.isLocalMax (Icc_mem_nhds h₀ h₁))).elim

end Lp.Arc
end

#print axioms Lp.Arc.normalized_minimum

#print axioms Lp.Arc.original_minimum

#print axioms Lp.Arc.area_minimum
#print axioms Lp.Arc.three_critical
#print axioms Lp.Arc.three_sphere_local
