import ExactArea
import Balance
import GeneratedRay
import Levels
noncomputable section
open Set Real Filter Topology
namespace Lp
variable {n : ℕ} {p M : ℝ} {a b : E n} {i j : Fin n}

/-- The conditional density gives continuity up to both endpoints,
including the case of a vanishing smaller coordinate. -/
theorem balance_density_cont (hp : 2 < p) (ha : ‖a‖ = 1) (hij : i ≠ j) :
    ContinuousOn (fun δ => sectionVol p (balance a i j δ)) (Icc 0 (halfGap a i j)) := by
  apply (Layers.LocalArea.sphere_continuous n hp).comp (balance_continuous a i j).continuousOn
  intro δ hδ
  have h : δ ≤ (a i)^2 := by
    have := hδ.2
    unfold halfGap at this
    nlinarith [sq_nonneg (a j)]
  rw [Metric.mem_sphere, dist_zero_right, balance_norm a hij hδ.1 h, ha]

/-- The complete conclusion of Lemma 3.1 under the radial formulas.
The second conclusion uses a two-sided derivative, hence gives the requested
one-sided derivative when the smaller coordinate is positive. -/
theorem coordinate_balancing (h : RadialInput n p) (hp : 2 < p)
    (ha : ‖a‖ = 1) (ha' : ∀ k, 0 ≤ a k) (hij : i ≠ j)
    (hlt : a j < a i) (hs : Split p a (a j) (rest i j)) :
    StrictMonoOn (fun t => sectionVol p (balance a i j t)) (Icc 0 (halfGap a i j)) ∧
    (0 < a j → 0 < deriv (fun t => sectionVol p (balance a i j t)) 0) := by
  constructor
  · obtain ⟨K,μ,C,H⟩ := h a ha ha' i j hij hlt hs
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (balance_density_cont hp ha hij)
    intro δ hδ
    rw [interior_Icc] at hδ
    exact H.positive ⟨hδ.1.le,hδ.2⟩ (by linarith [sq_nonneg (a j), hδ.1])
  exact h.origin_positive ha ha' hij hlt hs

theorem RadialInput.eligible (h : RadialInput n p) (hp : 2 < p)
    (ha : ‖a‖ = 1) (ha' : ∀ k, 0 ≤ a k) (hd : Antitone fun k => a k)
    (he : Eligible a i j) (hlt : a j < a i) :
    StrictMonoOn (fun t => sectionVol p (balance a i j t)) (Icc 0 (halfGap a i j)) := by
  have := he.1
  exact (coordinate_balancing h hp ha ha' (by omega) hlt (he.split hp ha' hd hlt)).1

theorem RadialInput.balance (h : RadialInput n p) (hp : 2 < p) : BalanceInput n p := by
  intro a ha ha' hd i j he hlt
  have hg := halfGap_pos (ha' j) hlt
  have ht := h.eligible hp ha ha' hd he hlt (left_mem_Icc.mpr hg.le) (right_mem_Icc.mpr hg.le) hg
  simpa only [balance_zero a i j ha',halfGap] using ht

theorem balance_from_densities (h : DensityInput n p) (hp : 2 < p) : BalanceInput n p :=
  (h.radial hp).balance hp

/-- A single continuous coordinate map undoes the sorting at b.
It preserves all section volumes and all pair-sum levels everywhere. -/
theorem Orbit.restore (h : Orbit a b) :
    ∃ f : E n → E n, Continuous f ∧ f b = a ∧ ∀ x, Orbit x (f x) := by
  obtain ⟨σ,hs⟩ := h
  let g (x : E n) (k : Fin n) := if b (σ.symm k) = a k then x (σ.symm k) else -x (σ.symm k)
  let f : E n → E n := fun x => WithLp.toLp 2 (g x)
  refine ⟨f,(PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (f := g) ?_,?_,?_⟩
  · apply continuous_pi
    intro k
    unfold g
    split <;> fun_prop
  · ext k
    change g b k = a k
    have hk : |b (σ.symm k)| = |a k| := by
      have hh := (hs (σ.symm k)).symm
      rw [show σ (σ.symm k) = k from σ.apply_symm_apply k] at hh
      exact hh
    unfold g
    split
    · assumption
    · have h' := (abs_eq_abs.mp hk).resolve_left (by assumption)
      linarith
  · intro x
    refine ⟨σ.symm,fun k => ?_⟩
    change |x (σ.symm k)| = |g x k|
    unfold g
    split <;> simp

end Lp
end


#print axioms Lp.balance_from_densities
#print axioms Lp.coordinate_balancing
