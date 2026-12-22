import BundleDensity

/-! Recursive insertion of blocks. The four clauses correspond to
the first pair or triple and each further convolution. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
variable {p : ℝ} {n : ℕ}

structure BlockRules (p : ℝ) : Prop where
  pair : ∀ {a : ℝ}, 0 < a →
    Realizes (fun H => act (f p a) (act (f p a) H))
  triple : ∀ {a b c : ℝ}, 0 < a → 0 < b → 0 < c → Triangle p a b c →
    Realizes (fun H => act (f p a) (act (f p b) (act (f p c) H)))
  pair_comp : ∀ {a : ℝ}, 0 < a → ∀ {T}, Realizes T →
    Realizes (fun H => act (f p a) (act (f p a) (T H)))
  triple_comp : ∀ {a b c : ℝ}, 0 < a → 0 < b → 0 < c → Triangle p a b c →
    ∀ {T}, Realizes T → Realizes (fun H => act (f p a) (act (f p b) (act (f p c) (T H))))

namespace BlockRules
variable (rules : BlockRules p)
include rules

theorem bundle_realizes {l : List ℝ} (hl : Bundle p l) (hne : l ≠ []) :
    Realizes (sweep p l) := by
  induction hl with
  | nil => exact (hne rfl).elim
  | @pair a l ha _ ih =>
    have he : sweep p (a :: a :: l) =
        fun H => act (f p a) (act (f p a) (sweep p l H)) := by
      funext H
      rw [sweep_cons,sweep_cons,plus_act p ha,plus_act p ha]
    rw [he]
    by_cases h : l = []
    · subst l
      exact rules.pair ha
    exact rules.pair_comp ha (ih h)
  | @triple a b c l ha hb hc ht _ ih =>
    have he : sweep p (a :: b :: c :: l) =
        fun H => act (f p a) (act (f p b) (act (f p c) (sweep p l H))) := by
      funext H
      rw [sweep_cons,sweep_cons,sweep_cons,plus_act p ha,plus_act p hb,plus_act p hc]
    rw [he]
    by_cases h : l = []
    · subst l
      exact rules.triple ha hb hc ht
    exact rules.triple_comp ha hb hc ht (ih h)


theorem actual_generated (hp : 2 < p) {a : E (n+2)} (ha : ∀ k, 0 ≤ a k)
    {i j : Fin (n+2)} (hij : i ≠ j) (hs : Split p a (a j) (rest i j)) {r : ℝ} (hr : 0 < r) :
    Width.Generated p (a j) r (PairKernel.ray (K p (remainder p (tail a i j))) r) := by
  by_cases hlarge : ∃ k ∈ rest i j, a j < a k
  · obtain ⟨l,m,v,hl,hl',hv,he⟩ := split_offset hp ha hij hs hlarge
    obtain ⟨G,hG,hreal⟩ := rules.bundle_realizes hl hl'
    refine blocks_generated hp hr hv hG.cont hG.anti hG.convex hG.nonneg hG.vanish hG.integ ?_
    intro H hc C hb x
    have hH : TestControl H := ⟨hc,C,hb⟩
    letI := remainder_prob hp v
    rw [he H hH, hreal _ (offset_cont _ hc hb) C (offset_bound _ hb)]
    rfl
  exact small_generated hp hr (fun k => ⟨ha _, le_of_not_gt
    (fun hgt => hlarge ⟨_,tail_mem i j hij k,hgt⟩)⟩)

theorem densities (hp : 2 < p) : DensityInput n p := by
  match n with
  | 0 =>
    intro a _ _ i
    exact Fin.elim0 i
  | 1 =>
    intro a _ _ i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  | n+2 => exact density_of_bundles hp (fun _ hl hn => rules.bundle_realizes hl hn)

end BlockRules
end Lp.Layers
end
#print axioms Lp.Layers.BlockRules.densities
#print axioms Lp.Layers.BlockRules.actual_generated
