import LocalShape
import BundleClosure
import BlockProfile

/-! Every admissible split now supplies the actual density identities,
the fixed-product comparison and its strict balancing consequence. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
variable {p : ℝ} {n : ℕ}

theorem block_rules (hp : 2 < p) : BlockRules p where
  pair := fun ha => pair_realizes hp ha
  triple := fun ha hb hc ht => triple_realizes hp ha hb hc ht
  pair_comp := fun {_} ha {_} h => pair_comp hp ha h
  triple_comp := fun {_ _ _} ha hb hc ht {_} h => triple_comp hp ha hb hc ht h

theorem actual_generated (hp : 2 < p) {a : E (n+2)} (ha : ∀ k, 0 ≤ a k)
    {i j : Fin (n+2)} (hij : i ≠ j) (hs : Split p a (a j) (rest i j)) {r : ℝ} (hr : 0 < r) :
    Width.Generated p (a j) r (PairKernel.ray (K p (remainder p (tail a i j))) r) :=
  (block_rules hp).actual_generated hp ha hij hs hr

theorem full_density (hp : 2 < p) : DensityInput n p :=
  (block_rules hp).densities hp

theorem full_balance (hp : 2 < p) : BalanceInput n p :=
  balance_from_densities (full_density hp) hp

end Lp.Layers
end
#print axioms Lp.Layers.actual_generated
#print axioms Lp.Layers.full_density
#print axioms Lp.Layers.full_balance
