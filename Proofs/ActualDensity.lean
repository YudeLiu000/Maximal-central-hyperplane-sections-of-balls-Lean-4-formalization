import KernelDecay
import KernelAnalytic
import KernelPositive
import LayerBalance

/-! Reduction to a single fixed-product width identity for the actual
kernel. All normalization, differentiation and regularity conclusions
are unconditional for p > 2. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
variable {p : ℝ} {n : ℕ}

theorem formulas_of_generated (hp : 2 < p) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {c : ℝ} (h : ∀ r : ℝ, 0 < r →
      Width.Generated p c r (PairKernel.ray (K p (remainder p w)) r)) :
    KernelFormulas p c (K p (remainder p w)) := by
  letI := remainder_prob hp w
  exact ⟨fun _ _ ha hb => K_swap _ hp ha hb, fun _ hr => K_analytic _ hp hr,
    fun _ hr => K_decay _ hp hr, fun _ _ ha hb => K_positive hp w hw ha hb, h⟩

theorem density_of_generated (hp : 2 < p)
    (h : ∀ a : E (n+2), ‖a‖ = 1 → (∀ k, 0 ≤ a k) →
      ∀ i j : Fin (n+2), i ≠ j → a j < a i → Split p a (a j) (rest i j) →
      ∀ r : ℝ, 0 < r → Width.Generated p (a j) r
        (PairKernel.ray (K p (remainder p (tail a i j))) r)) :
    DensityInput (n+2) p := by
  apply density_of_kernels hp
  intro a ha hpos i j hij hlt hs
  exact formulas_of_generated hp (fun _ => hpos _) (h a ha hpos i j hij hlt hs)

end Lp.Layers
end
#print axioms Lp.Layers.density_of_generated
