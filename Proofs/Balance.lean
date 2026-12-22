import Blocks
import Kernel
import Continuity

/-! Lemma 3.1. The local differential representation, the positivity,
and the conclusion on a closed interval are kept separate. -/
noncomputable section
open Set Real MeasureTheory
namespace Lp
variable {n : ℕ} {p : ℝ} {a : E n} {i j : Fin n}

def gainAt (a : E n) (i j : Fin n) (K : ℝ → ℝ → ℝ) (δ : ℝ) :=
  PairKernel.gain K (√((a i)^2 - δ)) (√((a j)^2 + δ))

/-- These identities still have to be obtained from radial densities.
The normalization constant absorbs the volume of the lower-dimensional ball. -/
structure RadialData (p : ℝ) (a : E n) (i j : Fin n) (K : ℝ → ℝ → ℝ)
    (μ : Measure ℝ) (C : ℝ) : Prop where
  kernel : PairKernel.StrictProfile K (a j)
  mass : 0 < μ (Ioo (0:ℝ) 1)
  coeff : 0 < C
  integrable : ∀ δ ∈ Ico (0:ℝ) (halfGap a i j), 0 < (a j)^2 + δ →
    IntegrableOn (gainAt a i j K δ) (Ioo 0 1) μ
  derivative : ∀ δ ∈ Ico (0:ℝ) (halfGap a i j), 0 < (a j)^2 + δ →
    HasDerivAt (fun t => sectionVol p (balance a i j t))
      (C * ∫ v in Ioo (0:ℝ) 1, gainAt a i j K δ v ∂μ) δ

def RadialInput (n : ℕ) (p : ℝ) : Prop :=
  ∀ a : E n, ‖a‖ = 1 → (∀ k, 0 ≤ a k) → ∀ i j : Fin n, i ≠ j → a j < a i →
    Split p a (a j) (rest i j) → ∃ K μ C, RadialData p a i j K μ C

theorem RadialData.positive {K μ C} (h : RadialData p a i j K μ C)
    {δ : ℝ} (hδ : δ ∈ Ico (0:ℝ) (halfGap a i j)) (hβ : 0 < (a j)^2 + δ) :
    0 < deriv (fun t => sectionVol p (balance a i j t)) δ := by
  rw [(h.derivative δ hδ hβ).deriv]
  apply mul_pos h.coeff
  have hb := Real.sqrt_pos.2 hβ
  have ha : (a j)^2 + δ < (a i)^2 - δ := by
    have := hδ.2
    unfold halfGap at this
    linarith
  have hle : a j ≤ √((a j)^2 + δ) := by
    nlinarith [hδ.1, Real.sq_sqrt hβ.le]
  exact h.kernel.integral_pos hb hle (Real.sqrt_lt_sqrt hβ.le ha) h.mass
    (h.integrable δ hδ hβ)

theorem halfGap_pos (hj : 0 ≤ a j) (hlt : a j < a i) : 0 < halfGap a i j := by
  unfold halfGap
  nlinarith

/-- The origin derivative is available before using continuity at the endpoints. -/
theorem RadialInput.origin_positive (h : RadialInput n p)
    (ha : ‖a‖ = 1) (ha' : ∀ k, 0 ≤ a k) (hij : i ≠ j) (hlt : a j < a i)
    (hs : Split p a (a j) (rest i j)) (hj : 0 < a j) :
    0 < deriv (fun t => sectionVol p (balance a i j t)) 0 := by
  obtain ⟨K,μ,C,H⟩ := h a ha ha' i j hij hlt hs
  exact H.positive ⟨le_rfl,halfGap_pos hj.le hlt⟩ (by positivity)

end Lp
end
