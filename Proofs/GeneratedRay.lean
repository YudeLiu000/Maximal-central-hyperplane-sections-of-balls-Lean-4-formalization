import RayFormula
import Balance

noncomputable section
open Set Real Filter MeasureTheory Topology
namespace Lp.Width

/-- Three operations in Lemma 3.5. Start with even exponents k.
Pointwise limiting laws cover both the uniform ball and the point mass.
A final positive mixture allows radial superlevel sets of different radii. -/
inductive Generated (p c r : ℝ) : (ℝ → ℝ) → Prop
| smooth {g : ℝ → ℝ} {m : ℕ} {d : Fin m → ℝ} {R C : ℝ} {k : ℕ} :
    0 < R → 0 < C → 2 ≤ k → Even k → (∀ i, 0 < d i ∧ d i ≤ c) →
    (∀ x, 0 < x → DifferentiableAt ℝ g x) →
    (∀ x, 0 < x → c < x → r < x^2 →
      WidthFormula p r x m d (radialMarginal R C k) (deriv g x)) →
    Generated p c r g
| limit {g : ℝ → ℝ} {fs : ℕ → ℝ → ℝ} :
    (∀ n, Generated p c r (fs n)) →
    (∀ x, 0 < x → Tendsto (fun n => fs n x) atTop (𝓝 (g x))) →
    Generated p c r g
| mixture {g : ℝ → ℝ} {fs : ℝ → ℝ → ℝ} {μ : Measure ℝ} :
    (∀ t, Generated p c r (fs t)) →
    (∀ x, 0 < x → Integrable (fun t => fs t x) μ) →
    (∀ x, 0 < x → g x = ∫ t, fs t x ∂μ) →
    Generated p c r g

variable {p c r x y : ℝ} {g : ℝ → ℝ}

theorem Generated.ordered (h : Generated p c r g) (hp : 2 < p) (hr : 0 < r)
    (hx : 0 < x) (hc : c ≤ x) (hs : r ≤ x^2) (hy : x ≤ y) : g y ≤ g x := by
  induction h with
  | @smooth g m d R C k hR hC hk he hd hdiff hf =>
    have hh : DifferentiableOn ℝ g (Icc x y) := fun u hu =>
      (hdiff u (hx.trans_le hu.1)).differentiableWithinAt
    have hm : AntitoneOn g (Icc x y) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x y) hh.continuousOn (hh.mono interior_subset)
      intro u hu
      rw [interior_Icc] at hu
      have hu' := hx.trans hu.1
      have ht : r < u^2 := by nlinarith [hu.1]
      exact (hf u hu' (hc.trans_lt hu.1) ht).sign hp hr hu' ht
        (fun i => ⟨(hd i).1, (hd i).2.trans (hc.trans hu.1.le)⟩) hR hC hk he
    exact hm (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy
  | limit _ hf ih =>
    exact le_of_tendsto_of_tendsto (hf y (hx.trans_le hy)) (hf x hx) (Eventually.of_forall ih)
  | mixture _ hi hf ih =>
    rw [hf y (hx.trans_le hy),hf x hx]
    exact integral_mono (hi y (hx.trans_le hy)) (hi x hx) ih


theorem Generated.nonpos (h : Generated p c r g) (hp : 2 < p) (hr : 0 < r)
    (hx : 0 < x) (hc : c < x) (hs : r < x^2) : deriv g x ≤ 0 := by
  let V := {u : ℝ | 0 < u ∧ c < u ∧ r < u^2}
  have ho : IsOpen V :=
    (isOpen_lt continuous_const continuous_id).inter
      ((isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const (continuous_id.pow 2)))
  have hx' : x ∈ V := ⟨hx,hc,hs⟩
  have hm : AntitoneOn g V := fun _ ha _ _ hle =>
    h.ordered hp hr ha.1 ha.2.1.le ha.2.2.le hle
  rw [← derivWithin_of_isOpen ho hx']
  exact hm.derivWithin_nonpos

end Lp.Width
namespace Lp
variable {n : ℕ} {p : ℝ}
open PairKernel

/-- Obligations on a density at zero. Weak and strict monotonicity
are conclusions of the width argument. -/
structure KernelFormulas (p c : ℝ) (K : ℝ → ℝ → ℝ) : Prop where
  swap : ∀ a b : ℝ, 0 < a → 0 < b → K a b = K b a
  analytic : ∀ r : ℝ, 0 < r → AnalyticOnNhd ℝ (ray K r) (Ioi 0)
  decay : ∀ r : ℝ, 0 < r → Tendsto (ray K r) atTop (𝓝 0)
  positive : ∀ a b : ℝ, 0 < a → 0 < b → 0 < K a b
  representation : ∀ r : ℝ, 0 < r → Width.Generated p c r (ray K r)

theorem KernelFormulas.profile {c : ℝ} {K : ℝ → ℝ → ℝ} (h : KernelFormulas p c K)
    (hp : 2 < p) : Profile K c where
  swap := h.swap
  analytic := h.analytic
  decay := h.decay
  positive := h.positive
  ordered r hr _ hx hc hs _ hxy := (h.representation r hr).ordered hp hr hx hc hs hxy

/-- Differential identities connecting intrinsic volume and the two-width comparison. -/
def DensityInput (n : ℕ) (p : ℝ) : Prop :=
  ∀ a : E n, ‖a‖ = 1 → (∀ k, 0 ≤ a k) → ∀ i j : Fin n, i ≠ j → a j < a i →
    Split p a (a j) (rest i j) → ∃ (K : ℝ → ℝ → ℝ) (μ : Measure ℝ) (C : ℝ),
    KernelFormulas p (a j) K ∧ 0 < μ (Ioo (0:ℝ) 1) ∧ 0 < C ∧
    ∀ δ ∈ Ico (0:ℝ) (halfGap a i j), 0 < (a j)^2 + δ →
      IntegrableOn (gainAt a i j K δ) (Ioo 0 1) μ ∧
      HasDerivAt (fun t => sectionVol p (balance a i j t))
        (C * ∫ v in Ioo (0:ℝ) 1, gainAt a i j K δ v ∂μ) δ

theorem DensityInput.radial (h : DensityInput n p) (hp : 2 < p) : RadialInput n p := by
  intro a ha hpos i j hij hlt hs
  obtain ⟨K,μ,C,hk,hm,hc,hd⟩ := h a ha hpos i j hij hlt hs
  exact ⟨K,μ,C,(hk.profile hp).toStrict,hm,hc,fun δ hδ hβ => (hd δ hδ hβ).1,
    fun δ hδ hβ => (hd δ hδ hβ).2⟩

end Lp
end
