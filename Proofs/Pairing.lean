import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The measure-preserving exchanges in Lemma 3.5.
Each summand is integrated after a different transposition. -/
noncomputable section
open MeasureTheory Filter Set
namespace Lp.Width
variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem paired_integral (s : Finset ι) (τ : ι → Ω ≃ᵐ Ω)
    (hτ : ∀ i ∈ s, MeasurePreserving (τ i) μ μ)
    {A D : Ω → ℝ} {L : ι → Ω → ℝ}
    (ha : Integrable A μ) (hd : Integrable D μ)
    (hl : ∀ i ∈ s, Integrable (L i) μ)
    (hp : ∀ᵐ x ∂μ, A x - ∑ i ∈ s, L i x ≤ D x)
    (hq : ∀ᵐ x ∂μ, ∑ i ∈ s, L i (τ i x) ≤ A x) :
    0 ≤ ∫ x, D x ∂μ := by
  have ht (i : ι) (hi : i ∈ s) : Integrable (fun x => L i (τ i x)) μ :=
    (hτ i hi).integrable_comp_of_integrable (hl i hi)
  have h₀ := integral_mono_ae (ha.sub (integrable_finset_sum s hl)) hd hp
  have h₁ := integral_mono_ae (integrable_finset_sum s ht) ha hq
  simp only [Pi.sub_apply] at h₀
  rw [integral_sub ha (integrable_finset_sum s hl),integral_finset_sum s hl] at h₀
  rw [integral_finset_sum s ht] at h₁
  have heq : (∑ i ∈ s, ∫ x, L i (τ i x) ∂μ) = ∑ i ∈ s, ∫ x, L i x ∂μ :=
    Finset.sum_congr rfl fun i hi => (hτ i hi).integral_comp' (L i)
  rw [heq] at h₁
  exact (sub_nonneg.mpr h₁).trans h₀

def psi (s : Finset ι) (B : ℝ → ℝ) (R : ι → ℝ → ℝ) (z w : ℝ) (y : ι → ℝ) :=
  max (B z - B w) 0 * ∏ i ∈ s, R i (y i)

variable {s : Finset ι} {B : ℝ → ℝ} {R : ι → ℝ → ℝ} {z w : ℝ} {y : ι → ℝ}

theorem psi_nonneg (hR : ∀ i ∈ s, ∀ u, 0 < u → 0 ≤ R i u)
    (hp : ∀ i ∈ s, 0 < y i) : 0 ≤ psi s B R z w y :=
  mul_nonneg (le_max_right _ _) (Finset.prod_nonneg fun i hi => hR i hi _ (hp i hi))

theorem psi_zero (hB : AntitoneOn B (Ioi 0)) (hw : 0 < w) (hwz : w ≤ z) :
    psi s B R z w y = 0 := by
  unfold psi
  rw [max_eq_right (sub_nonpos.mpr (hB hw (hw.trans_le hwz) hwz)),zero_mul]

theorem psi_compare (hB : AntitoneOn B (Ioi 0)) (hR : ∀ i ∈ s, ∀ u, 0 < u → 0 ≤ R i u)
    (hR' : ∀ i ∈ s, AntitoneOn (R i) (Ioi 0))
    (hp : ∀ i ∈ s, 0 < y i) {v : ℝ} (hv : 0 < v) (hvw : v ≤ w)
    {y' : ι → ℝ} (hy' : ∀ j ∈ s, y j ≤ y' j) :
    psi s B R z v y' ≤ psi s B R z w y := by
  apply mul_le_mul (max_le_max (sub_le_sub_left (hB hv (hv.trans_le hvw) hvw) _) le_rfl)
  · apply Finset.prod_le_prod
    · exact fun j hj => hR j hj _ ((hp j hj).trans_le (hy' j hj))
    exact fun j hj => hR' j hj (hp j hj) ((hp j hj).trans_le (hy' j hj)) (hy' j hj)
  · exact Finset.prod_nonneg (fun j hj => hR j hj _ ((hp j hj).trans_le (hy' j hj)))
  · exact le_max_right _ _


variable [DecidableEq ι]

def exchange (i : ι) : (Option ι → ℝ) ≃ᵐ (Option ι → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.swap none (some i))

theorem exchange_preserves [Fintype ι] (ν : Measure ℝ) [SigmaFinite ν] (i : ι) :
    MeasurePreserving (exchange i) (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) :=
  measurePreserving_piCongrLeft (fun _ => ν) (Equiv.swap none (some i))

theorem exchange_apply (x : Option ι → ℝ) (i : ι) (k : Option ι) :
    exchange i x k = x (Equiv.swap none (some i) k) := by
  have he := MeasurableEquiv.piCongrLeft_apply_apply (Equiv.swap none (some i))
    (β := fun _ => ℝ) x (Equiv.swap none (some i) k)
  simpa [exchange] using he

end Lp.Width
end
