import GeneralDensity
import AppendZero

/-! # Integration along a unit normal and its orthogonal plane -/

noncomputable section
open MeasureTheory Set Real Module
open scoped RealInnerProductSpace

namespace Lp.Density

variable {n : ℕ} {a : E (n+1)} (e : E n ≃ₗᵢ[ℝ] plane a)

def shift (s : ℝ) (x : E n) := embed e x + s • a

@[simp] theorem shift_zero (x : E n) : shift e 0 x = embed e x := by simp [shift]

theorem inner_shift (ha : ‖a‖ = 1) (s : ℝ) (x : E n) : ⟪a, shift e s x⟫ = s := by
  have hx : ⟪a, embed e x⟫ = 0 := (e x).property
  rw [shift, inner_add_right, hx, inner_smul_right, real_inner_self_eq_norm_sq, ha]
  ring

theorem norm_shift_sq (ha : ‖a‖ = 1) (s : ℝ) (x : E n) :
    ‖shift e s x‖ ^ 2 = ‖x‖ ^ 2 + s ^ 2 := by
  have hx : ⟪a, embed e x⟫ = 0 := (e x).property
  rw [shift, add_comm (embed e x), norm_add_sq_real, real_inner_smul_left, hx,
    norm_smul, ha, (embed e).norm_map, Real.norm_eq_abs, mul_one, sq_abs]
  ring

open Lp.AppendZero

private def rotate (ha : ‖a‖ = 1) : E (n+1) →ₗᵢ[ℝ] E (n+1) where
  toFun z := shift e (z (Fin.last n)) (dropLast z)
  map_add' z w := by
    change embed e (dropLast z + dropLast w) + (z (Fin.last n) + w (Fin.last n)) • a =
      embed e (dropLast z) + z (Fin.last n) • a + (embed e (dropLast w) + w (Fin.last n) • a)
    rw [map_add, add_smul, add_add_add_comm]
  map_smul' c z := by
    change embed e (c • dropLast z) + (c * z (Fin.last n)) • a =
      c • (embed e (dropLast z) + z (Fin.last n) • a)
    rw [map_smul, smul_add, mul_smul]
  norm_map' z := by
    have h := norm_shift_sq e ha (z (Fin.last n)) (dropLast z)
    rw [← snoc_norm, snoc_drop] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem shift_preserving (ha : ‖a‖ = 1) :
    MeasurePreserving (fun z : ℝ × E n => shift e z.1 z.2)
      ((volume : Measure ℝ).prod (volume : Measure (E n))) volume := by
  have hm : Measurable (fun z : ℝ × E n => shift e z.1 z.2) :=
    (((embed e).continuous.comp continuous_snd).add (continuous_fst.smul continuous_const)).measurable
  refine ⟨hm, ?_⟩
  rw [← (split_preserving n).map_eq, Measure.map_map hm (split_preserving n).measurable]
  exact ((rotate e ha).toLinearIsometryEquiv rfl).measurePreserving.map_eq

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

omit [NormedSpace ℝ B] in
theorem integrable_shift (ha : ‖a‖ = 1) {f : E (n+1) → B} (hf : Integrable f) :
    Integrable (fun z : ℝ × E n => f (shift e z.1 z.2))
      ((volume : Measure ℝ).prod (volume : Measure (E n))) :=
  (shift_preserving e ha).integrable_comp_of_integrable hf

theorem integral_shift (ha : ‖a‖ = 1) {f : E (n+1) → B} (hf : Integrable f) :
    (∫ z, f z) = ∫ s, ∫ x, f (shift e s x) := by
  have hm := shift_preserving e ha
  rw [← integral_prod _ (integrable_shift e ha hf)]
  exact (congrArg (fun μ => ∫ z, f z ∂μ) hm.map_eq.symm).trans
    (integral_map hm.measurable.aemeasurable (hm.map_eq.symm ▸ hf.aestronglyMeasurable))

end Lp.Density

end

