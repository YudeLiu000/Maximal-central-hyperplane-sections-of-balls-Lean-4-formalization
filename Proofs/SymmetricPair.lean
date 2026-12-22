import WidthCharge

/-! Pairing the two orders of the distinguished widths. The common
part of the two density ratios integrates to zero by antisymmetry. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Width

theorem pair_motion {μ : Measure ℝ} [IsFiniteMeasure μ]
    {A : ℝ → ℝ → ℝ} {B : ℝ → ℝ} {C : ℝ}
    (hi : Integrable (fun u : ℝ × ℝ => A u.2 u.1) (μ.prod μ))
    (hs : ∀ w z, A z w = -A w z)
    (hm : Measurable B) (hb : ∀ᵐ z ∂μ, 0 ≤ B z ∧ B z ≤ C) :
    (∫ z, B z * (∫ w, A w z ∂μ) ∂μ) =
      ∫ z, ∫ w, A w z * max (B z - B w) 0 ∂μ ∂μ := by
  let G (u : ℝ × ℝ) := B u.1 * A u.2 u.1
  let L (u : ℝ × ℝ) := min (B u.1) (B u.2) * A u.2 u.1
  have h₁ : ∀ᵐ u : ℝ × ℝ ∂μ.prod μ, 0 ≤ B u.1 ∧ B u.1 ≤ C :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hb
  have h₂ : ∀ᵐ u : ℝ × ℝ ∂μ.prod μ, 0 ≤ B u.2 ∧ B u.2 ≤ C :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hb
  have hg : Integrable G (μ.prod μ) := by
    apply (hi.norm.const_mul C).mono' (((hm.comp measurable_fst).aestronglyMeasurable).mul
      hi.aestronglyMeasurable)
    filter_upwards [h₁] with u hu
    change ‖B u.1 * A u.2 u.1‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg hu.1]
    exact mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
  have hl : Integrable L (μ.prod μ) := by
    apply (hi.norm.const_mul C).mono'
      ((((hm.comp measurable_fst).min (hm.comp measurable_snd)).aestronglyMeasurable).mul
        hi.aestronglyMeasurable)
    filter_upwards [h₁,h₂] with u hu hv
    change ‖min (B u.1) (B u.2) * A u.2 u.1‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (le_min hu.1 hv.1)]
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hu.2) (norm_nonneg _)

  have hzero : (∫ u, L u ∂μ.prod μ) = 0 := by
    have he : (∫ u, L u ∂μ.prod μ) = -(∫ u, L u ∂μ.prod μ) := by
      rw [integral_prod _ hl]
      have hv := (integral_prod _ hl).symm.trans (integral_prod_symm _ hl)
      refine hv.trans ?_
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with z
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with w
      change min (B w) (B z) * A z w = -(min (B z) (B w) * A w z)
      rw [hs,min_comm,mul_neg]
    linarith
  simp_rw [← integral_const_mul]
  change (∫ z, ∫ w, G (z,w) ∂μ ∂μ) = _
  have he : (∫ u, G u ∂μ.prod μ) = ∫ u, G u - L u ∂μ.prod μ := by
    rw [integral_sub hg hl,hzero,sub_zero]
  rw [← integral_prod G hg, he, integral_prod (fun u => G u - L u) (hg.sub hl)]
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with w
  change B z * A w z - min (B z) (B w) * A w z = _
  rcases le_total (B z) (B w) with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h)]
    ring
  rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
  ring

end Lp.Width
end
