import WindowBounds
import SumDensity
noncomputable section
open Set Real MeasureTheory Filter
namespace Lp.Triple
open Layers Curv
variable {p α β γ u v : ℝ}

def crossTerm (A B : ℝ → ℝ) (u v : ℝ) (z : ℝ × ℝ) :=
  A z.1 * B z.2 * cmp u v z.1 z.2

theorem cross_int {A B : ℝ → ℝ} (ha : Integrable A posVol) (hb : Integrable B posVol)
    (hu : 0 < u) (hv : u < v) :
    Integrable (crossTerm A B u v) quad := by
  have hi := ha.mul_prod hb
  refine hi.norm.mono' (hi.aestronglyMeasurable.mul (cmp_cont hu hv).aestronglyMeasurable) ?_
  filter_upwards [quad_ae] with z hz
  rw [crossTerm,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg (A z.1 * B z.2)) (cmp_le hu hv hz.1 hz.2)

theorem cross_pos {A B : ℝ → ℝ} (ha : Integrable A posVol) (hb : Integrable B posVol)
    (hpos : ∀ x, 0 < x → 0 < B x)
    (hm : StrictMonoOn (fun x => A x / B x) (Ioi 0)) (hu : 0 < u) (hv : u < v) :
    0 < ∫ z, crossTerm A B u v z ∂quad := by
  let F := crossTerm A B u v
  have hi : Integrable F quad := cross_int ha hb hu hv
  have hj : Integrable (fun z => F z.swap) quad := hi.swap
  have he (z : ℝ × ℝ) : F z + F z.swap =
      (A z.1 * B z.2 - A z.2 * B z.1)*cmp u v z.1 z.2 := by
    dsimp only [F,crossTerm,Prod.fst_swap,Prod.snd_swap]
    rw [cmp_swap u v z.1 z.2]
    ring
  have hn : 0 ≤ᵐ[quad] (fun z => F z + F z.swap) := by
    filter_upwards [quad_ae] with z hz
    rw [he]
    exact paired_nonneg hpos hm hu hv hz.1 hz.2
  have hp : 0 < ∫ z, F z + F z.swap ∂quad := by
    apply (integral_pos_iff_support_of_nonneg_ae hn (hi.add hj)).mpr
    rw [quad,posVol,Measure.prod_restrict,Measure.restrict_apply'
      (measurableSet_Ioi.prod measurableSet_Ioi)]
    let R := Ioo (v+u/2) (v+u) ×ˢ Ioo v (v+u/2)
    have hr : 0 < (volume.prod volume) R := by
      unfold R
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos
        (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (by linarith))).ne'
        (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (by linarith))).ne'
    apply hr.trans_le
    apply measure_mono
    intro z hz
    constructor
    · exact ((he z).trans_ne (paired_pos hpos hm hu hv hz.1 hz.2).ne')
    · exact ⟨show 0 < z.1 by linarith [hz.1.1],show 0 < z.2 by linarith [hz.2.1]⟩
  rw [integral_add hi hj,quad,integral_prod_swap] at hp
  change 0 < ∫ z, F z ∂posVol.prod posVol
  linarith

end Lp.Triple
end
