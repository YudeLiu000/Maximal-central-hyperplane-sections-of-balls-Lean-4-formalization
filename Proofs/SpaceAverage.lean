import SpaceSpherical
import OriginSymmetry

/-! Convolution of a regular radial density with an arbitrary
rotation-invariant probability measure on three-space. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Space
open Layers

def Spherical (ν : Measure (E 3)) : Prop :=
  ∀ e : E 3 ≃ₗᵢ[ℝ] E 3, MeasurePreserving e ν ν

def average (ν : Measure (E 3)) (F : E 3 → ℝ) (x : E 3) := ∫ z, F (x-z) ∂ν

variable {ν : Measure (E 3)} {F : E 3 → ℝ}

theorem Spherical.radial (h : Spherical ν) (hr : IsRadial F) :
    IsRadial (average ν F) := by
  intro x y he
  let e := flipPlane x y
  have heq : e x = y := flip_normal he
  rw [average,average,← (h e).integral_comp e.toHomeomorph.measurableEmbedding
    (fun z => F (y-z))]
  apply integral_congr_ae
  filter_upwards with z
  rw [← heq,← map_sub,hr (e (x-z)) (x-z) (e.norm_map _)]

theorem Spherical.first (h : Spherical ν) {f : ℝ → ℝ} (hc : Continuous f) (t : ℝ) :
    (∫ z, f (t-z 0) ∂ν) = offset (firstCoord ν) f t := by
  let e := LinearIsometryEquiv.neg ℝ (E := E 3)
  rw [← (h e).integral_comp e.toHomeomorph.measurableEmbedding (fun z => f (t-z 0)),
    offset,firstCoord,integral_map
      ((by fun_prop : Measurable (fun z : E 3 => z 0)).aemeasurable) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with z
  change f (t- -(z 0)) = _
  rw [sub_neg_eq_add]

variable [IsProbabilityMeasure ν]

theorem average_int (hf : Valid F) (ν : Measure (E 3)) [IsProbabilityMeasure ν] (t : ℝ) :
    Integrable (fun z : E 3 × E 2 => F (pt t z.2 - z.1)) (ν.prod volume) := by
  have hc := hf.cont
  have ht := across t
  refine (integrable_prod_iff (by fun_prop)).mpr
    ⟨Eventually.of_forall fun z => (slice_int hf z t).1,?_⟩
  simp only [Real.norm_of_nonneg (hf.nn _),(slice_int hf _ t).2]
  obtain ⟨C,hC⟩ := hf.nice.bound
  have hm := hf.nice.cont
  exact (integrable_const C).mono'
    (hm.comp (by fun_prop : Continuous (fun x : E 3 => t - x 0))).aestronglyMeasurable
    (Eventually.of_forall fun _ => hC _)

theorem average_marginal (h : Spherical ν) (hf : Valid F) :
    marginal (average ν F) = offset (firstCoord ν) (marginal F) := by
  funext t
  calc
    _ = ∫ z, ∫ y, F (pt t y-z) ∂volume ∂ν := (integral_integral_swap
      (f := fun z y => F (pt t y-z)) (average_int hf ν t)).symm
    _ = _ := by
      simp only [(slice_int hf _ t).2]
      exact h.first hf.nice.cont _

theorem nice_offset {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Nice f) (he : ∀ t, offset μ f (-t) = offset μ f t) : Nice (offset μ f) := by
  obtain ⟨B,hB⟩ := hf.bound
  have hc := hf.cont
  refine ⟨offset_cont μ hc hB,he,fun t => integral_nonneg fun _ => hf.nonneg _,?_,
    offset_int μ hc hf.integ,B,offset_bound μ hB⟩
  have hh := tendsto_integral_filter_of_dominated_convergence
    (F := fun t u => f (t+u)) (f := fun _ => (0:ℝ)) (μ := μ)
    (l := atTop) (fun _ => B)
    (Eventually.of_forall fun _ => by fun_prop)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => hB _)
    (integrable_const _) (Eventually.of_forall fun u => by
      have ht : Tendsto (fun t : ℝ => t+u) atTop atTop := by
        refine tendsto_atTop.2 fun b => ?_
        filter_upwards [eventually_ge_atTop (b-u)] with t ht
        linarith
      exact hf.vanish.comp ht)
  rw [integral_zero] at hh
  exact hh

theorem average_valid (h : Spherical ν) (hf : Valid F) : Valid (average ν F) := by
  obtain ⟨B,hB⟩ := hf.bound
  have hc := hf.cont
  refine ⟨h.radial hf.rad,?_,fun x => integral_nonneg fun _ => hf.nn _,⟨B,?_⟩,
    fun t => (average_int hf ν t).integral_prod_right,?_⟩
  · exact continuous_of_dominated (F := fun x z => F (x-z))
      (fun _ => by fun_prop) (fun _ => Eventually.of_forall fun _ => hB _)
      (integrable_const B) (Eventually.of_forall fun _ => by fun_prop)
  · intro x
    exact (norm_integral_le_of_norm_le (integrable_const B)
      (Eventually.of_forall fun z => hB (x-z))).trans_eq (by simp)
  rw [average_marginal h hf]
  apply nice_offset hf.nice
  intro t
  rw [← average_marginal h hf,projection (h.radial hf.rad),projection (h.radial hf.rad),neg_sq]

end Lp.Space
end
#print axioms Lp.Space.average_valid
