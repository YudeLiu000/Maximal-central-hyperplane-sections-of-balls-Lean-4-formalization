import SpaceProjection
import GeneralProduct

/-! # From a probability law on ℝ³ to the fixed-product inequality -/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Space
open Layers

variable {F : E 3 → ℝ} {μ : Measure (E 3)}

theorem RadialAnti.meas (h : RadialAnti F) : Measurable F := by
  have hk : Measurable (kernel F) := by
    apply measurable_of_restrict_of_restrict_compl (measurableSet_Ioi (a := (0:ℝ)))
    · have ht : Antitone ((Ioi (0:ℝ)).restrict (kernel F)) :=
        fun u v huv => h.kernel_anti u.property v.property huv
      exact ht.measurable
    have hc : (((Ioi (0:ℝ))ᶜ).restrict (kernel F)) = fun _ => F (pt 0 0) := by
      funext u
      have hu : (u:ℝ) ≤ 0 := le_of_not_gt u.property
      change kernel F u = _
      rw [kernel,Real.sqrt_eq_zero_of_nonpos hu]
    rw [hc]
    exact measurable_const
  have he : F = fun u => kernel F (‖u‖^2) := funext (radial_kernel h.radial)
  rw [he]
  exact hk.comp (by fun_prop : Measurable (fun u : E 3 => ‖u‖^2))

def firstCoord (μ : Measure (E 3)) : Measure ℝ := μ.map (fun u : E 3 => u 0)

instance firstCoord_prob [IsProbabilityMeasure μ] : IsProbabilityMeasure (firstCoord μ) :=
  Measure.isProbabilityMeasure_map (show Measurable (fun u : E 3 => u 0) by fun_prop).aemeasurable

def RadialRemainder (μ : Measure (E 3)) : Prop :=
  μ = Measure.dirac 0 ∨ ∃ F : E 3 → ℝ, (∀ u, 0 ≤ F u) ∧ RadialAnti F ∧
    μ = volume.withDensity (fun u => ENNReal.ofReal (F u))

theorem normalized_density [IsProbabilityMeasure μ] (hn : ∀ u, 0 ≤ F u) (ha : RadialAnti F)
    (he : μ = volume.withDensity (fun u => ENNReal.ofReal (F u))) :
    (∫ u, F u) = 1 := by
  have hm : μ univ = 1 := measure_univ
  rw [he,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hm
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) ha.meas.aestronglyMeasurable,
    hm,ENNReal.toReal_one]

theorem represented_marginal [IsProbabilityMeasure μ] (hn : ∀ u, 0 ≤ F u) (ha : RadialAnti F)
    (he : μ = volume.withDensity (fun u => ENNReal.ofReal (F u))) :
    RadialMarginal (firstCoord μ) (tailProfile F) := by
  have hi := integrable_of_unit (normalized_density hn ha he)
  rw [he]
  exact radial_marginal hi hn ha

theorem RadialRemainder.project [IsProbabilityMeasure μ] (h : RadialRemainder μ) :
    IndependentRadial (firstCoord μ) := by
  rcases h with h|⟨F,hn,ha,he⟩
  · left
    rw [firstCoord,h,Measure.map_dirac (by fun_prop)]
    rfl
  exact Or.inr ⟨tailProfile F,represented_marginal hn ha he⟩

theorem RadialRemainder.of_profile {f : ℝ → ℝ} (hn : ∀ r, 0 ≤ f r)
    (ha : AntitoneOn f (Ioi 0))
    (he : μ = volume.withDensity (fun u : E 3 => ENNReal.ofReal (f ‖u‖))) :
    RadialRemainder μ :=
  Or.inr ⟨fun u => f ‖u‖,fun _ => hn _,fun _ _ hu h => ha hu (hu.trans_le h) h,he⟩

theorem RadialRemainder.product [IsProbabilityMeasure μ] (h : RadialRemainder μ)
    {p α β α' β' : ℝ} {m : ℕ} {v : Fin m → ℝ}
    (hp : 2 < p) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ α)
    (hb : 0 < β) (ha : β ≤ α) (hlt : α < α') (he : α*β = α'*β') :
    K p (addLaw (firstCoord μ) (remainder p v)) α' β' <
      K p (addLaw (firstCoord μ) (remainder p v)) α β :=
  product_strict hp hv h.project hb ha hlt he

theorem RadialRemainder.ray [IsProbabilityMeasure μ] (h : RadialRemainder μ)
    {p r : ℝ} {m : ℕ} {v : Fin m → ℝ}
    (hp : 2 < p) (hv : ∀ i, 0 ≤ v i) (hr : 0 < r) :
    StrictAntiOn (PairKernel.ray (K p (addLaw (firstCoord μ) (remainder p v))) r)
      {a | 0 < a ∧ r/a ≤ a ∧ ∀ j, v j ≤ a} :=
  product_ray hp hv h.project hr

end Lp.Space
end

#print axioms Lp.Space.RadialRemainder.project
#print axioms Lp.Space.RadialRemainder.product
#print axioms Lp.Space.RadialRemainder.ray
