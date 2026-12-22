import SpaceProduct

/-! The measures carried by the three-dimensional convolution densities.
The law of an independent sum is the pushforward of the product measure. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Space

def densityLaw (F : E 3 → ℝ) : Measure (E 3) :=
  volume.withDensity (fun x => ENNReal.ofReal (F x))

def sumLaw (μ ν : Measure (E 3)) : Measure (E 3) :=
  (μ.prod ν).map (fun z => z.1+z.2)

variable {ν : Measure (E 3)} {F G : E 3 → ℝ}

theorem densityLaw_set (hf : Valid F) {s : Set (E 3)} (hs : MeasurableSet s) :
    densityLaw F s = ENNReal.ofReal (∫ x in s, F x) := by
  rw [densityLaw,withDensity_apply _ hs,
    ofReal_integral_eq_lintegral_ofReal hf.integ.integrableOn (Eventually.of_forall hf.nn)]

theorem densityLaw_prob (hf : Valid F) (hu : (∫ x, F x) = 1) :
    IsProbabilityMeasure (densityLaw F) :=
  ⟨by rw [densityLaw_set hf MeasurableSet.univ,setIntegral_univ,hu,ENNReal.ofReal_one]⟩

theorem average_convolve (hf : Valid F) (G : E 3 → ℝ) :
    average (densityLaw F) G = convolve F G := by
  funext x
  rw [average,densityLaw,integral_withDensity_eq_integral_toReal_smul
    hf.cont.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    convolve]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (hf.nn _),smul_eq_mul]

theorem translate_set (F : E 3 → ℝ) {s : Set (E 3)} (hs : MeasurableSet s) (z : E 3) :
    (∫ x in s, F (x-z)) = ∫ x in (fun x => z+x) ⁻¹' s, F x := by
  have hm : Measurable (fun x : E 3 => z+x) := by fun_prop
  rw [← integral_indicator hs,← integral_indicator (hm hs),
    ← integral_add_left_eq_self _ z]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : z+x ∈ s
  · have hx' : x ∈ (fun u => z+u) ⁻¹' s := hx
    rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx',add_sub_cancel_left]
  have hx' : x ∉ (fun u => z+u) ⁻¹' s := hx
  rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx']

theorem average_law [IsProbabilityMeasure ν] (hf : Valid F) :
    densityLaw (average ν F) = sumLaw ν (densityLaw F) := by
  haveI : IsFiniteMeasure (densityLaw F) := by
    constructor
    rw [densityLaw_set hf MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top
  ext s hs
  have hc := hf.cont
  have hm : Measurable (fun z : E 3 × E 3 => z.1+z.2) := by fun_prop
  have hi : Integrable (fun z : E 3 × E 3 => F (z.2-z.1)) (ν.prod (volume.restrict s)) := by
    have hi₀ : Integrable (fun z : E 3 × E 3 => F (z.2-z.1)) (ν.prod volume) := by
      refine (integrable_prod_iff (by fun_prop)).mpr
        ⟨Eventually.of_forall fun z => hf.integ.comp_sub_right z,?_⟩
      simp only [Real.norm_of_nonneg (hf.nn _),sub_eq_add_neg,integral_add_right_eq_self F]
      exact integrable_const _
    rw [← Measure.restrict_univ (μ := ν),Measure.prod_restrict]
    exact hi₀.integrableOn
  have hd : densityLaw (average ν F) s = ENNReal.ofReal (∫ x in s, average ν F x) := by
    rw [densityLaw,withDensity_apply _ hs]
    exact (ofReal_integral_eq_lintegral_ofReal hi.integral_prod_right
      (Eventually.of_forall fun x => integral_nonneg fun z => hf.nn _)).symm
  rw [hd,sumLaw,Measure.map_apply hm hs,Measure.prod_apply (hm hs)]
  unfold average
  rw [← integral_integral_swap (f := fun z x => F (x-z)) hi,
    ofReal_integral_eq_lintegral_ofReal hi.integral_prod_left
      (Eventually.of_forall fun z => integral_nonneg fun x => hf.nn _)]
  apply lintegral_congr
  intro z
  rw [densityLaw_set hf (measurable_prodMk_left (hm hs))]
  exact congrArg ENNReal.ofReal (translate_set F hs z)

theorem convolve_law (hf : Valid F) (hg : Valid G) (hu : (∫ x, F x) = 1) :
    densityLaw (convolve F G) = sumLaw (densityLaw F) (densityLaw G) := by
  letI := densityLaw_prob hf hu
  rw [← average_convolve hf]
  exact average_law hg

end Lp.Space
end
#print axioms Lp.Space.average_law
#print axioms Lp.Space.convolve_law
