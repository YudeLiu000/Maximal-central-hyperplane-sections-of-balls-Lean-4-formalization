import SpaceConv
import MarginalLaw

/-! # One-dimensional laws of arbitrary decreasing radial densities in ℝ³
Only positive radii occur in the monotonicity hypothesis. The density need
not be continuous or bounded, and its value at the origin is immaterial. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Space
open Layers

variable {F : E 3 → ℝ} {x y : ℝ}

def RadialAnti (F : E 3 → ℝ) : Prop :=
  ∀ u v, 0 < ‖u‖ → ‖u‖ ≤ ‖v‖ → F v ≤ F u

def tailProfile (F : E 3 → ℝ) (x : ℝ) := π * ∫ u in Ioi x, kernel F u

def firstLaw (F : E 3 → ℝ) : Measure ℝ :=
  (volume.withDensity (fun u => ENNReal.ofReal (F u))).map (fun u : E 3 => u 0)

theorem RadialAnti.radial (h : RadialAnti F) : IsRadial F := by
  intro u v huv
  rcases (norm_nonneg u).eq_or_lt with hu|hu
  · have hu' := norm_eq_zero.mp hu.symm
    have hv' := norm_eq_zero.mp (hu.trans huv).symm
    rw [hu',hv']
  exact le_antisymm (h _ _ (hu.trans_eq huv) huv.ge) (h _ _ hu huv.le)

theorem norm_axis (x : ℝ) : ‖pt (√x) 0‖ = √x := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp
  rw [pt_norm,norm_zero]
  ring

theorem RadialAnti.kernel_anti (h : RadialAnti F) : AntitoneOn (kernel F) (Ioi 0) := by
  intro u hu v _ huv
  have hu' : 0 < u := hu
  apply h
  · rw [norm_axis]
    exact sqrt_pos.mpr hu'
  rw [norm_axis,norm_axis]
  exact sqrt_le_sqrt huv

theorem split_integrable (hi : Integrable F) :
    Integrable (F ∘ split.symm) ((volume : Measure ℝ).prod volume) :=
  (split_preserves.symm.integrable_comp_emb split.symm.measurableEmbedding).mpr hi

theorem tail_integrable (hi : Integrable F) (hr : IsRadial F) (hx : 0 < x) :
    IntegrableOn (kernel F) (Ioi x) := by
  have hs : volume (Ioo (0:ℝ) (√x)) ≠ 0 :=
    ((Measure.measure_Ioo_pos volume).mpr (sqrt_pos.mpr hx)).ne'
  obtain ⟨t,ht,hf⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hs
    (ae_restrict_of_ae (split_integrable hi).prod_right_ae)
  have ht₂ : t^2 ≤ x := (Real.lt_sqrt ht.1.le |>.mp ht.2).le
  exact ((projection_int hr t).mp hf).mono_set (Ioi_subset_Ioi ht₂)

theorem tail_diff (hi : Integrable F) (hr : IsRadial F) (hx : 0 < x) (hy : x ≤ y) :
    tailProfile F x - tailProfile F y = π * ∫ u in Ioc x y, kernel F u := by
  have hd : Disjoint (Ioc x y) (Ioi y) :=
    disjoint_left.mpr fun _ hu hv => not_lt_of_ge hu.2 hv
  have hl := tail_integrable hi hr hx
  rw [tailProfile,tailProfile,← Ioc_union_Ioi_eq_Ioi hy,
    setIntegral_union hd measurableSet_Ioi (hl.mono_set Ioc_subset_Ioi_self)
      (hl.mono_set (Ioi_subset_Ioi hy))]
  ring

theorem tail_support (hi : Integrable F) (ha : RadialAnti F) (hx : 0 < x) (hy : 0 < y) :
    tailProfile F x - tailProfile F y ≤ π * kernel F x * (y-x) := by
  have hconst (a b c : ℝ) (hab : a ≤ b) :
      (∫ _ in Ioc a b, c) = (b-a)*c := by
    rw [← intervalIntegral.integral_of_le hab,intervalIntegral.integral_const,smul_eq_mul]
  rcases le_total x y with h|h
  · have hc : Continuous (fun _ : ℝ => kernel F x) := continuous_const
    have hm : (∫ u in Ioc x y, kernel F u) ≤ ∫ _ in Ioc x y, kernel F x := by
      refine setIntegral_mono_on
        ((tail_integrable hi ha.radial hx).mono_set Ioc_subset_Ioi_self)
        (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc ?_
      exact fun _ hu => ha.kernel_anti hx (hx.trans hu.1) hu.1.le
    rw [tail_diff hi ha.radial hx h]
    rw [hconst _ _ _ h] at hm
    linarith only [mul_le_mul_of_nonneg_left hm Real.pi_pos.le]
  have hc : Continuous (fun _ : ℝ => kernel F x) := continuous_const
  have hm : (∫ _ in Ioc y x, kernel F x) ≤ ∫ u in Ioc y x, kernel F u := by
    refine setIntegral_mono_on (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((tail_integrable hi ha.radial hy).mono_set Ioc_subset_Ioi_self) measurableSet_Ioc ?_
    exact fun _ hu => ha.kernel_anti (hy.trans hu.1) hx hu.2
  rw [hconst _ _ _ h] at hm
  linarith only [tail_diff hi ha.radial hy h,mul_le_mul_of_nonneg_left hm Real.pi_pos.le]

theorem tail_convex (hi : Integrable F) (ha : RadialAnti F) :
    ConvexOn ℝ (Ioi 0) (tailProfile F) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha₀ hb₀ hab
  simp only [smul_eq_mul]
  let z := a*x+b*y
  have hz : 0 < z := (convex_Ioi (0:ℝ)) hx hy ha₀ hb₀ hab
  have h₁ := mul_le_mul_of_nonneg_left (tail_support hi ha hz hx) ha₀
  have h₂ := mul_le_mul_of_nonneg_left (tail_support hi ha hz hy) hb₀
  have he : a*(x-z)+b*(y-z) = 0 := by
    rw [show a*(x-z)+b*(y-z) = z-(a+b)*z by unfold z; ring,hab]
    ring
  change tailProfile F z ≤ _
  linarith only [h₁,h₂,congrArg (fun k => π*kernel F z*k) he,
    congrArg (fun k => tailProfile F z*k) hab]

theorem tail_anti (hi : Integrable F) (hn : ∀ u, 0 ≤ F u) (ha : RadialAnti F) :
    AntitoneOn (tailProfile F) (Ioi 0) := by
  intro x hx y _ h
  rw [← sub_nonneg,tail_diff hi ha.radial hx h]
  exact mul_nonneg Real.pi_pos.le (integral_nonneg fun _ => hn _)

theorem tail_nn (hn : ∀ u, 0 ≤ F u) (x : ℝ) : 0 ≤ tailProfile F x :=
  mul_nonneg Real.pi_pos.le (integral_nonneg fun _ => hn _)

theorem tail_integ (hi : Integrable F) (hr : IsRadial F) :
    Integrable (fun t : ℝ => tailProfile F (t^2)) := by
  have he : (fun t : ℝ => tailProfile F (t^2)) = marginal F :=
    funext fun t => (projection hr t).symm
  rw [he]
  exact (split_integrable hi).integral_prod_left

theorem tail_law (hi : Integrable F) (hn : ∀ u, 0 ≤ F u) (hr : IsRadial F) :
    firstLaw F = volume.withDensity (fun t : ℝ => ENNReal.ofReal (tailProfile F (t^2))) := by
  ext s hs
  have hf : Measurable (fun u : E 3 => u 0) := by fun_prop
  let A := (fun u : E 3 => u 0) ⁻¹' s
  have hA : MeasurableSet A := hf hs
  have ht := tail_integ hi hr
  rw [firstLaw,Measure.map_apply hf hs,withDensity_apply _ hA,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall hn),
    ← ofReal_integral_eq_lintegral_ofReal ht.integrableOn
      (Eventually.of_forall (fun t => tail_nn hn (t^2))),
    ← integral_indicator hA,← integral_indicator hs,split_integral _ (hi.indicator hA)]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  have hh (y : E 2) : pt t y ∈ A ↔ t ∈ s := by
    change (pt t y 0 ∈ s) ↔ _
    rw [pt_first]
  by_cases h : t ∈ s
  · have hh' (y : E 2) : A.indicator F (pt t y) = F (pt t y) :=
      indicator_of_mem ((hh y).mpr h) _
    simp only [hh',indicator_of_mem h]
    exact projection hr t
  have hh' (y : E 2) : A.indicator F (pt t y) = 0 :=
    indicator_of_notMem (fun e => h ((hh y).mp e)) _
  simp only [hh',indicator_of_notMem h,integral_zero]

theorem radial_marginal (hi : Integrable F) (hn : ∀ u, 0 ≤ F u) (ha : RadialAnti F) :
    RadialMarginal (firstLaw F) (tailProfile F) where
  anti := tail_anti hi hn ha
  convex := tail_convex hi ha
  nonneg := fun x _ => tail_nn hn x
  integ := tail_integ hi ha.radial
  law := tail_law hi hn ha.radial

theorem integrable_of_unit (h : (∫ u, F u) = 1) : Integrable F := by
  by_contra hi
  exact zero_ne_one ((integral_undef hi).symm.trans h)

theorem first_probability (hn : ∀ u, 0 ≤ F u) (h : (∫ u, F u) = 1) :
    IsProbabilityMeasure (firstLaw F) := by
  constructor
  rw [firstLaw,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_unit h) (Eventually.of_forall hn),
    h,ENNReal.ofReal_one]

end Lp.Space
end
#print axioms Lp.Space.radial_marginal
