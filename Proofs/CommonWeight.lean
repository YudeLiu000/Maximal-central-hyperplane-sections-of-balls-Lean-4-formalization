import FoldRaw

/-! Integrability of the common weight on the positive quadrant. -/
noncomputable section
open Set Real MeasureTheory Filter
namespace Lp.Overlap
open Curv
variable {t q : ℝ} {F : ℝ → ℝ}

theorem common_cont (q : ℝ) (ht : 0 < t) (hf : ContinuousOn F (Ioi 0)) :
    ContinuousOn (Function.uncurry (common q t F)) (Ioi 0 ×ˢ Ioi 0) := by
  intro a ha
  have hu : 0 < a.1 := ha.1
  have hv : 0 < a.2 := ha.2
  have hr : 0 < t*(a.1/a.2)^q := by positivity
  have hh := hf.continuousAt (Ioi_mem_nhds hr)
  unfold Function.uncurry common
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.mul
  · fun_prop (disch := positivity)
  exact hh.comp (f := fun z : ℝ × ℝ => t*(z.1/z.2)^q) (by fun_prop (disch := positivity))

theorem common_meas (q : ℝ) (ht : 0 < t) (hf : ContinuousOn F (Ioi 0)) :
    AEStronglyMeasurable (Function.uncurry (common q t F)) quad := by
  rw [quad,posVol,Measure.prod_restrict]
  exact (common_cont q ht hf).aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)

/-- A single bound for both Beta averages suffices, including when
the argument t(u/v)^q tends to zero. -/
theorem common_bounded (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t)
    (hc : ContinuousOn F (Ici 0)) {C : ℝ} (hC : ∀ r ∈ Ici (0:ℝ), |F r| ≤ C) :
    Integrable (Function.uncurry (common q t F)) quad := by
  have h₁ := basic_int (by linarith [hq.1] : -1 < q)
  have h₂ := basic_int (by linarith [hq.2] : -1 < 1-q)
  apply ((h₁.mul_prod h₂).mul_const C).mono'
    (common_meas q ht (hc.mono Ioi_subset_Ici_self))
  filter_upwards [quad_ae] with a ha
  have hu := ha.1
  have hv := ha.2
  have hr : 0 < t*(a.1/a.2)^q := by positivity
  dsimp only [Function.uncurry,common]
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ exp (-a.1-a.2)*a.1^q*a.2^(1-q)),
    Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (hC _ hr.le) (by positivity)).trans_eq
  rw [sub_eq_add_neg (-a.1),Real.exp_add]
  ring

theorem common_U (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    Integrable (Function.uncurry (common q t (U q))) quad := by
  obtain ⟨hu,_,C,hC⟩ := beta_averages hq
  exact common_bounded hq ht hu (C := C) (fun r hr => (hC r hr).1)

theorem V_cont_on (hq : q ∈ Ioo (0:ℝ) (1/2)) : ContinuousOn (V q) (Ioi 0) :=
  (V_continuous hq).mono Ioi_subset_Ici_self

theorem common_V (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    Integrable (Function.uncurry (common q t (V q))) quad := by
  obtain ⟨_,hv,C,hC⟩ := beta_averages hq
  exact common_bounded hq ht hv (C := C) (fun r hr => (hC r hr).2)

end Lp.Overlap
end
