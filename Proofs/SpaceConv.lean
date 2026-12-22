import SpacePlane
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Space
open Layers

structure Valid (F : E 3 → ℝ) : Prop where
  rad : IsRadial F
  cont : Continuous F
  nn : ∀ x, 0 ≤ F x
  bound : ∃ C, ∀ x, ‖F x‖ ≤ C
  slice : ∀ t, Integrable (fun y => F (pt t y))
  nice : Nice (marginal F)

variable {F G : E 3 → ℝ}

theorem Valid.integ (h : Valid F) : Integrable F := by
  rw [← split_preserves.symm.integrable_comp_emb split.symm.measurableEmbedding]
  have hc : Continuous (F ∘ split.symm) := h.cont.comp pt_cont
  apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall h.slice,?_⟩
  simp only [Function.comp_apply,Real.norm_of_nonneg (h.nn _)]
  exact h.nice.integ

theorem split_integral (F : E 3 → ℝ) (hi : Integrable F) :
    (∫ z, F z) = ∫ t : ℝ, ∫ y : E 2, F (pt t y) := by
  rw [← split_preserves.symm.integral_comp' F]
  exact integral_prod _ ((split_preserves.symm.integrable_comp_emb
    split.symm.measurableEmbedding).mpr hi)

def convolve (F G : E 3 → ℝ) (x : E 3) := ∫ z, F z * G (x-z)

theorem radial_conv (hf : Valid F) (hg : Valid G) : IsRadial (convolve F G) := by
  intro x y h
  let e := flipPlane x y
  have hm : MeasurePreserving e := e.measurePreserving
  have he : e x = y := flip_normal h
  rw [convolve,convolve,← hm.integral_comp e.toHomeomorph.measurableEmbedding
    (fun z => F z * G (y-z))]
  apply integral_congr_ae
  filter_upwards with z
  rw [← he,← map_sub,hf.rad (e z) z (e.norm_map z),hg.rad (e (x-z)) (x-z) (e.norm_map _)]

theorem Valid.product (hf : Valid F) (hg : Valid G) (t : ℝ) :
    Integrable (fun z : E 3 => F z * marginal G (t-z 0)) := by
  obtain ⟨B,hB⟩ := hg.nice.bound
  have hc := hf.cont
  have hg' := hg.nice.cont
  apply (hf.integ.norm.mul_const B).mono' (by fun_prop)
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

theorem slice_int (hg : Valid G) (z : E 3) (t : ℝ) :
    Integrable (fun y => G (pt t y - z)) ∧
    (∫ y, G (pt t y - z)) = marginal G (t-z 0) := by
  obtain ⟨⟨s,w⟩,rfl⟩ := split.symm.surjective z
  change Integrable (fun y => G (pt t y - pt s w)) ∧
    (∫ y, G (pt t y - pt s w)) = marginal G (t-pt s w 0)
  simp_rw [pt_sub,pt_first]
  simp only [sub_eq_add_neg]
  exact ⟨(hg.slice (t+-s)).comp_add_right (-w),integral_add_right_eq_self
    (fun y => G (pt (t+-s) y)) (-w)⟩

theorem conv_int (hf : Valid F) (hg : Valid G) (t : ℝ) :
    Integrable (fun x : E 3 × E 2 => F x.1 * G (pt t x.2-x.1)) (volume.prod volume) := by
  have hc := hf.cont
  have hc' := hg.cont
  have ht := across t
  refine (integrable_prod_iff (by fun_prop)).mpr ⟨Eventually.of_forall (fun z =>
    ((slice_int hg z t).1.const_mul (F z))),?_⟩
  simp only [Real.norm_of_nonneg (mul_nonneg (hf.nn _) (hg.nn _)),integral_const_mul,
    (slice_int hg _ t).2]
  exact hf.product hg t

theorem marginal_convolve (hf : Valid F) (hg : Valid G) :
    marginal (convolve F G) = act (marginal F) (marginal G) := by
  funext t
  have hi := conv_int hf hg t
  calc
    _ = ∫ z, ∫ y, F z * G (pt t y-z) := (integral_integral_swap
      (f := fun z y => F z * G (pt t y-z)) hi).symm
    _ = ∫ z, F z * marginal G (t-z 0) := by
      simp only [integral_const_mul,(slice_int hg _ t).2]
    _ = _ := by
      rw [split_integral _ (hf.product hg t)]
      simp only [pt_first,integral_mul_const,act,marginal]

end Lp.Space
end
