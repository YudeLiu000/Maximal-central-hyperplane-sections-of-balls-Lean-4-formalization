import BlockCore

noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Layers
variable {F G H : ℝ → ℝ} {B : ℝ}

theorem act_bound (hf : Nice F) (hc : Continuous H) (hB : ∀ x, ‖H x‖ ≤ B) (t : ℝ) :
    ‖act F H t‖ ≤ (∫ y, ‖F y‖) * B := by
  have _ := hc
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hf.integ.norm.mul_const B)
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

theorem act_cont (hf : Nice F) (hc : Continuous H) (hB : ∀ x, ‖H x‖ ≤ B) :
    Continuous (act F H) := by
  have := hf.cont
  refine continuous_of_dominated (F := fun t y => F y * H (t-y))
    (fun _ => by fun_prop) ?_ (hf.integ.norm.mul_const B)
    (Eventually.of_forall fun _ => by fun_prop)
  intro t
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

theorem Nice.act_nice (hf : Nice F) (hg : Nice G) : Nice (act F G) := by
  obtain ⟨B,hB⟩ := hg.bound
  have hfc := hf.cont
  have hgc := hg.cont
  refine ⟨act_cont hf hg.cont hB,?_,?_,?_,?_,_,act_bound hf hg.cont hB⟩
  · intro t
    rw [act,act,← integral_neg_eq_self]
    apply integral_congr_ae
    filter_upwards with y
    rw [hf.even,show -t - -y = -(t-y) by ring,hg.even]
  · exact fun t => integral_nonneg fun x => mul_nonneg (hf.nonneg _) (hg.nonneg _)
  · have h := tendsto_integral_filter_of_dominated_convergence
      (F := fun t y => F y * G (t-y)) (f := fun _ => (0:ℝ)) (μ := volume)
      (l := atTop) (fun y => ‖F y‖ * B)
      (Eventually.of_forall fun _ => by fun_prop)
      (Eventually.of_forall fun t => Eventually.of_forall fun y =>
        (norm_mul (F y) (G (t-y))).trans_le
          (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))) (hf.integ.norm.mul_const B)
      (Eventually.of_forall fun y => by
        have he : Tendsto (fun t : ℝ => t-y) atTop atTop := by
          refine tendsto_atTop.2 fun b => ?_
          filter_upwards [eventually_ge_atTop (b+y)] with t ht
          exact le_sub_iff_add_le.mpr ht
        simpa only [Function.comp_def,mul_zero] using (hg.vanish.comp he).const_mul (F y))
    rw [integral_zero] at h
    exact h
  · exact (hf.integ.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg.integ).integral_prod_left

theorem act_comm (F G : ℝ → ℝ) : act F G = act G F := by
  funext x
  rw [act,act,← integral_sub_left_eq_self _ volume x]
  apply integral_congr_ae
  filter_upwards with y
  rw [sub_sub_cancel,mul_comm]

theorem bounded_convolution {f g H : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hm : Measurable H) (hb : ∀ x, ‖H x‖ ≤ B) :
    (∫ s, (∫ t, f t * g (s-t)) * H s) =
      ∫ t, f t * ∫ y, g y * H (t+y) := by
  let A := fun s t => f t * g (s-t) * H s
  have hi : Integrable (Function.uncurry A) (volume.prod volume) := by
    have h₁ : Integrable (fun z : ℝ × ℝ => f z.2 * g (z.1-z.2)) (volume.prod volume) :=
      hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg
    refine (h₁.norm.mul_const B).mono' (h₁.aestronglyMeasurable.mul
      (hm.comp measurable_fst).aestronglyMeasurable) ?_
    filter_upwards with z
    simp only [Function.uncurry,A,norm_mul]
    exact mul_le_mul_of_nonneg_left (hb z.1)
      (mul_nonneg (norm_nonneg (f z.2)) (norm_nonneg (g (z.1-z.2))))
  simp_rw [← integral_mul_const]
  apply (integral_integral_swap (f := A) hi).trans
  apply integral_congr_ae
  filter_upwards with t
  rw [← integral_add_left_eq_self _ t,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp [A,mul_assoc]

theorem act_assoc (hf : Nice F) (hg : Nice G) (hc : Continuous H) (hB : ∀ x, ‖H x‖ ≤ B) :
    act F (act G H) = act (act F G) H := by
  ext x
  have h := bounded_convolution hf.integ hg.integ
    (H := fun y => H (x-y)) (by fun_prop) (fun y => hB (x-y))
  simp_rw [← sub_sub] at h
  exact h.symm

end Lp.Layers
end
