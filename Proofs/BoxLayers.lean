import BoxIntegral

noncomputable section
open Set Real MeasureTheory Filter
namespace Lp.Triple
open Layers Curv
variable {b c p β γ : ℝ}

theorem law_pos (p a : ℝ) : ∀ᵐ s ∂Width.law p a, 0 < s :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem box_nonneg (b x : ℝ) : 0 ≤ box b x := by unfold box; split <;> simp
theorem box_le (b x : ℝ) : box b x ≤ 1 := by unfold box; split <;> simp
theorem box_meas : Measurable (Function.uncurry box) := by
  unfold Function.uncurry box
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
    measurable_const measurable_const

theorem box_tail (hp : 2 < p) (hb : 0 < β) (x : ℝ) :
    (∫ w, box w x ∂Width.law p β) = f p β x := by
  rw [← width_tail hp hb x]
  apply integral_congr_ae
  filter_upwards with w
  simp [box,indicator,mem_Ioi]

theorem layer_test (hp : 2 < p) (hb : 0 < β) {F : ℝ → ℝ}
    (hm : Measurable F) {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) :
    (∫ x, f p β x * F x) = ∫ b, (∫ x, box b x * F x) ∂Width.law p β := by
  letI := width_finite hp hb
  let G := fun x b => box b x * F x
  have hi : Integrable (Function.uncurry G) (volume.prod (Width.law p β)) := by
    have hg : Measurable (Function.uncurry G) :=
      (box_meas.comp measurable_swap).mul (hm.comp measurable_fst)
    refine (integrable_prod_iff hg.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards with x
      have hb' : Measurable (fun b => box b x) :=
        box_meas.comp (by fun_prop : Measurable (fun b => (b,x)))
      refine ((integrable_const (1:ℝ)).mono' hb'.aestronglyMeasurable ?_).mul_const (F x)
      filter_upwards with b
      rw [Real.norm_of_nonneg (box_nonneg b x)]
      exact box_le b x
    · have ha := ((f_int hp hb).norm.mul_const M)
      refine ha.mono' hg.aestronglyMeasurable.norm.integral_prod_right' ?_
      filter_upwards with x
      simp only [Function.uncurry,G,norm_mul,Real.norm_of_nonneg (box_nonneg _ _),
        integral_mul_const,box_tail hp hb]
      rw [norm_norm]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  refine Eq.trans ?_ (integral_integral_swap (f := G) hi)
  apply integral_congr_ae
  filter_upwards with x
  simp only [G,integral_mul_const,box_tail hp hb]

theorem pair_boxes (hp : 2 < p) (hb : 0 < β) (hc : 0 < γ) (x : ℝ) :
    (∫ y, f p β y * f p γ (x-y)) =
      ∫ b, ∫ c, length b c x ∂Width.law p γ ∂Width.law p β := by
  rw [layer_test hp hb (F := fun y => f p γ (x-y))
    (by have := f_cont hp γ; fun_prop)
    (M := Layers.c p / γ) (fun y => by
      rw [Real.norm_of_nonneg (f_pos hp hc _).le]; exact f_le hp hc _)]
  apply integral_congr_ae
  filter_upwards [law_pos p β] with b hb'
  have hm : Measurable (fun y => box b (x-y)) :=
    box_meas.comp (by fun_prop : Measurable (fun y => (b,x-y)))
  refine Eq.trans ?_ ((layer_test hp hc hm (M := 1) (fun y => by
    rw [Real.norm_of_nonneg (box_nonneg _ _)]; exact box_le _ _)).trans ?_)
  · rw [← integral_sub_left_eq_self _ volume x]
    apply integral_congr_ae
    filter_upwards with y
    rw [sub_sub_cancel,mul_comm]
  · apply integral_congr_ae
    filter_upwards [law_pos p γ] with c hc'
    rw [← box_int hb' hc',← integral_sub_left_eq_self _ volume x]
    apply integral_congr_ae
    filter_upwards with y
    rw [sub_sub_cancel,mul_comm]

end Lp.Triple
end
#print axioms Lp.Triple.pair_boxes
