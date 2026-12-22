import BoxLayers

noncomputable section
open Set MeasureTheory Real Filter
namespace Lp.Triple
open Layers
variable {p α β γ : ℝ}

def two (p β γ t : ℝ) := ∫ y, f p β y * f p γ (t-y)

theorem two_integrable (hp : 2 < p) (hb : 0 < β) (hc : 0 < γ) (t : ℝ) :
    Integrable (fun y => f p β y * f p γ (t-y)) := by
  have hc₁ := f_cont hp β
  have hc₂ := f_cont hp γ
  apply ((f_int hp hb).mul_const (Layers.c p/γ)).mono' (by fun_prop)
  filter_upwards with y
  rw [Real.norm_of_nonneg (mul_pos (f_pos hp hb _) (f_pos hp hc _)).le]
  exact mul_le_mul_of_nonneg_left (f_le hp hc _) (f_pos hp hb _).le

theorem two_pos_real (hp : 2 < p) (hb : 0 < β) (hc : 0 < γ) (t : ℝ) :
    0 < two p β γ t := by
  have h (y : ℝ) : 0 < f p β y * f p γ (t-y) :=
    mul_pos (f_pos hp hb _) (f_pos hp hc _)
  apply (integral_pos_iff_support_of_nonneg (fun y => (h y).le) (two_integrable hp hb hc t)).mpr
  apply (isOpen_univ.measure_pos (volume : Measure ℝ) univ_nonempty).trans_le
  exact measure_mono fun x _ => (h x).ne'

theorem two_cont (hp : 2 < p) (hb : 0 < β) (hc : 0 < γ) :
    Continuous (two p β γ) := by
  have hf := f_cont hp γ
  refine continuous_of_dominated (F := fun t y => f p β y * f p γ (t-y))
    (fun t => (two_integrable hp hb hc t).aestronglyMeasurable) ?_
    ((f_int hp hb).mul_const (Layers.c p/γ)) ?_
  · intro t
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_pos (f_pos hp hb _) (f_pos hp hc _)).le]
    exact mul_le_mul_of_nonneg_left (f_le hp hc _) (f_pos hp hb _).le
  · exact Eventually.of_forall fun y => by fun_prop

theorem length_int (hp : 2 < p) (hc : 0 < γ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Integrable (fun c => length b c t) (Width.law p γ) := by
  letI := width_finite hp hc
  have he : box b = (Ioo (-b) b).indicator (fun _ => (1:ℝ)) := by
    ext x
    simp [box,abs_lt,indicator,mem_Ioo]
  have hi : Integrable (box b) := by
    rw [he]
    exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo
  apply (integrable_const (∫ x, box b x)).mono' (by unfold length; fun_prop)
  filter_upwards [law_pos p γ] with c hc'
  rw [← box_int hb hc' t]
  apply norm_integral_le_of_norm_le hi
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (box_nonneg _ _) (box_nonneg _ _))]
  exact mul_le_of_le_one_right (box_nonneg _ _) (box_le _ _)

theorem length_avg_int (hp : 2 < p) (hb : 0 < β) (hc : 0 < γ) (t : ℝ) :
    Integrable (fun b => ∫ c, length b c t ∂Width.law p γ) (Width.law p β) := by
  by_contra hn
  exact (two_pos_real hp hb hc t).ne' ((pair_boxes hp hb hc t).trans (integral_undef hn))

theorem kd_averaged (hp : 2 < p) (hb : 0 < β) (hc : 0 < γ) (a t : ℝ) :
    two p β γ (t+a) - two p β γ (t-a) =
      ∫ b, ∫ c, kd a b c t ∂Width.law p γ ∂Width.law p β := by
  unfold two
  rw [pair_boxes hp hb hc,pair_boxes hp hb hc,← integral_sub
    (length_avg_int hp hb hc _) (length_avg_int hp hb hc _)]
  apply integral_congr_ae
  filter_upwards [law_pos p β] with b hb'
  exact (integral_sub (length_int hp hc hb' _) (length_int hp hc hb' _)).symm

end Lp.Triple
end
