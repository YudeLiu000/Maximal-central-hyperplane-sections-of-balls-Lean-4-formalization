import PairOverlap

noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.PairOverlap
open Overlap Curv
variable {q x : ℝ}
def magnitude (q x : ℝ) := ∫ v in Ioi (0:ℝ), exp (-v) * (v * L q (x/v^q))

theorem magnitude_base :
    Integrable (fun v : ℝ => exp (-v) * v) posVol := by
  convert (wt_int (p := 1) (b := 1) (r := 1)
    one_pos one_pos (by norm_num)) using 1
  ext1 x
  simp [wt,mul_comm]

theorem magnitude_dom (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    ∀ᵐ v ∂posVol, ‖exp (-v)*(v * L q (x/v^q))‖ ≤ exp (-v) * v := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv' : 0 < v := hv
  have h := L_bounds hq.1 (show q < 1 by linarith [hq.2]) (x/v^q)
  rw [Real.norm_of_nonneg (by have := h.1; positivity)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hv'.le h.2) (exp_pos _).le

theorem magnitude_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) : Continuous (magnitude q) := by
  have hc := L_cont hq.1 (show q < 1 by linarith [hq.2])
  refine continuous_of_dominated (F := fun x v : ℝ => exp (-v)*(v*L q (x/v^q)))
    ?_ (magnitude_dom hq) magnitude_base ?_
  · intro x
    apply Measurable.aestronglyMeasurable
    fun_prop
  · exact Eventually.of_forall fun v => by fun_prop

theorem magnitude_le (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    ‖magnitude q x‖ ≤ ∫ v in Ioi (0:ℝ), exp (-v)*v :=
  norm_integral_le_of_norm_le magnitude_base (magnitude_dom hq x)

theorem magnitude_nonneg (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    0 ≤ magnitude q x := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact mul_nonneg (exp_pos _).le (mul_nonneg (le_of_lt hv)
    (L_bounds hq.1 (show q < 1 by linarith [hq.2]) _).1)

theorem magnitude_div (q : ℝ) (hx : 0 < x) :
    magnitude q x / x = mixedSlope q x := by
  rw [magnitude,mixedSlope,← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  rw [response_eq q hx hv]
  ring

theorem magnitude_vanish (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Tendsto (fun x => magnitude q x / x) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (a := ∫ v in Ioi (0:ℝ), exp (-v)*v) tendsto_id)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact div_nonneg (magnitude_nonneg hq x) hx.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans (magnitude_le hq x)) hx.le

end Lp.PairOverlap
end
