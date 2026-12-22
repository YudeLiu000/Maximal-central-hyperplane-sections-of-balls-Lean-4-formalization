import PairSlope
import CurvModel

noncomputable section
open Real Set MeasureTheory
namespace Lp.Overlap
open Curv
variable {q x y : ℝ}

def response (q x v : ℝ) := v^(1-q) * Real.exp (-v) * M q (x/(v^q))
def mixedSlope (q x : ℝ) := ∫ v in Ioi (0:ℝ), response q x v

theorem response_eq (q : ℝ) (hx : 0 < x) {v : ℝ} (hv : 0 < v) :
    response q x v = v * Real.exp (-v) * L q (x/(v^q)) / x := by
  have hp : 0 < v^q := Real.rpow_pos_of_pos hv _
  rw [response,M,if_neg (div_pos hx hp).ne',Real.rpow_sub hv,Real.rpow_one]
  field_simp

theorem response_int (hq : 0 < q) (hq' : q < 1) (hx : 0 < x) :
    IntegrableOn (response q x) (Ioi 0) := by
  have hi := (wt_int (p := 1) (b := 1) (r := 1) one_pos one_pos (by norm_num)).div_const x
  refine hi.mono' ?_ ?_
  · have hm : Measurable (M q) := M_meas hq hq'
    apply Measurable.aestronglyMeasurable
    unfold response
    fun_prop
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with v hv
  have hv' : 0 < v := hv
  have hL := L_bounds hq hq' (x/v^q)
  rw [response_eq q hx hv',Real.norm_of_nonneg
    (div_nonneg (mul_nonneg (by positivity) hL.1) hx.le)]
  simp only [wt,Real.rpow_one,neg_mul,one_mul]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hL.2) hx.le

theorem response_strict (hq : 0 < q) (hq' : q < 1) (hx : 0 < x) (hxy : x < y)
    {v : ℝ} (hv : y^(1/q) < v) : response q y v < response q x v := by
  have hy := hx.trans hxy
  have hv₀ := (Real.rpow_pos_of_pos hy (1/q)).trans hv
  have h := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hy (1/q)).le hv hq
  rw [← Real.rpow_mul hy.le, one_div_mul_cancel hq.ne', Real.rpow_one] at h
  have hp := Real.rpow_pos_of_pos hv₀ q
  have hle := div_lt_div_of_pos_right hxy hp
  have hb : y/v^q < b q := ((div_lt_one hp).mpr h).trans (b_gt hq')
  exact mul_lt_mul_of_pos_left (M_strict hq hq' ⟨div_pos hx hp,hle.trans hb⟩
    ⟨div_pos hy hp,hb⟩ hle) (mul_pos (Real.rpow_pos_of_pos hv₀ (1-q)) (Real.exp_pos _))
theorem mixedSlope_anti (hq : 0 < q) (hq' : q < 1) : StrictAntiOn (mixedSlope q) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have ix := response_int hq hq' hx'
  have iy := response_int hq hq' hy'
  let F := fun v => response q x v - response q y v
  have hi : IntegrableOn F (Ioi 0) := ix.sub iy
  have hn : 0 ≤ᵐ[posVol] F := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with v hv
    have hv' : 0 < v := hv
    have hp : 0 < v^q := Real.rpow_pos_of_pos hv' _
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (M_anti hq hq'
      (div_pos hx' hp) (div_pos hy' hp) (div_le_div_of_nonneg_right hxy.le hp.le)) (by positivity))
  have hs : Ioi (y^(1/q)) ⊆ Function.support F ∩ Ioi (0:ℝ) := by
    intro u hu
    exact ⟨(sub_pos.mpr (response_strict hq hq' hx' hxy hu)).ne',
      (Real.rpow_pos_of_pos hy' (1/q)).trans hu⟩
  have hp : 0 < ∫ v in Ioi (0:ℝ), F v := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr
    exact (isOpen_Ioi.measure_pos volume nonempty_Ioi).trans_le (measure_mono hs)
  unfold F at hp
  rw [integral_sub ix iy] at hp
  exact sub_pos.mp hp

end Lp.Overlap
end
#print axioms Lp.Overlap.mixedSlope_anti
