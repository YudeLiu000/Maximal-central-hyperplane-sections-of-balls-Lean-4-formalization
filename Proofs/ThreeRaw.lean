import OverlapIntegrals
import CurvModel

/-! The two unaveraged terms of the Section 5 area derivative, each absolutely
integrable with respect to Lebesgue measure on the positive quadrant. -/
noncomputable section
open MeasureTheory Set Real Filter
namespace Lp.Overlap
open Curv
variable {q t u v : ℝ}

def rawN (q t u v : ℝ) := exp (-u-v) * ((u*v)^q * N q (t*(u/v)^q))
def rawM (q t u v : ℝ) := exp (-u-v) * (2*q * u^(3*q-1) * v^(1-q) * M q (t*(u/v)^q))

theorem rawM_eq (q : ℝ) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) :
    rawM q t u v =
      (2*q/t) * (u^(2*q-1)*exp (-u) * (v*exp (-v))) * L q (t*(u/v)^q) := by
  rw [rawM, M, if_neg (by positivity : t*(u/v)^q ≠ 0), sub_eq_add_neg (-u),
    Real.exp_add, Real.rpow_sub hv, Real.rpow_one, Real.div_rpow hu.le hv.le,
    show 3*q-1 = (2*q-1)+q by ring, Real.rpow_add hu]
  field_simp

theorem basic_int {r : ℝ} (hr : -1 < r) :
    Integrable (fun u => u^r * exp (-u)) posVol := by
  convert wt_int one_pos one_pos hr using 1
  ext1 u
  simp [wt]

theorem rawN_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    Integrable (Function.uncurry (rawN q t)) Curv.quad := by
  have _ := ht
  have hi := basic_int (by linarith [hq.1] : -1 < q)
  have hq₁ : q < 1 := by linarith [hq.2]
  have hm : Measurable (N q) := N_meas hq.1 hq₁
  refine ((hi.mul_prod hi).mul_const (b q)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry rawN
    fun_prop
  filter_upwards [quad_ae] with a ha
  have hu := ha.1
  have hv := ha.2
  have hn := N_bounds hq.1 hq₁ (t*(a.1/a.2)^q)
  simp only [Function.uncurry, rawN, sub_eq_add_neg (-a.1), Real.exp_add,
    Real.mul_rpow hu.le hv.le]
  rw [Real.norm_of_nonneg (by have := hn.1; positivity)]
  calc
    _ = (a.1^q * exp (-a.1) * (a.2^q * exp (-a.2))) * N q (t*(a.1/a.2)^q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn.2 (by positivity)

theorem rawM_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    Integrable (Function.uncurry (rawM q t)) Curv.quad := by
  have hq₀ := hq.1
  have hi := basic_int (by linarith : -1 < 2*q-1)
  have hj : Integrable (fun v => v * exp (-v)) posVol := by
    simpa only [Real.rpow_one] using basic_int (by norm_num : (-1:ℝ) < 1)
  have hq₁ : q < 1 := by linarith [hq.2]
  have hm := M_meas hq₀ hq₁
  refine ((hi.mul_prod hj).const_mul (2*q/t)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry rawM
    fun_prop
  filter_upwards [quad_ae] with a ha
  have hu := ha.1
  have hv := ha.2
  have hL := L_bounds hq₀ hq₁ (t*(a.1/a.2)^q)
  simp only [Function.uncurry, rawM_eq q ht hu hv]
  rw [Real.norm_of_nonneg (by have := hL.1; positivity)]
  exact mul_le_of_le_one_right (by positivity) hL.2

end Lp.Overlap
end
#print axioms Lp.Overlap.rawN_int
#print axioms Lp.Overlap.rawM_int
