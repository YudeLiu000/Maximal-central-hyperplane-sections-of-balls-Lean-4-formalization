import OverlapIntegrals
import PairSlope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Section 5. The increasing inverse branch

All derivatives in these definitions are those of the actual inverse branches
and Beta averages. Strict convexity controls the logarithmic derivative
without a series expansion at the origin.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap
variable {q r x : ℝ}

def j (q : ℝ) := q/(1-q)
def w (q r : ℝ) := r * deriv (L q) r / L q r
def delta (q r : ℝ) := 1 - w q r
def LStar (q r : ℝ) := delta q r * L q r
def wStar (q r : ℝ) := r * deriv (LStar q) r / LStar q r
def phi0 (q : ℝ) := 3 * (b q)^2 / ((1/q-1)*(2/q-1))
def slope0 (q : ℝ) := (7-13*j q-9*(j q)^2)/(5*(2+j q))
def Phi (q x : ℝ) := if x = 0 then phi0 q else x/delta q (√x)

def W (q r : ℝ) := -deriv (U q) r / L q r
def Q (q r : ℝ) := -deriv (V q) r / L q r
def threshold (q d : ℝ) := 2*q*j q*d*(1-d)
def target (q r : ℝ) := threshold q (delta q r)
def betaMean (q a : ℝ) := ∫ z in Ioo (0:ℝ) 1, weight q a z

theorem j_facts (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    0 < j q ∧ j q < 1 ∧ j q * (1-q) = q := by
  have h : 0 < 1-q := by linarith [hq.2]
  exact ⟨div_pos hq.1 h,(div_lt_one h).mpr (by linarith [hq.2]),div_mul_cancel₀ _ h.ne'⟩

theorem L_pos_unit (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < L q r :=
  L_pos hq.1 (by linarith [hq.2]) ⟨hr.1,hr.2.trans (b_gt (by linarith [hq.2]))⟩

theorem minus_diff (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (minus q) x ∧ minus q x / x < deriv (minus q) x := by
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  have h₂ : 0 < 1+x := by linarith [hx.1]
  have hd : DifferentiableAt ℝ (diff q) x :=
    (((hasDerivAt_id' x).const_add 1).rpow_const (p := q) (Or.inl h₂.ne')).differentiableAt.sub
      (((hasDerivAt_id' x).const_sub 1).rpow_const (p := q) (Or.inl h₁.ne')).differentiableAt
  have hh := (diff_convex hq.1 (by linarith [hq.2])).slope_lt_deriv
    (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hx) hx.1 hd
  rw [slope_def_field,show diff q 0 = 0 by simp [diff],sub_zero,sub_zero] at hh
  have hm := hd.hasDerivAt.const_mul ((2:ℝ)^(-q))
  refine ⟨hm.differentiableAt, ?_⟩
  rw [show deriv (minus q) x = _ from hm.deriv, minus, mul_div_assoc]
  exact mul_lt_mul_of_pos_left hh (by positivity)

theorem inverse_slope (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (L q) r ∧ 0 < deriv (L q) r ∧ r * deriv (L q) r < L q r := by
  have hp := L_pos_unit hq hr
  have hl : L q r < 1 := by
    have h := L_incr hq.1 (Ioo_subset_Icc_self hr) (right_mem_Icc.mpr zero_le_one) hr.2
    simpa [L,left_one hq.1] using h
  obtain ⟨hd,hs⟩ := minus_diff hq (show L q r ∈ Ioo (0:ℝ) 1 from ⟨hp,hl⟩)
  rw [(lower hq.1 (Ioo_subset_Icc_self hr)).2.1] at hs
  have hder := (div_pos hr.1 hp).trans hs
  have he : HasDerivAt (L q) (deriv (minus q) (L q r))⁻¹ r := by
    apply HasDerivAt.of_local_left_inverse (L_cont hq.1 (by linarith [hq.2])).continuousAt
      hd.hasDerivAt hder.ne'
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy
    exact (lower hq.1 (Ioo_subset_Icc_self hy)).2.1
  rw [he.deriv]
  refine ⟨he.differentiableAt,inv_pos.mpr hder,?_⟩
  rw [← div_eq_mul_inv, div_lt_iff₀ hder, mul_comm]
  exact (div_lt_iff₀ hp).mp hs

theorem delta_range (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    delta q r ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨hd,ha,_⟩ := inverse_slope hq hr
  have hz : L q 0 = 0 :=
    (minus_incr hq.1).injOn (lower hq.1 (left_mem_Icc.mpr zero_le_one)).1
      (left_mem_Icc.mpr zero_le_one) (by
        rw [(lower hq.1 (left_mem_Icc.mpr zero_le_one)).2.1,minus_zero])
  have hs := (L_strict_left hq.1 (by linarith [hq.2])).deriv_lt_slope
    (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hr) hr.1 hd
  rw [slope_def_field,hz,sub_zero,sub_zero,lt_div_iff₀ hr.1,mul_comm] at hs
  have hl := L_pos_unit hq hr
  have hw : 0 < w q r := div_pos (mul_pos hr.1 ha) hl
  have hw' : w q r < 1 := (div_lt_one hl).mpr hs
  exact ⟨sub_pos.mpr hw',sub_lt_self _ hw⟩

theorem threshold_range (hq : q ∈ Ioo (0:ℝ) (1/2)) (hd : x ∈ Ioo (0:ℝ) 1) :
    threshold q x ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨hj,hj',_⟩ := j_facts hq
  have hw := sub_pos.mpr hd.2
  have hx := hd.1
  have hq₀ := hq.1
  have ht : 2*q*j q*x*(1-x) < 2*q*j q*x := mul_lt_of_lt_one_right (by positivity)
    (by linarith)
  refine ⟨by unfold threshold; positivity,ht.trans ?_⟩
  apply lt_trans (mul_lt_of_lt_one_right (by positivity) hd.2)
  exact (mul_lt_of_lt_one_right (by positivity) hj').trans (by linarith [hq.2])

theorem power_drop (hx : 0 ≤ x) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a*(1-x) ≤ 1-x^a := by
  have h := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ x-1) ha ha'
  rw [show 1+(x-1) = x by ring] at h
  linarith

theorem betaMean_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) {a : ℝ} (ha : -1 < a) :
    0 < betaMean q a :=
  integral_positive (weight_integrable hq.2 ha) (fun _ hz => (weight_pos hq.2 a hz).le)
    zero_lt_one (Subset.refl _) (fun _ hz => weight_pos hq.2 a hz)


theorem beta_tail {a : ℝ} (ha : -1 < a) :
    (∫ z in Ioo (0:ℝ) 1, (1-z)^a) = 1/(a+1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^a),
    sub_self,sub_zero,integral_rpow (Or.inl ha), Real.one_rpow,
    Real.zero_rpow (by linarith : a+1 ≠ 0),sub_zero]

theorem beta_mass (hq : q ∈ Ioo (0:ℝ) (1/2)) : betaMean q 0 = 1 := by
  simp only [betaMean,weight,Real.rpow_zero,one_mul]
  rw [integral_const_mul,beta_tail (by linarith [hq.2] : -1 < -2*q),
    show -2*q+1 = 1-2*q by ring, mul_one_div, div_self (by linarith [hq.2] : 1-2*q ≠ 0)]

theorem beta_gap (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    (∫ z in Ioo (0:ℝ) 1, weight q 0 z * (1-z)) = (1-2*q)/(2-2*q) := by
  trans ∫ z in Ioo (0:ℝ) 1, (1-2*q) * (1-z)^(-2*q+1)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    simp only [weight,Real.rpow_zero,one_mul,Real.rpow_add_one (sub_pos.mpr hz.2).ne']
    ring
  rw [integral_const_mul,beta_tail (by linarith [hq.2] : -1 < -2*q+1),
    show -2*q+1+1 = 2-2*q by ring,mul_one_div]

theorem beta_drop_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    betaMean q a ≤ 1-a*((1-2*q)/(2-2*q)) := by
  have h0 := (weight_integrable hq.2 neg_one_lt_zero).integrable
  have hi : IntegrableOn (fun z => weight q 0 z * (1-z)) (Ioo (0:ℝ) 1) := by
    apply Integrable.mono' h0
    · exact h0.aestronglyMeasurable.mul
        ((continuous_const.sub continuous_id).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have h := weight_pos hq.2 0 hz
    rw [Real.norm_of_nonneg (mul_nonneg h.le (sub_nonneg.mpr hz.2.le))]
    exact mul_le_of_le_one_right h.le (by linarith [hz.1])
  nth_rw 1 [← beta_mass hq]
  rw [← beta_gap hq, betaMean,betaMean,
    ← integral_const_mul, ← integral_sub h0 (hi.integrable.const_mul a)]
  apply integral_mono_ae (weight_integrable hq.2 (by linarith : -1 < a)).integrable
    (h0.sub (hi.integrable.const_mul a))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  change weight q a z ≤ weight q 0 z - a * (weight q 0 z * (1-z))
  rw [show weight q a z = weight q 0 z * z^a by
    simp only [weight,Real.rpow_zero];ring]
  linarith only [mul_le_mul_of_nonneg_left (power_drop hz.1.le ha ha') (weight_pos hq.2 0 hz).le]


end Lp.Overlap
end

