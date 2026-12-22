import OverlapRatio
import Mathlib.MeasureTheory.Integral.Gamma
import CurvKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
## Exact overlap layers for the equal pair

First determine the endpoints from the energy and integrate over the layers.
Their sum, power sum and change of sign give the two A± branches.
-/
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Lp.PairOverlap
open Overlap Curv
variable {q x y u v p : ℝ}

def energy (q x y : ℝ) := |y|^(1/q) + |x-y|^(1/q)
def layer (q x v : ℝ) := {y : ℝ | energy q x y ≤ v}

theorem energy_symm (q x y : ℝ) : energy q x (x-y) = energy q x y := by
  rw [energy, energy, sub_sub_cancel, add_comm]

theorem D_lt (hp : 2 < p) (hx : 0 < x) (hy : y < x) : D p y < D p x := by
  have hp₀ : 0 < p := by linarith
  unfold D
  rw [abs_of_pos hx]
  rcases le_total y 0 with h|h
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hp₀.le h) (by positivity)) (by positivity)
  rw [abs_of_nonneg h]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow h hy.le (by linarith : 0 ≤ p-2)) (mul_nonneg hp₀.le h))
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hy hp₀) (by positivity))

theorem energy_incr (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) :
    StrictMonoOn (energy q x) (Ici (x/2)) := by
  have hp := q_domain hq
  have hd (z : ℝ) : HasDerivAt (energy q x) (D (1/q) z - D (1/q) (x-z)) z := by
    convert (pow_deriv hp z).add
      ((pow_deriv hp (x-z)).comp z ((hasDerivAt_id' z).const_sub x)) using 1
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun z _ => (hd z).continuousAt.continuousWithinAt)
  intro z hz
  rw [interior_Ici, mem_Ioi] at hz
  rw [(hd z).deriv, sub_pos]
  exact D_lt hp (by linarith) (by linarith)

theorem energy_min (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) (y : ℝ) :
    energy q x (x/2) ≤ energy q x y := by
  rcases le_total (x/2) y with h|h
  · exact (energy_incr hq hx).monotoneOn (mem_Ici.mpr le_rfl) h h
  rw [← energy_symm q x y]
  have h' : x/2 ≤ x-y := by linarith
  exact (energy_incr hq hx).monotoneOn (mem_Ici.mpr le_rfl) h' h'

theorem energy_value (q : ℝ) (hx : 0 ≤ x) :
    energy q x (x/2) = (2:ℝ)^(1-1/q)*x^(1/q) := by
  rw [energy, show x-x/2 = x/2 by ring, abs_of_nonneg (show 0 ≤ x/2 by positivity),
    Real.div_rpow hx two_pos.le, Real.rpow_sub two_pos, Real.rpow_one]
  ring
theorem energy_scale (hq : 0 < q) (hv : 0 < v) (x y : ℝ) :
    energy q (v^q*x) (v^q*y) = v * energy q x y := by
  have ht := Real.rpow_pos_of_pos hv q
  rw [energy, energy, ← mul_sub, abs_mul, abs_mul, abs_of_pos ht,
    Real.mul_rpow ht.le (abs_nonneg _), Real.mul_rpow ht.le (abs_nonneg _),
    ← Real.rpow_mul hv.le, mul_one_div_cancel hq.ne', Real.rpow_one, mul_add]

/-- On the support the minimal energy reaches one precisely at its right edge. -/
theorem energy_edge (hq : 0 < q) :
    energy q (b q) (b q/2) = 1 := by
  rw [energy_value q (show 0 ≤ b q by unfold b;positivity),b,
    ← Real.rpow_mul two_pos.le,← Real.rpow_add two_pos]
  rw [show (1-1/q)+(1-q)*(1/q) = 0 by field_simp;ring,Real.rpow_zero]

/-- The right endpoint is a root on the increasing side of the minimum.
The left endpoint is its reflection. No branch of A± enters these definitions. -/
def hi (q u : ℝ) := if u = 1 then 1 else Function.invFunOn (energy q u) (Ici (u/2)) 1
def lo (q u : ℝ) := u - hi q u

theorem hi_spec (hq : 0 < q) (hu : u ∈ Icc 0 (b q)) :
    u/2 ≤ hi q u ∧ energy q u (hi q u) = 1 := by
  have hp := one_div_pos.mpr hq
  by_cases h : u = 1
  · subst u
    norm_num [hi,energy,Real.zero_rpow (inv_pos.mpr hq).ne']
  rw [hi,if_neg h]
  apply Function.invFunOn_pos
  have hl : energy q u (u/2) ≤ 1 := by
    rw [← energy_edge hq,energy_value q hu.1,energy_value q
      (show 0 ≤ b q by unfold b;positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.1 hu.2 hp.le) (by positivity)
  have hr : 1 ≤ energy q u (u+1) := by
    have ha : 1 ≤ |u+1| := (show 1 ≤ u+1 by linarith [hu.1]).trans (le_abs_self _)
    exact (Real.one_le_rpow ha hp.le).trans (le_add_of_nonneg_right (by positivity))
  have hc : Continuous (energy q u) := by
    unfold energy
    exact ((continuous_id.abs).rpow_const (fun _ => Or.inr hp.le)).add
      (((continuous_const.sub continuous_id).abs).rpow_const (fun _ => Or.inr hp.le))
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc (show u/2 ≤ u+1 by linarith [hu.1])
    hc.continuousOn (show (1:ℝ) ∈ Icc _ _ from ⟨hl,hr⟩)
  exact ⟨y,hy.1,he⟩

theorem layer_unit (hq : q ∈ Ioo (0:ℝ) (1/2)) (hu : u ∈ Icc 0 (b q)) :
    layer q u 1 = Icc (lo q u) (hi q u) := by
  obtain ⟨hc,hb⟩ := hi_spec hq.1 hu
  have h := energy_incr hq hu.1
  ext y
  change energy q u y ≤ 1 ↔ u-hi q u ≤ y ∧ y ≤ hi q u
  rw [← hb]
  rcases le_total (u/2) y with hy | hy
  · rw [h.le_iff_le hy hc]
    exact ⟨fun ht => ⟨by linarith,ht⟩,And.right⟩
  have hy' : u/2 ≤ u-y := by linarith
  rw [← energy_symm q u y,h.le_iff_le hy' hc]
  constructor
  · intro ht
    exact ⟨by linarith,by linarith⟩
  intro ht
  linarith [ht.1]

theorem layer_empty (hq : q ∈ Ioo (0:ℝ) (1/2)) (hu : b q < u) :
    layer q u 1 = ∅ := by
  have ht := zero_lt_one.trans (b_gt (by linarith [hq.2] : q < 1))
  have h₂ : energy q (b q) (b q/2) < energy q u (u/2) := by
    rw [energy_value q ht.le,energy_value q (ht.trans hu).le]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ht.le hu (one_div_pos.mpr hq.1))
      (Real.rpow_pos_of_pos two_pos _)
  rw [energy_edge hq.1] at h₂
  exact eq_empty_of_forall_notMem fun y hy =>
    h₂.not_ge ((energy_min hq (ht.trans hu).le y).trans hy)

def layerN (q u : ℝ) := if u ≤ b q then hi q u - lo q u else 0
def layerL (q u : ℝ) := if u ≤ b q then |hi q u|^(1/q) - |lo q u|^(1/q) else 0

theorem layer_scale (hq : 0 < q) (hv : 0 < v) (x y : ℝ) :
    y ∈ layer q x v ↔ y/v^q ∈ layer q (x/v^q) 1 := by
  have ht := Real.rpow_pos_of_pos hv q
  have he := energy_scale hq hv (x/v^q) (y/v^q)
  rw [mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne'] at he
  change energy q x y ≤ v ↔ energy q (x/v^q) (y/v^q) ≤ 1
  rw [he, mul_le_iff_le_one_right hv]

theorem layer_eq (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) (hx : 0 ≤ x)
    (ht : x/v^q ≤ b q) :
    layer q x v = Icc (v^q * lo q (x/v^q)) (v^q * hi q (x/v^q)) := by
  have hs := Real.rpow_pos_of_pos hv q
  ext y
  rw [layer_scale hq.1 hv, layer_unit hq ⟨by positivity, ht⟩, mem_Icc, mem_Icc,
    le_div_iff₀ hs, div_le_iff₀ hs, mul_comm (v^q), mul_comm (v^q)]

theorem layer_out (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) (ht : b q < x/v^q) :
    layer q x v = ∅ := by
  ext y
  rw [layer_scale hq.1 hv, layer_empty hq ht]
  simp

theorem geometric_integrals (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) (hx : 0 ≤ x) :
    (∫ _ in layer q x v, (1:ℝ)) = v^q * layerN q (x/v^q) ∧
    (∫ y in layer q x v, D (1/q) y) = v * layerL q (x/v^q) := by
  have hp := q_domain hq
  have ht := Real.rpow_pos_of_pos hv q
  rcases le_or_gt (x/v^q) (b q) with h|h
  · rw [layer_eq hq hv hx h,layerN,layerL,if_pos h,if_pos h]
    have hl : v^q * lo q (x/v^q) ≤ v^q * hi q (x/v^q) := by
      apply mul_le_mul_of_nonneg_left _ ht.le
      unfold lo
      linarith [(hi_spec hq.1 (show x/v^q ∈ Icc 0 (b q) from ⟨by positivity,h⟩)).1]
    constructor
    · rw [setIntegral_const,Real.volume_real_Icc_of_le hl,smul_eq_mul]
      ring
    have hc : Continuous (D (1/q)) :=
      continuous_iff_continuousAt.mpr fun y => (D_deriv hp y).continuousAt
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => pow_deriv hp y)
        (hc.intervalIntegrable _ _),abs_mul,abs_mul,abs_of_pos ht,
      Real.mul_rpow ht.le (abs_nonneg _),Real.mul_rpow ht.le (abs_nonneg _),
      ← Real.rpow_mul hv.le,mul_one_div_cancel hq.1.ne',Real.rpow_one]
    ring
  rw [layer_out hq hv h,layerN,layerL,if_neg h.not_ge,if_neg h.not_ge]
  simp

theorem endpoint_sums (hq : 0 < q) (hu : u ∈ Icc 0 (b q)) :
    lo q u + hi q u = u ∧ |hi q u|^(1/q) + |lo q u|^(1/q) = 1 :=
  ⟨sub_add_cancel _ _,(hi_spec hq hu).2⟩

theorem lo_sign (hq : 0 < q) (hq' : q < 1) (hu : u ∈ Icc 0 (b q)) :
    (u < 1 → lo q u < 0) ∧ (u = 1 → lo q u = 0) ∧ (1 < u → 0 < lo q u) := by
  obtain ⟨hs,he⟩ := endpoint_sums hq hu
  have hh : 0 ≤ hi q u := (div_nonneg hu.1 two_pos.le).trans (hi_spec hq hu).1
  have hp : 1 < 1/q := (one_lt_div hq).mpr hq'
  have small (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) : |z|^(1/q) ≤ z := by
    rw [abs_of_nonneg hz]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hz hz' zero_le_one hp.le
  refine ⟨?_,?_,?_⟩
  · intro h
    by_contra! hl
    linarith [small _ hh (by linarith),small _ hl (by linarith)]
  · rintro rfl
    simp [lo,hi]
  intro h
  by_contra! hl
  have hh' : 1 < |hi q u| := (show 1 < hi q u by linarith).trans_le (le_abs_self _)
  have hv : 1 < |hi q u|^(1/q) := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow zero_le_one hh' (one_div_pos.mpr hq)
  linarith [Real.rpow_nonneg (abs_nonneg (lo q u)) (1/q)]

theorem layer_coords (hq : 0 < q) (hu : u ∈ Icc 0 (b q)) :
    layerL q u ∈ Icc 0 1 ∧ hi q u = ((1+layerL q u)/2)^q ∧
      |lo q u| = ((1-layerL q u)/2)^q := by
  obtain ⟨hs,he⟩ := endpoint_sums hq hu
  have hh := (hi_spec hq hu).1
  have hp : 0 ≤ hi q u := (div_nonneg hu.1 two_pos.le).trans hh
  have hm : |lo q u| ≤ |hi q u| := by
    rw [abs_of_nonneg hp,abs_le]
    constructor <;> linarith [hu.1]
  rw [layerL,if_pos hu.2]
  refine ⟨⟨sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg _) hm (one_div_pos.mpr hq).le),
    by linarith [Real.rpow_nonneg (abs_nonneg (lo q u)) (1/q)]⟩,?_,?_⟩
  · rw [show (1+(|hi q u|^(1/q) - |lo q u|^(1/q)))/2 = |hi q u|^(1/q) by linarith,
      ← Real.rpow_mul (abs_nonneg _),one_div_mul_cancel hq.ne',Real.rpow_one,abs_of_nonneg hp]
  rw [show (1-(|hi q u|^(1/q) - |lo q u|^(1/q)))/2 = |lo q u|^(1/q) by linarith,
    ← Real.rpow_mul (abs_nonneg _),one_div_mul_cancel hq.ne',Real.rpow_one]

/-- The two formulas are consequences of the geometric endpoints, before
identifying the resulting power difference with either inverse branch. -/
theorem layer_branches (hq : 0 < q) (hq' : q < 1) (hu : u ∈ Icc 0 (b q)) :
    (u ≤ 1 → minus q (layerL q u) = u ∧ layerN q u = plus q (layerL q u)) ∧
    (1 < u → plus q (layerL q u) = u ∧ layerN q u = minus q (layerL q u)) := by
  have hs := (endpoint_sums hq hu).1
  obtain ⟨hz,hh,hl⟩ := layer_coords hq hu
  have ht (x : ℝ) (hx : 0 ≤ x) : (x/2)^q = (2:ℝ)^(-q)*x^q := by
    rw [Real.div_rpow hx two_pos.le,Real.rpow_neg two_pos.le]
    ring
  rw [ht _ (by linarith [hz.1])] at hh
  rw [ht _ (by linarith [hz.2])] at hl
  obtain ⟨hl₁,hl₂,hl₃⟩ := lo_sign hq hq' hu
  rw [layerN,if_pos hu.2]
  unfold minus Overlap.diff plus
  constructor
  · intro h
    have ha : lo q u ≤ 0 := h.lt_or_eq.elim (fun lt => (hl₁ lt).le) (fun eq => (hl₂ eq).le)
    rw [abs_of_nonpos ha] at hl
    constructor <;> linarith
  intro h
  rw [abs_of_pos (hl₃ h)] at hl
  constructor <;> linarith

theorem layer_identification (hq : 0 < q) (hq' : q < 1) (hu : 0 ≤ u) :
    layerL q u = L q u ∧ layerN q u = N q u := by
  by_cases ht : u ≤ b q
  · have hz := (layer_coords hq (show u ∈ Icc 0 (b q) from ⟨hu,ht⟩)).1
    have hs := layer_branches hq hq' ⟨hu,ht⟩
    rcases le_or_gt u 1 with h|h
    · obtain ⟨hx,hy⟩ := hs.1 h
      have he : layerL q u = left q u := by
        apply (minus_incr hq).injOn hz (left_spec hq u).1
        rw [hx,(left_spec hq u).2,min_eq_left h,max_eq_right hu]
      rw [L,N,if_pos h,if_pos h,hy,he]
      exact ⟨rfl,rfl⟩
    obtain ⟨hx,hy⟩ := hs.2 h
    have he : layerL q u = right q u := by
      apply (plus_decr hq hq').injOn hz (right_spec hq hq' u).1
      rw [hx,(right_spec hq hq' u).2,min_eq_left ht,max_eq_right h.le]
    rw [L,N,if_neg h.not_ge,if_neg h.not_ge,hy,he]
    exact ⟨rfl,rfl⟩
  obtain ⟨hl,hn⟩ := vanish hq hq' (le_of_not_ge ht)
  rw [layerL,layerN,if_neg ht,if_neg ht,hl,hn]
  exact ⟨rfl,rfl⟩

theorem coords (hq : 0 < q) (hq' : q < 1) (hu : u ∈ Icc 0 (b q)) :
    hi q u = ((1+L q u)/2)^q ∧ |lo q u| = ((1-L q u)/2)^q := by
  rw [← (layer_identification hq hq' hu.1).1]
  exact (layer_coords hq hu).2

theorem endpoints (hq : 0 < q) (hq' : q < 1) (hu : u ∈ Icc 0 (b q)) :
    |hi q u|^(1/q) = (1+L q u)/2 ∧ |lo q u|^(1/q) = (1-L q u)/2 := by
  have hs := (endpoint_sums hq hu).2
  rw [← (layer_identification hq hq' hu.1).1,layerL,if_pos hu.2]
  constructor <;> linarith

theorem layer_integrals (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) (hx : 0 ≤ x) :
    (∫ _ in layer q x v, (1:ℝ)) = v^q * N q (x/v^q) ∧
    (∫ y in layer q x v, D (1/q) y) = v * L q (x/v^q) := by
  obtain ⟨hl,hn⟩ := layer_identification hq.1 (by linarith [hq.2])
    (show 0 ≤ x/v^q by positivity)
  rw [←hl,←hn]
  exact geometric_integrals hq hv hx

end Lp.PairOverlap
end

/-! An exponential layer identity with a signed weight.
Absolute integrability follows from the one-dimensional weighted integral. -/
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Lp.PairOverlap

private def shell (u w : ℝ → ℝ) (y v : ℝ) :=
  if u y ≤ v then exp (-v) * w y else 0

private theorem shell_height {u : ℝ → ℝ} (hu : ∀ y, 0 ≤ u y) (w : ℝ → ℝ) (y : ℝ) :
    IntegrableOn (shell u w y) (Ioi 0) ∧
    (∫ v in Ioi (0:ℝ), shell u w y v) = exp (-u y) * w y := by
  have he : shell u w y = (Ici (u y)).indicator (fun v => exp (-v) * w y) := by
    ext1 v
    simp [shell, Set.indicator]
  rw [he]
  constructor
  · exact ((integrableOn_exp_neg_Ioi 0).integrable.mul_const _).indicator measurableSet_Ici
  rw [integral_indicator measurableSet_Ici, restrict_Ioi_eq_restrict_Ici,
    Measure.restrict_restrict measurableSet_Ici, inter_eq_left.mpr (Ici_subset_Ici.mpr (hu y)),
    ← restrict_Ioi_eq_restrict_Ici, integral_mul_const, integral_exp_neg_Ioi]

theorem signed_layers {u w : ℝ → ℝ} (hm : Measurable u) (hu : ∀ y, 0 ≤ u y)
    (hw : Measurable w) (hi : Integrable (fun y => exp (-u y) * w y)) :
    (∫ y, exp (-u y) * w y) =
      ∫ v in Ioi (0:ℝ), exp (-v) * ∫ y in {y | u y ≤ v}, w y := by
  have hS : Measurable (Function.uncurry (shell u w)) := by
    unfold Function.uncurry shell
    exact Measurable.ite (measurableSet_le (hm.comp measurable_fst) measurable_snd)
      (by fun_prop) measurable_const
  have hI : Integrable (Function.uncurry (shell u w)) (volume.prod (volume.restrict (Ioi (0:ℝ)))) := by
    rw [integrable_prod_iff hS.aestronglyMeasurable]
    refine ⟨Eventually.of_forall (fun y => (shell_height hu w y).1), hi.norm.congr ?_⟩
    filter_upwards with y
    have he (v : ℝ) : ‖shell u w y v‖ = shell u (fun z => ‖w z‖) y v := by
      unfold shell
      split
      · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact norm_zero
    simp only [Function.uncurry, he, (shell_height hu (fun z => ‖w z‖) y).2,
      norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp_rw [← show ∀ y, (∫ v in Ioi (0:ℝ), shell u w y v) = exp (-u y) * w y from
    fun y => (shell_height hu w y).2]
  rw [integral_integral_swap hI]
  apply integral_congr_ae
  filter_upwards with v
  have he : (fun y => shell u w y v) = {y | u y ≤ v}.indicator (fun y => exp (-v) * w y) := by
    ext1 y
    simp only [shell, Set.indicator, mem_setOf_eq]
  rw [he, integral_indicator (measurableSet_le hm measurable_const), integral_const_mul]

end Lp.PairOverlap
end
