import CriticalBase

/-!
# Lower estimate for the logarithmic derivative of W

R is the truncated dilation ratio of the inverse branch L.  The formulas
for its integral and for the differentiated integral are stated separately
from the inequalities obtained here.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap
variable {q r z : ℝ}

def truncArg (q r z : ℝ) := min (r/z^q) 1
def truncRatio (q r z : ℝ) := L q (truncArg q r z) / L q r

def factor (q z : ℝ) := weight q 0 z * z/(1-z)
def loss (q r z : ℝ) := factor q z * (truncRatio q r z - 1)
def gain (q r z : ℝ) :=
  factor q z * (truncRatio q r z * (delta q (truncArg q r z) - delta q r))
def tangentLoss (q z : ℝ) := factor q z * ((z^q)⁻¹ - 1)

theorem L_one (hq : q ∈ Ioo (0:ℝ) (1/2)) : L q 1 = 1 := by
  simp [L,left_one hq.1]

theorem delta_one (hq : q ∈ Ioo (0:ℝ) (1/2)) : delta q 1 = 1 := by
  have hmax : IsLocalMax (L q) 1 :=
    Eventually.of_forall fun y => ((L_bounds hq.1 (by linarith [hq.2]) y).2.trans_eq
      (L_one hq).symm)
  simp [delta,w,hmax.deriv_eq_zero]

theorem minus_convex (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictConvexOn ℝ (Icc 0 1) (minus q) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h := (diff_convex hq.1 (by linarith [hq.2])).2 hx hy hxy ha hb hab
  simp only [minus,smul_eq_mul] at h ⊢
  linarith only [mul_lt_mul_of_pos_left h (by positivity : 0 < (2:ℝ)^(-q))]

theorem tangent_L (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    {v : ℝ} (hrv : r ≤ v) (hv : v ≤ 1) :
    L q v - L q r ≤ (v-r)*deriv (L q) r := by
  rcases hrv.eq_or_lt with he | he
  · simp [he]
  have hx := Ioo_subset_Icc_self hr
  have hy : v ∈ Icc (0:ℝ) 1 := ⟨(hr.1.trans he).le,hv⟩
  have hs := (L_strict_left hq.1 (by linarith [hq.2])).slope_lt_deriv hx hy he
    (inverse_slope hq hr).1
  rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr he),mul_comm] at hs
  exact hs.le

theorem trunc_bounds (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) :
    1 ≤ truncRatio q r z ∧
    truncRatio q r z - 1 ≤ (1-delta q r)*((z^q)⁻¹ - 1) := by
  have hs := pow_unit hq.1 hz
  have hv : r ≤ truncArg q r z := le_min (le_div_self hr.1.le hs.1 hs.2.le) hr.2.le
  have hv' : truncArg q r z ≤ 1 := min_le_right _ _
  have hL := L_pos_unit hq hr
  constructor
  · exact (one_le_div hL).mpr ((L_incr hq.1).monotoneOn (Ioo_subset_Icc_self hr)
      ⟨hr.1.le.trans hv,hv'⟩ hv)
  have h := tangent_L hq hr hv hv'
  have hl := mul_le_mul_of_nonneg_right (show truncArg q r z ≤ r/z^q from min_le_left _ _)
    (inverse_slope hq hr).2.1.le
  rw [div_eq_mul_inv] at hl
  rw [truncRatio,delta,sub_sub_cancel,w,div_mul_eq_mul_div,sub_le_iff_le_add,
    div_le_iff₀ hL,add_mul,div_mul_cancel₀ _ hL.ne']
  linarith only [h,hl]

/-- Compare Φ(v²)−v² with Φ(r²)−r², also when clipping at 1.
At the clipped endpoint the left hand side is zero. -/
theorem trunc_phi_comparison (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1)
    (hφ : AntitoneOn (fun x => Phi q x - x) (Ioo 0 1)) :
    Phi q ((truncArg q r z)^2) - (truncArg q r z)^2 ≤ Phi q (r^2) - r^2 := by
  have hs := pow_unit hq.1 hz
  have hp := sq_pos_of_pos hr.1
  rcases le_or_gt 1 (r/z^q) with h|h
  · have hd := delta_range hq hr
    rw [truncArg,min_eq_right h,one_pow,Phi,Phi,if_neg one_ne_zero,if_neg hp.ne',sqrt_one,
      sqrt_sq hr.1.le,delta_one hq,div_one,sub_self,sub_nonneg]
    exact (le_div_iff₀ hd.1).mpr (mul_le_of_le_one_right hp.le hd.2.le)
  have hr' : r/z^q ∈ Ioo (0:ℝ) 1 := ⟨div_pos hr.1 hs.1,h⟩
  rw [truncArg,min_eq_left h.le]
  exact hφ (show r^2 ∈ Ioo (0:ℝ) 1 from
    ⟨hp,pow_lt_one₀ hr.1.le hr.2 (by decide)⟩)
    (show (r/z^q)^2 ∈ Ioo (0:ℝ) 1 from
    ⟨sq_pos_of_pos hr'.1,pow_lt_one₀ hr'.1.le hr'.2 (by decide)⟩)
    (pow_le_pow_left₀ hr.1.le (le_div_self hr.1.le hs.1 hs.2.le) _)

/-- The fractional bound before differencing, including the clipped endpoint. -/
theorem trunc_delta_fraction (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1)
    (hφ : AntitoneOn (fun x => Phi q x - x) (Ioo 0 1)) :
    delta q r / (delta q r + (1-delta q r)*z^(2*q)) ≤ delta q (truncArg q r z) := by
  have hs := pow_unit hq.1 hz
  have hd := delta_range hq hr
  have hp := sq_pos_of_pos hr.1
  have hs' := sq_pos_of_pos hs.1
  have hden := add_pos hd.1 (mul_pos (sub_pos.mpr hd.2) hs')
  have hv : 0 < truncArg q r z := lt_min (div_pos hr.1 hs.1) zero_lt_one
  have hd' : 0 < delta q (truncArg q r z) := by
    rcases (show truncArg q r z ≤ 1 from min_le_right _ _).eq_or_lt with h|h
    · rw [h,delta_one hq]; exact zero_lt_one
    exact (delta_range hq ⟨hv,h⟩).1
  have h₀ := trunc_phi_comparison hq hr hz hφ
  rw [Phi,Phi,if_neg (sq_pos_of_pos hv).ne',if_neg hp.ne',sqrt_sq hv.le,
    sqrt_sq hr.1.le] at h₀
  -- Replacing the clipped square by the unclipped one changes neither
  -- side: the factor 1/δ(v)−1 vanishes whenever v=1.
  have hre : (truncArg q r z)^2 / delta q (truncArg q r z) - (truncArg q r z)^2 =
      (r/z^q)^2 / delta q (truncArg q r z) - (r/z^q)^2 := by
    rcases le_total (r/z^q) 1 with h|h
    · rw [truncArg,min_eq_left h]
    rw [truncArg,min_eq_right h,delta_one hq,div_one,div_one,sub_self,sub_self]
  rw [hre,div_pow] at h₀
  rw [two_mul, Real.rpow_add hz.1, ← sq,div_le_iff₀ hden]
  have ha := hd.1
  field_simp at h₀
  rw [div_le_iff₀ hs'] at h₀
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₀]

theorem trunc_delta (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1)
    (hφ : AntitoneOn (fun x => Phi q x - x) (Ioo 0 1)) :
    delta q r*(1-delta q r)*(1-z^(2*q)) ≤ delta q (truncArg q r z)-delta q r := by
  have hd := delta_range hq hr
  have hw := sub_pos.mpr hd.2
  have hs := pow_unit (show 0 < 2*q by linarith [hq.1]) hz
  have hfrac := trunc_delta_fraction hq hr hz hφ
  have hden := add_pos hd.1 (mul_pos hw hs.1)
  have hu : delta q r + (1-delta q r)*z^(2*q) ≤ 1 := by
    linarith only [mul_le_of_le_one_right hw.le hs.2.le]
  have he := (div_le_iff₀ hden).mp hfrac
  have he' := (le_div_self hd.1.le hden hu).trans hfrac
  linarith only [he,mul_le_mul_of_nonneg_right he' (mul_nonneg hw.le (sub_nonneg.mpr hs.2.le))]


theorem gain_lower (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1)
    (hφ : AntitoneOn (fun x => Phi q x - x) (Ioo 0 1)) :
    (2*q*delta q r*(1-delta q r))*weight q 1 z ≤ gain q r z := by
  have hd := delta_range hq hr
  have hw := sub_pos.mpr hd.2
  have hq₀ := hq.1
  have h₀ := sub_pos.mpr hz.2
  have h₁ := mul_pos hd.1 hw
  have hf : 0 < factor q z := div_pos (mul_pos (weight_pos hq.2 _ hz) hz.1) h₀
  have hpow := power_drop hz.1.le (by linarith : 0 ≤ 2*q) (by linarith [hq.2])
  have ht := (mul_le_mul_of_nonneg_left hpow h₁.le).trans (trunc_delta hq hr hz hφ)
  have ha := ht.trans (le_mul_of_one_le_left ((by
    have h := mul_pos h₁ (mul_pos (by linarith : 0 < 2*q) h₀)
    exact h.le.trans ht)) (trunc_bounds hq hr hz).1)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ha hf.le)
  unfold factor weight
  rw [Real.rpow_zero,Real.rpow_one]
  field_simp

/-- The correction and the integral identities in Step 1. The integration
by parts at the Beta singularity is recorded separately. -/
structure WIdentities (q r : ℝ) : Prop where
  phi : AntitoneOn (fun x => Phi q x - x) (Ioo 0 1)
  loss_int : IntegrableOn (loss q r) (Ioo 0 1)
  gain_int : IntegrableOn (gain q r) (Ioo 0 1)
  tan_int : IntegrableOn (tangentLoss q) (Ioo 0 1)
  parts : 2*q * (∫ z in Ioo (0:ℝ) 1, tangentLoss q z) =
    1 - (1-q)*betaMean q (-q)
  expansion : ∃ K : ℝ, 0 < K ∧
    W q r = 1 - 2*q*(∫ z in Ioo (0:ℝ) 1, loss q r z) + K ∧
    2*q*(∫ z in Ioo (0:ℝ) 1, gain q r z) + (2/q - w q r)*K ≤ r * deriv (W q) r

theorem beta_first (hq : q ∈ Ioo (0:ℝ) (1/2)) : betaMean q 1 = 1/(2-2*q) := by
  have h₀ := (weight_integrable hq.2 (by norm_num : (-1:ℝ) < 0)).integrable
  have h₁ := (weight_integrable hq.2 (by norm_num : (-1:ℝ) < 1)).integrable
  have he : betaMean q 0 - betaMean q 1 = (1-2*q)/(2-2*q) := by
    rw [betaMean,betaMean,← integral_sub h₀ h₁,← beta_gap hq]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x _
    simp only [weight,Real.rpow_one,Real.rpow_zero]
    ring
  rw [beta_mass hq] at he
  have h₂ : 0 < 2-2*q := by linarith [hq.2]
  rw [eq_div_iff h₂.ne'] at he ⊢
  linarith only [he]

theorem W_bounds (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (h : WIdentities q r) :
    delta q r + (1-q)*(1-delta q r)*betaMean q (-q) < W q r ∧
      target q r * W q r < r*deriv (W q) r := by
  obtain ⟨K,hK,hW,hW'⟩ := h.expansion
  have hd := delta_range hq hr
  have hw := sub_pos.mpr hd.2
  have hq₀ := hq.1
  have hq₂ : 0 < 2*q := by positivity
  have hf (z) (hz : z ∈ Ioo (0:ℝ) 1) : 0 < factor q z :=
    div_pos (mul_pos (weight_pos hq.2 _ hz) hz.1) (sub_pos.mpr hz.2)
  constructor
  · have hu : (∫ z in Ioo (0:ℝ) 1, loss q r z) ≤
        (1-delta q r) * ∫ z in Ioo (0:ℝ) 1, tangentLoss q z := by
      rw [← integral_const_mul]
      apply integral_mono_ae h.loss_int.integrable (h.tan_int.integrable.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      rw [loss,tangentLoss,mul_left_comm (1-delta q r)]
      exact mul_le_mul_of_nonneg_left (trunc_bounds hq hr hz).2 (hf z hz).le
    linarith only [mul_le_mul_of_nonneg_left hu hq₂.le, hK, hW,
      congrArg (fun x => (1-delta q r)*x) h.parts]
  have hu : W q r ≤ 1+K := by
    have hl : 0 ≤ ∫ z in Ioo (0:ℝ) 1, loss q r z := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact mul_nonneg (hf z hz).le (sub_nonneg.mpr (trunc_bounds hq hr hz).1)
    linarith only [hW,mul_nonneg hq₂.le hl]
  have h₁ : (2*q*delta q r*(1-delta q r)) * betaMean q 1 ≤
      ∫ z in Ioo (0:ℝ) 1, gain q r z := by
    rw [betaMean,← integral_const_mul]
    apply integral_mono_ae ((weight_integrable hq.2 (by norm_num : (-1:ℝ) < 1)).integrable.const_mul _)
      h.gain_int.integrable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact gain_lower hq hr hz h.phi
  have ht : target q r ≤ 2*q*(∫ z in Ioo (0:ℝ) 1, gain q r z) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₁ hq₂.le)
    have h₂ : 0 < 2-2*q := by linarith [hq.2]
    have h₃ : 0 < 1-q := by linarith [hq.2]
    rw [beta_first hq, target, threshold, j]
    field_simp
  have h₂ : 1 < 2/q-w q r := by
    have h₃ : 2 < 2/q := (lt_div_iff₀ hq.1).mpr (by linarith [hq.2])
    have h₄ := hd.1
    unfold delta at h₄
    linarith
  have ht' : target q r ∈ Ioo (0:ℝ) 1 := threshold_range hq hd
  have hK' : target q r + K < r*deriv (W q) r := by
    linarith only [ht,hW',mul_lt_mul_of_pos_right h₂ hK]
  refine lt_trans ?_ hK'
  linarith only [mul_le_mul_of_nonneg_left hu ht'.1.le, mul_lt_mul_of_pos_right ht'.2 hK]


end Lp.Overlap
end

