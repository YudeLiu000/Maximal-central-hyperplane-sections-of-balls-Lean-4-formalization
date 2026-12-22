import Restore5Beta
import Restore5AC
import Exact5Moments
import Restore5K
import Restore5Expectation

/-! Initial copy, §5. Feed the manuscript comparisons and the differentiated
overlap integral into the critical-point and overlap theorems. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap.Manuscript

variable {q r x : ℝ}

/-- The first half of the strict chain on line 1477. -/
theorem Q_lt_middle (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : slope0 q ≤ 0)
    (hv : phi0 q/(2*q) * Q q r ≤
      (1-slope0 q)*delta q r*betaMean q (4*q-1)+(1-delta q r)*betaMean q (5*q-1)) :
    Q q r < delta q r + (1-q)*(1-delta q r)*betaMean q (-q) := by
  have hd := delta_range hq hr
  have hw := sub_pos.mpr hd.2
  have h₀ : 0 < 1-q := by linarith [hq.2]
  have ha := Q_pos_unit hq hr
  have hb := correction_pos hq
  have hβ : betaMean q (5*q-1) < correction q * betaMean q (-q) :=
    second_moment_direct hq (slope_nonpos hq hs).2
  apply lt_of_mul_lt_mul_left _ hb.le
  linarith only [mul_le_mul_of_nonneg_right (phi0_lower hq) ha.le,
    mul_le_mul_of_nonneg_left hv h₀.le,
    mul_lt_mul_of_pos_right (first_moment_coeff hq hs) hd.1,
    mul_lt_mul_of_pos_right hβ (mul_pos h₀ hw)]

/-- The integral hypotheses of the critical-point proof all hold for the
actual overlap averages, for every exponent in the open range. -/
theorem analyticIdentities (hq : q ∈ Ioo (0:ℝ) (1/2)) : AnalyticIdentities q where
  regular _ hr := ⟨(U_deriv hq hr).differentiableAt,(V_deriv hq hr).differentiableAt,
    (W_deriv hq hr).1,Q_diff hq hr⟩
  gain_int _ hr := gain_integrable hq hr
  expansion r hr := ⟨K q r,K_pos hq hr,W_expansion hq hr,(W_deriv hq hr).2⟩
  density _ _ hr := Q_density hq hr
  log_derivative _ _ hr := Q_log_derivative hq hr
  parts _ _ hr := Q_parts hq hr

theorem criticalInputs (hq : q ∈ Ioo (0:ℝ) (1/2)) : CriticalInputs q :=
  assemble (analyticIdentities hq) hq

theorem WQ_positive (hq : q ∈ Ioo (0:ℝ) (1/2)) (h : CriticalInputs q)
    (hr : r ∈ Ioo (0:ℝ) 1) : 0 < W q r ∧ 0 < Q q r := by
  have hd := delta_range hq hr
  have hW := (W_bounds hq hr (h.truncated r hr)).1
  exact ⟨(add_pos hd.1 (mul_pos
    (mul_pos (by linarith [hq.2] : 0 < 1-q) (sub_pos.mpr hd.2))
    (betaMean_pos hq (by linarith [hq.2] : -1 < -q)))).trans hW, Q_pos_unit hq hr⟩

/-- Positivity does not rely on the contact assumption. -/
theorem WQ_positive_unit (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Ioo (0:ℝ) 1) : 0 < W q r ∧ 0 < Q q r :=
  WQ_positive hq (criticalInputs hq) hr

/-- The full chain on line 1477 under the sole sign condition on Φ′(0). -/
theorem Q_lt_W (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : slope0 q ≤ 0) :
    Q q r < delta q r + (1-q)*(1-delta q r)*betaMean q (-q) ∧
    delta q r + (1-q)*(1-delta q r)*betaMean q (-q) < W q r := by
  have h := criticalInputs hq
  exact ⟨Q_lt_middle hq hr hs
    (Q_estimate hq hr hs (h.lower_branch hs r hr) (WQ_positive_unit hq hr).2),
    (W_bounds hq hr (h.truncated r hr)).1⟩

/-- Equation (contact9) for the two actual logarithmic derivatives. -/
theorem contact (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Ioo (0:ℝ) 1) (he : W q r ≤ Q q r) :
    0 < W q r ∧ 0 < Q q r ∧
      r*deriv (Q q) r/Q q r < target q r ∧ target q r < r*deriv (W q) r/W q r := by
  have h := criticalInputs hq
  obtain ⟨hp,hp'⟩ := WQ_positive_unit hq hr
  have hs : 0 < slope0 q := by
    by_contra! hs
    obtain ⟨hl,hu⟩ := Q_lt_W hq hr hs
    exact he.not_gt (hl.trans hu)
  exact ⟨hp,hp',Manuscript.Q_upper hq hr hs (h.upper_branch hs r hr),
    (lt_div_iff₀ hp).mpr (W_bounds hq hr (h.truncated r hr)).2⟩

theorem twice_differentiable (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (deriv (U q)) r ∧ DifferentiableAt ℝ (deriv (V q)) r := by
  have hL := (inverse_slope hq hr).1
  have hu : deriv (U q) =ᶠ[𝓝 r] fun t => -(W q t * L q t) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    rw [W,div_mul_cancel₀ _ (L_pos_unit hq ht).ne',neg_neg]
  exact ⟨((W_deriv hq hr).1.mul hL).neg.congr_of_eventuallyEq hu,
    (V_calculus hq hr).2⟩

/-- At a critical point the first factor differentiates against Q−W = 0. -/
theorem critical (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (heq : deriv (U q) r = deriv (V q) r) :
    deriv (deriv (U q)) r - deriv (deriv (V q)) r =
      L q r*(deriv (Q q) r - deriv (W q) r) ∧
    L q r*(deriv (Q q) r - deriv (W q) r) < 0 := by
  have h := criticalInputs hq
  have hl := L_pos_unit hq hr
  have he : Q q r = W q r := by rw [Q,W,heq]
  obtain ⟨hp,_,h₁,h₂⟩ := contact hq hr he.ge
  rw [he] at h₁
  have hlt := lt_of_mul_lt_mul_left ((div_lt_div_iff_of_pos_right hp).mp
    (h₁.trans h₂)) hr.1.le
  refine ⟨?_,mul_neg_of_pos_of_neg hl (sub_neg.mpr hlt)⟩
  have hd : (fun t => deriv (U q) t - deriv (V q) t) =ᶠ[𝓝 r]
      (fun t => L q t*(Q q t - W q t)) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    rw [← diff_identity hq h hx]
    exact ((U_deriv hq hx).differentiableAt.hasDerivAt.sub
      (V_deriv hq hx).differentiableAt.hasDerivAt).deriv.symm
  obtain ⟨hU,hV⟩ := twice_differentiable hq hr
  have hsub : HasDerivAt (fun t => deriv (U q) t - deriv (V q) t)
      (deriv (deriv (U q)) r - deriv (deriv (V q)) r) r :=
    hU.hasDerivAt.sub hV.hasDerivAt
  obtain ⟨_,_,hw,hu⟩ := h.regular r hr
  have ha := (inverse_slope hq hr).1.hasDerivAt.mul (hu.hasDerivAt.sub hw.hasDerivAt)
  rw [← hsub.deriv,hd.deriv_eq, show deriv (fun t => L q t*(Q q t-W q t)) r = _ from ha.deriv]
  simp only [Pi.sub_apply,he,sub_self,mul_zero,zero_add]

/-- The critical point comparison in terms of the separate first and second derivatives. -/
theorem overlap_curvature (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (he : deriv (U q) r = deriv (V q) r) :
    deriv (deriv (U q)) r < deriv (deriv (V q)) r := by
  obtain ⟨hid,hlt⟩ := critical hq hr he
  exact sub_neg.mp (hid.trans_lt hlt)

/-- The separate second derivatives supply the strict negative curvature
of the difference required to exclude a local minimum. -/
theorem critical_difference (hq : q ∈ Ioo (0:ℝ) (1/2)) (r : ℝ)
    (hr : r ∈ Ioo (0:ℝ) 1) (hz : deriv (fun t => U q t - V q t) r = 0) :
    deriv (deriv (fun t => U q t - V q t)) r < 0 := by
  have hd : deriv (fun t => U q t - V q t) =ᶠ[𝓝 r] fun t =>
      deriv (U q) t - deriv (V q) t := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact ((U_deriv hq ht).differentiableAt.hasDerivAt.sub
      (V_deriv hq ht).differentiableAt.hasDerivAt).deriv
  have he := sub_eq_zero.mp (hd.eq_of_nhds.symm.trans hz)
  obtain ⟨hu,hv⟩ := twice_differentiable hq hr
  rw [hd.deriv_eq,show deriv (fun t => deriv (U q) t - deriv (V q) t) r = _ from
    (hu.hasDerivAt.sub hv.hasDerivAt).deriv]
  exact sub_neg.mpr (overlap_curvature hq hr he)

theorem unconditionalOverlapData (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Arc.OverlapData (U q) (V q) (b q) where
  cutoff := b_gt (by linarith [hq.2])
  cont := fun _ hr => (U_cont_pos hq hr).continuousWithinAt.sub
    ((V_continuous hq).mono Ioi_subset_Ici_self _ hr)
  pos := fun _ hr => V_positive hq (le_of_lt hr)
  vanish := fun _ hr => U_vanish hq.1 hq.2 hr
  ratio := ratio hq.1 hq.2
  critical := critical_difference hq
end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.unconditionalOverlapData
#print axioms Lp.Overlap.Manuscript.curvature_proved
#print axioms Lp.Overlap.Manuscript.overlap_curvature
