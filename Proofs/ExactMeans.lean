import ChordRate
import ScaleEdge
import FamilyShape
import Restore4Root

/-! # Comparing the first two scale laws -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers
namespace Scale
variable {q u v : ℝ}

theorem scale_norm (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    intensity q * (∫ _v, (1:ℝ) ∂mix (1/q)) = 1/2 := by
  simpa only [profileSlope, mul_zero, profile_zero hq.1] using profileSlope_zero hq

theorem scale_second (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    intensity q * (∫ v, v^2 ∂mix (1/q)) = (1-theta q)/2 := by
  rw [Lp.Arc.Fourier.mix_second hq, mul_left_comm, scale_norm hq]
  ring

theorem int (hq : q ∈ Ioo (0:ℝ) (1/2)) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (mix (1/q)) := by
  haveI := scale_finite hq
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc (0:ℝ) 1))
  apply (integrable_const M).mono' hf.aestronglyMeasurable
  filter_upwards [mix_range (q_domain hq)] with x hx
  exact hM x ⟨hx.1.le,hx.2.le⟩

private theorem convex_power_neg (hq : 0 < q) :
    StrictConvexOn ℝ (Ioi (0:ℝ)) (fun z => z^(-1/(2*q))) := by
  let a := -1/(2*q)
  have ha : a < 0 := by unfold a; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hd (z : ℝ) (hz : 0 < z) :
      HasDerivAt (fun z => z^a) (a*z^(a-1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro x hx y hy hxy
  rw [(hd _ hx).deriv,(hd _ hy).deriv]
  exact mul_lt_mul_of_neg_left (Real.rpow_lt_rpow_of_neg hx hxy (by linarith)) ha

private theorem crossing (hq : 0 < q) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) :
    ∃ w : ℝ, 0 < w ∧ s q w = m := by
  have ht : Tendsto (s q) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (show 0 < 2*q by positivity)
    rw [← neg_mul] at h
    exact h.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.eventually (gt_mem_nhds hm.1))).exists
  have hc : ContinuousOn (s q) (Icc 0 b) :=
    fun x hx => (s_deriv hx.1).continuousAt.continuousWithinAt
  have hz : s q 0 = 1 := by simp [s]
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc' hb.le hc
    (show m ∈ Icc (s q b) (s q 0) from ⟨le_of_lt hb',hm.2.le.trans_eq hz.symm⟩)
  refine ⟨w,lt_of_le_of_ne hw.1 ?_,he⟩
  intro h
  exact hm.2.ne (he.symm.trans (h ▸ hz))


/-- The tilt defined by the logarithmic derivative of the scale density.
Off its natural domain the value of the explicit quotient is immaterial. -/
def wLaw (q z : ℝ) :=
  if 0 < q ∧ z ∈ Ioo (0:ℝ) 1 then z*(1-z)*deriv (omegaS q) z / omegaS q z
  else (1-z)/(z^(-1/(2*q))-1)

theorem omega_log_derivative (hq : 0 < q) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    z*(1-z)*deriv (omegaS q) z / omegaS q z = (1-z)/(z^(-1/(2*q))-1) := by
  let c := 1/(2*q)
  have hc : 0 < c := by unfold c;positivity
  have hp : 0 < z^c := Real.rpow_pos_of_pos hz.1 _
  have he := sub_pos.mpr (Real.rpow_lt_one hz.1.le hz.2 hc)
  have hd := ((Real.hasDerivAt_rpow_const (x:=z) (p:=c)
    (Or.inl hz.1.ne')).const_sub 1).rpow_const (p:= -2*q) (Or.inl he.ne')
  have hz₀ := hz.1
  have ht : 0 < (1-z^c)^(-2*q) := Real.rpow_pos_of_pos he _
  change z*(1-z)*deriv (fun z : ℝ => (1-z^c)^(-2*q)) z / (1-z^c)^(-2*q) = _
  rw [hd.deriv,Real.rpow_sub_one hz₀.ne',Real.rpow_sub_one he.ne',
    neg_div,Real.rpow_neg hz₀.le]
  change _ = (1-z)/((z^c)⁻¹-1)
  rw [inv_eq_one_div,div_sub_one hp.ne']
  field_simp
  unfold c
  field_simp

theorem wLaw_eq (q z : ℝ) : wLaw q z = (1-z)/(z^(-1/(2*q))-1) := by
  unfold wLaw
  split
  · next h => exact omega_log_derivative h.1 h.2
  · rfl

theorem w_s (hq : 0 < q) (hu : 0 < u) :
    wLaw q (s q u) = (1 - s q u)/u := by
  rw [wLaw_eq,s,← Real.rpow_mul (by positivity),show -2*q*(-1/(2*q))=1 by field_simp,
    Real.rpow_one,add_sub_cancel_left]

theorem w_strict (hq : 0 < q) : StrictMonoOn (wLaw q) (Ioo 0 1) := by
  intro x hx y hy h
  have hs := (convex_power_neg hq).secant_strict_mono_aux1 hx.1
    (show 1 ∈ Ioi (0:ℝ) from mem_Ioi.mpr zero_lt_one) h hy.2
  rw [Real.one_rpow] at hs
  have hd {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : 0 < z^(-1/(2*q))-1 := by
    rw [neg_div, Real.rpow_neg hz.1.le]
    exact sub_pos.mpr ((one_lt_inv₀ (Real.rpow_pos_of_pos hz.1 _)).mpr
      (Real.rpow_lt_one hz.1.le hz.2 (by positivity)))
  rw [wLaw_eq,wLaw_eq,div_lt_div_iff₀ (hd hx) (hd hy)]
  linarith only [hs]

theorem w_mono (hq : 0 < q) : MonotoneOn (wLaw q) (Ioo 0 1) :=
  (w_strict hq).monotoneOn

theorem w_int (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Integrable (fun v => wLaw q (v^2)) (mix (1/q)) ∧
    Integrable (fun v => v^2 * wLaw q (v^2)) (mix (1/q)) := by
  haveI := scale_finite hq
  have hb : ∀ᵐ v ∂mix (1/q), ‖wLaw q (v^2)‖ ≤ 1 := by
    filter_upwards [mix_range (q_domain hq)] with v hv
    obtain ⟨u,hu,he⟩ := crossing hq.1
      (show v^2 ∈ Ioo (0:ℝ) 1 from ⟨sq_pos_of_pos hv.1,pow_lt_one₀ hv.1.le hv.2 (by decide)⟩)
    have h : (1+u)⁻¹ ≤ s q u := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hq.2])
    rw [← he,w_s hq.1 hu,Real.norm_of_nonneg
      (div_nonneg (sub_nonneg.mpr (s_range hq.1 hu).2.le) hu.le),div_le_iff₀ hu]
    have ht : 1-u ≤ (1+u)⁻¹ := by
      rw [← one_div,le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg u]
    linarith
  have hm : Measurable (fun v : ℝ => wLaw q (v^2)) := by simp only [wLaw_eq]; fun_prop
  have hi := (integrable_const (1:ℝ) (μ := mix (1/q))).mono' hm.aestronglyMeasurable hb
  refine ⟨hi,hi.norm.mono' (by fun_prop) ?_⟩
  filter_upwards [mix_range (q_domain hq)] with v hv
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hv.1.le hv.2.le)

theorem parts_equal {G G' H : ℝ → ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hg : G 1 = 0) (hc : ContinuousAt G 0)
    (hd : ∀ z ∈ Ioc (0:ℝ) 1, HasDerivAt G (G' z) z) (hi : Integrable H (mix (1/q)))
    (hm : Measurable H)
    (hh : ∀ w : ℝ, 0 < w →
      -s q w*G' (s q w) - 3/2*G (s q w) - G (s q w)/w = H (shrink q w)) :
    (∫ v, H v ∂mix (1/q)) = 0 := by
  refine le_antisymm ?_ (parts hq hg hc hd hm hi fun _ hw => (hh _ hw).le)
  have h := parts hq (G := fun x => -G x) (G' := fun x => -G' x)
    (by simp [hg]) hc.neg (fun x hx => (hd x hx).neg) hm.neg hi.neg (by
      intro w hw
      simp only [← hh w hw]
      exact le_of_eq (by ring))
  rwa [integral_neg,neg_nonneg] at h

theorem w_first (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    (∫ v, wLaw q (v^2) ∂mix (1/q)) =
      (1-5/2*theta q)*(∫ _, (1:ℝ) ∂mix (1/q)) := by
  haveI := scale_finite hq
  have hi := (mix_pow_int hq 2).const_mul (5/2:ℝ)
  have hj := (integrable_const (1:ℝ) (μ := mix (1/q))).const_mul (3/2:ℝ)
  have hk := (w_int hq).1
  have h := parts_equal (G := fun z => 1-z) (G' := fun _ => -1) hq
    (by norm_num) (by fun_prop) (fun z _ => by simpa using (hasDerivAt_id' z).const_sub 1)
    ((hi.sub hj).sub hk) (by simp only [wLaw_eq]; fun_prop) (by
      intro u hu
      simp only [Pi.sub_apply,← s_eq hq.1 hu,w_s hq.1 hu]
      ring)
  have he := integral_sub (hi.sub hj) hk
  simp only [Pi.sub_apply] at h he
  rw [he,integral_sub hi hj,integral_const_mul,integral_const_mul,
    mix_second hq] at h
  linarith only [h]

theorem w_second (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    (∫ v, v^2*wLaw q (v^2) ∂mix (1/q)) =
      (1-7/2*LobeFamily.eta q)*(∫ v, v^2 ∂mix (1/q)) := by
  have hi := (mix_pow_int hq 4).const_mul (7/2:ℝ)
  have hj := (mix_pow_int hq 2).const_mul (5/2:ℝ)
  have hk := (w_int hq).2
  have h := parts_equal (G := fun z => z*(1-z)) (G' := fun z => 1-2*z) hq
    (by norm_num) (by fun_prop) (fun z _ => by
      convert (hasDerivAt_id' z).mul ((hasDerivAt_id' z).const_sub 1) using 1
      ring)
    ((hi.sub hj).sub hk) (by simp only [wLaw_eq]; fun_prop) (by
      intro u hu
      simp only [Pi.sub_apply,show shrink q u ^ 4 = (shrink q u ^ 2)^2 by ring,
        ← s_eq hq.1 hu,w_s hq.1 hu]
      ring)
  have he := integral_sub (hi.sub hj) hk
  simp only [Pi.sub_apply] at h he
  rw [he,integral_sub hi hj,integral_const_mul,integral_const_mul] at h
  rw [LobeFamily.eta_moments hq,sub_mul,mul_assoc,sub_mul,div_mul_cancel₀ _
    (LobeFamily.mix_power_pos hq 2).ne']
  linarith only [h]

theorem w_mean_compare (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    1-5/2*theta q ≤ 1-7/2*LobeFamily.eta q := by
  let m := 1-theta q
  let W := fun v : ℝ => wLaw q (v^2)
  let c := wLaw q m
  haveI := scale_finite hq
  have h₀ := integrable_const (1:ℝ) (μ := mix (1/q))
  have h₁ := mix_pow_int hq 2
  have h₂ : Integrable W (mix (1/q)) := (w_int hq).1
  have h₃ := (w_int hq).2
  have hm : m ∈ Ioo (0:ℝ) 1 := by
    unfold m
    constructor <;> linarith [(theta_range hq).1,(theta_range hq).2]
  have h := integral_mono_ae ((h₂.const_mul m).add (h₁.const_mul c))
    (h₃.add (h₀.const_mul (c*m))) (by
      filter_upwards [mix_range (q_domain hq)] with v hv
      have hv' : v^2 ∈ Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos hv.1,pow_lt_one₀ hv.1.le hv.2 (by decide)⟩
      have hnn : 0 ≤ (v^2-m)*(wLaw q (v^2)-c) := by
        rcases le_total m (v^2) with h|h
        · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (w_mono hq.1 hm hv' h))
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (w_mono hq.1 hv' hm h))
      simp only [Pi.add_apply,W]
      linarith only [hnn])
  simp only [Pi.add_apply] at h
  rw [integral_add (h₂.const_mul m) (h₁.const_mul c),
    integral_add h₃ (h₀.const_mul (c*m)),integral_const_mul,integral_const_mul,
    integral_const_mul] at h
  unfold W at h
  rw [w_first hq,w_second hq,mix_second hq] at h
  apply le_of_mul_le_mul_right _ (LobeFamily.mix_power_pos hq 2)
  rw [mix_second hq]
  unfold m at h
  linarith only [h]

theorem mix_square_lower (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    (1-theta q)*(1-5*theta q/7)/2 ≤
      intensity q * ∫ v, (v^2)^2 ∂mix (1/q) := by
  have he : 1-5*theta q/7 ≤ 1-LobeFamily.eta q := by linarith [w_mean_compare hq]
  rw [LobeFamily.eta_moments hq,sub_sub_cancel,le_div_iff₀ (LobeFamily.mix_power_pos hq 2)] at he
  have h := mul_le_mul_of_nonneg_left he (intensity_pos hq).le
  rw [mul_left_comm,scale_second hq] at h
  simp_rw [show ∀ x : ℝ, (x^2)^2 = x^4 by intro x; ring]
  linarith only [h]

end Scale

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.Scale.mix_square_lower
