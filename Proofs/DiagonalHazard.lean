import FullChord

/-! # First-lobe hazard bounds for the diagonal main term -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers
variable {q x y t : ℝ}

theorem inverse_hazard (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hx : x ∈ Ico (0:ℝ) (rho q ^ 2)) : (hazard q x)⁻¹ ≤ 2 - theta q*x := by
  let g := fun t => (hazard q t)⁻¹ + theta q*t
  have hs : Icc 0 x ⊆ Ico 0 (rho q ^ 2) := fun _ ht => ⟨ht.1,ht.2.trans_lt hx.2⟩
  have hc : ContinuousOn g (Icc 0 x) :=
    (((hazard_cont hq).mono hs).inv₀ fun _ ht => (hazard_pos hq (hs ht)).ne').add
      (continuous_const.mul continuous_id').continuousOn
  have ha : AntitoneOn g (Icc 0 x) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc
      (f' := fun t => slopeRate q t / hazard q t - 1 + theta q) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have h₁ : t ∈ Ioo (0:ℝ) (rho q ^ 2) := ⟨ht.1,ht.2.trans hx.2⟩
      have hp := hazard_pos hq (Ioo_subset_Ico_self h₁)
      apply HasDerivAt.hasDerivWithinAt
      convert (((hazard_deriv hq h₁).inv hp.ne').add
        ((hasDerivAt_id' t).const_mul (theta q))) using 1
      field_simp
      ring
    intro t ht
    have h₁ := hs (interior_subset ht)
    linarith only [(div_le_iff₀ (hazard_pos hq h₁)).mpr (mix_ratio hq h₁)]
  have h := ha (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1) hx.1
  have hz : g 0 = 2 := by
    unfold g
    rw [hazard,profileSlope_zero hq, profile_zero hq.1]
    norm_num
  rw [hz] at h
  exact le_sub_iff_add_le.mpr h

theorem first_gap (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hx : x ∈ Ico (0:ℝ) (rho q ^ 2)) : 0 < 2 - theta q*x :=
  (inv_pos.mpr (hazard_pos hq hx)).trans_le (inverse_hazard hq hx)

private def lowerPoly (q x y : ℝ) :=
  let a := (x-y)/(2-theta q*x)
  1 + a + (1-theta q)/2 * a^2

theorem profile_power_lower (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hx : x ∈ Ico (0:ℝ) (rho q ^ 2)) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (1+theta q*((x-s*x)/(2-theta q*x)))^(1/theta q) ≤ profile q (s*x)/profile q x := by
  have ht := (theta_range hq).1
  have hmem (u : ℝ) (hu : u ∈ Icc s 1) := scaled_mem hx (show u ∈ Icc (0:ℝ) 1 from
    ⟨hs.1.trans hu.1,hu.2⟩)
  let d := fun t : ℝ => 2-theta q*(t*x)
  have hp (u : ℝ) (hu : u ∈ Icc s 1) : 0 < d u := first_gap hq (hmem u hu)
  have hc : Continuous d := by unfold d; fun_prop
  have hi : IntervalIntegrable (fun u => x/d u) volume s 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.2]
    exact continuousOn_const.div hc.continuousOn (fun u hu => (hp u hu).ne')
  have hf : ContinuousOn (fun u => -(1/theta q)*log (d u)) (Icc s 1) :=
    continuousOn_const.mul (hc.continuousOn.log (fun u hu => (hp u hu).ne'))
  have hd (u : ℝ) (hu : u ∈ Ioo s 1) :
      HasDerivAt (fun t => -(1/theta q)*log (d t)) (x/d u) u := by
    have hp' := hp u (Ioo_subset_Icc_self hu)
    have hg : HasDerivAt d (-(theta q*(1*x))) u :=
      (((hasDerivAt_id' u).mul_const x).const_mul (theta q)).const_sub 2
    convert (hg.log hp'.ne').const_mul (-(1/theta q)) using 1
    field_simp
  have he := intervalIntegral.integral_mono_on hs.2 hi ((hazard_int hq hx hs).const_mul x)
    (fun u hu => by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ hx.1
      have hh : (hazard q (u*x))⁻¹ ≤ d u := inverse_hazard hq (hmem u hu)
      have hl := one_div_le_one_div_of_le (inv_pos.mpr (hazard_pos hq (hmem u hu))) hh
      simpa only [one_div,inv_inv] using hl)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 hf hd hi,
    hazard_log hq hx hs] at he
  have h₀ := hp s (left_mem_Icc.mpr hs.2)
  have h₁ := hp 1 (right_mem_Icc.mpr hs.2)
  have hd' : 1+theta q*((x-s*x)/(2-theta q*x)) = d s / d 1 := by
    have h := first_gap hq hx
    unfold d
    rw [one_mul]
    field_simp
    ring
  rw [hd',← Real.log_le_log_iff (Real.rpow_pos_of_pos (div_pos h₀ h₁) _)
    (div_pos (profile_pos hq (scaled_mem hx hs)) (profile_pos hq hx)),
    Real.log_rpow (div_pos h₀ h₁),Real.log_div h₀.ne' h₁.ne']
  linarith only [he]

theorem power_quadratic {b t : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2) (ht : 0 ≤ t) :
    1+t+(1-b)/2*t^2 ≤ (1+b*t)^(1/b) := by
  let f := fun z : ℝ => (1+b*z)^(1/b) - (1+z+(1-b)/2*z^2)
  let g := fun z : ℝ => (1+b*z)^(1/b-1) - (1+(1-b)*z)
  have hf (z : ℝ) (hz : 0 ≤ z) : HasDerivAt f (g z) z := by
    have d := hasDerivAt_id' z
    have h := ((d.const_mul b).const_add 1).rpow_const (p:=1/b)
      (.inl (by positivity))
    convert h.sub ((d.const_add 1).add ((d.pow 2).const_mul ((1-b)/2))) using 1
    unfold g
    norm_num
    field_simp
  have hg (z : ℝ) (hz : 0 ≤ z) : HasDerivAt g
      ((1-b)*((1+b*z)^(1/b-1-1)-1)) z := by
    have d := hasDerivAt_id' z
    have h := ((d.const_mul b).const_add 1).rpow_const (p:=1/b-1)
      (.inl (by positivity))
    convert h.sub ((d.const_mul (1-b)).const_add 1) using 1
    field_simp
  have hm : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
      (f' := fun z => (1-b)*((1+b*z)^(1/b-1-1)-1))
      (fun z hz => (hg z (interior_subset hz)).hasDerivWithinAt) ?_
    intro z hz
    have hz' : 0 ≤ z := interior_subset hz
    have hh : 2 ≤ 1/b := (le_div_iff₀ hb).mpr (by linarith)
    exact mul_nonneg (by linarith) (sub_nonneg.mpr
      (Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by linarith)))
  have h₀ : g 0 = 0 := by simp [g]
  have hn : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun z hz => (hf z hz).continuousAt.continuousWithinAt)
      (f' := g) (fun z hz => (hf z (interior_subset hz)).hasDerivWithinAt)
      (fun _ hz => h₀.ge.trans (hm (mem_Ici.mpr le_rfl) (interior_subset hz) (interior_subset hz)))
  have h := hn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  rw [show f 0 = 0 by simp [f]] at h
  exact sub_nonneg.mp h

def intermediatePower (q x v : ℝ) :=
  (1+theta q*((x-v^2*x)/(2-theta q*x)))^(1/theta q)

private theorem poly_compare (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hx : x ∈ Ico (0:ℝ) (rho q ^ 2)) {v : ℝ} (hv : v^2 ∈ Icc (0:ℝ) 1) :
    lowerPoly q x (v^2*x) ≤ intermediatePower q x v := by
  exact power_quadratic (theta_range hq).1 (by linarith [(theta_range hq).2])
    (div_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left hx.1 hv.2)) (first_gap hq hx).le)

theorem hazard_power_mean (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hx : x ∈ Ico (0:ℝ) (rho q ^ 2)) :
    Integrable (intermediatePower q x) (mix (1/q)) ∧
    intensity q * (∫ v, intermediatePower q x v ∂mix (1/q)) ≤ hazard q x := by
  have ht := (theta_range hq).1
  have hg : Continuous (intermediatePower q x) := by
    unfold intermediatePower
    apply Continuous.rpow_const
    · fun_prop
    exact fun _ => Or.inr (by positivity)
  have hi := Scale.int hq hg
  refine ⟨hi,?_⟩
  rw [hazard_eq hq]
  apply mul_le_mul_of_nonneg_left _ (intensity_pos hq).le
  apply integral_mono_ae hi ((profile_int hq x).div_const _)
  filter_upwards [mix_range (q_domain hq)] with v hv
  exact profile_power_lower hq hx
    (show v^2 ∈ Icc (0:ℝ) 1 from ⟨sq_nonneg v,pow_le_pow_left₀ hv.1.le hv.2.le 2 |>.trans (by norm_num)⟩)

-- Here S = v² and 2·intensity normalizes the mixing measure.
theorem centered_identity (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    2*intensity q * (∫ v, (1-v^2)^2 ∂mix (1/q)) =
      2 * (1/2 - (1-theta q) + intensity q * (∫ v, (v^2)^2 ∂mix (1/q))) := by
  haveI := scale_finite hq
  have hi := integrable_const (1:ℝ) (μ := mix (1/q))
  have hj := (mix_pow_int hq 2).const_mul 2
  have hk := Scale.int hq (f := fun v => (v^2)^2) (by fun_prop)
  have hadd := integral_add (hi.sub hj) hk
  simp only [Pi.sub_apply] at hadd
  simp_rw [show ∀ v : ℝ, (1-v^2)^2 = 1 - 2*v^2 + (v^2)^2 by intro v; ring]
  rw [hadd,integral_sub hi hj,integral_const_mul, mul_assoc (2:ℝ) (intensity q),
    mul_add (intensity q),mul_sub (intensity q),mul_left_comm (intensity q) 2,
    Scale.scale_norm hq,Scale.scale_second hq]
  ring

theorem centered_second (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    (1-theta q) * (2*intensity q * ∫ v, (1-v^2)^2 ∂mix (1/q)) =
      (1-theta q)*(theta q-(1-theta q)*LobeFamily.eta q) ∧
    (1-theta q)*theta q*(2+5*theta q)/7 ≤
      (1-theta q)*(theta q-(1-theta q)*LobeFamily.eta q) ∧
    6*(theta q)^2/7 ≤ (1-theta q)*theta q*(2+5*theta q)/7 := by
  obtain ⟨h₀,h₁⟩ := theta_range hq
  have h₂ : 0 < 1-theta q := by linarith
  rw [centered_identity hq]
  have hp := LobeFamily.mix_power_pos hq 2
  have he : 2*intensity q*(∫ v, (v^2)^2 ∂mix (1/q)) =
      (1-theta q)*(1-LobeFamily.eta q) := by
    simp_rw [show ∀ v : ℝ, (v^2)^2 = v^4 by intro v; ring]
    rw [LobeFamily.eta_moments hq,sub_sub_cancel]
    have hs : 1-theta q = 2 * (intensity q * ∫ v, v^2 ∂mix (1/q)) := by
      rw [Scale.scale_second hq]; ring
    rw [hs]
    field_simp
  refine ⟨?_,?_,?_⟩
  · exact congrArg ((1-theta q) * ·) (by linarith only [he])
  · have hm := mul_le_mul_of_nonneg_left (Scale.mix_square_lower hq) h₂.le
    linarith only [hm,congrArg ((1-theta q) * ·) he]
  · have hid : (1-theta q)*(2+5*theta q)-6*theta q =
        (1+theta q)*(2-5*theta q) := by ring
    have hpos : 0 ≤ (1-theta q)*(2+5*theta q)-6*theta q := by
      rw [hid]
      exact mul_nonneg (by linarith) (by linarith)
    linarith only [mul_nonneg h₀.le hpos]

private theorem mix_centered (hq : q ∈ Ioo (0:ℝ) (1/2)) (r : ℝ) :
    1 + theta q * r + 3/7 * (theta q*r)^2 ≤
      2 * (1/2 + r * (1/2-(1-theta q)/2) +
        ((1-theta q)/2 * r^2) * (1/2 - (1-theta q) +
          intensity q * (∫ v, (v^2)^2 ∂mix (1/q)))) := by
  obtain ⟨he,hb,hc⟩ := centered_second hq
  rw [centered_identity hq] at he
  have hm := mul_le_mul_of_nonneg_left ((hc.trans hb).trans_eq he.symm) (sq_nonneg r)
  linarith only [hm]

theorem hazard_refined (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hx : x ∈ Ico (0:ℝ) (rho q ^ 2)) :
    1 + theta q * (x/(2-theta q*x)) + 3/7 * (theta q*(x/(2-theta q*x)))^2
      ≤ 2 * hazard q x := by
  haveI := scale_finite hq
  let r := x/(2-theta q*x)
  let c := (1-theta q)/2 * r^2
  let P := fun v : ℝ => (1+r+c)*1 - (r+2*c)*v^2 + c*(v^2)^2
  have h₁ := (integrable_const (1:ℝ) (μ := mix (1/q))).const_mul (1+r+c)
  have h₂ := (mix_pow_int hq 2).const_mul (r+2*c)
  have h₃ := (Scale.int hq (f := fun v => (v^2)^2) (by fun_prop)).const_mul c
  have hh : intensity q * (∫ v, P v ∂mix (1/q)) ≤ hazard q x := by
    obtain ⟨hi,hpow⟩ := hazard_power_mean hq hx
    refine le_trans ?_ hpow
    apply mul_le_mul_of_nonneg_left _ (intensity_pos hq).le
    apply integral_mono_ae ((h₁.sub h₂).add h₃) hi ?_
    filter_upwards [mix_range (q_domain hq)] with v hv
    have hxv : v^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg v,pow_le_one₀ hv.1.le hv.2.le⟩
    change P v ≤ _
    refine le_trans (le_of_eq ?_) (poly_compare hq hx hxv)
    unfold P lowerPoly c r
    ring
  have he := integral_add (h₁.sub h₂) h₃
  simp only [Pi.sub_apply] at he
  unfold P at hh
  rw [he,integral_sub h₁ h₂,integral_const_mul,integral_const_mul,integral_const_mul,
    mul_add,mul_sub,mul_left_comm (intensity q) (1+r+c),mul_left_comm (intensity q) (r+2*c),
    mul_left_comm (intensity q) c,Scale.scale_norm hq,Scale.scale_second hq] at hh
  apply (mix_centered hq r).trans
  unfold c at hh
  linarith only [hh]

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.hazard_refined

