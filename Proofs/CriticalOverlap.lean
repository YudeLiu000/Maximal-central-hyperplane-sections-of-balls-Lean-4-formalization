import CriticalW
import CriticalQBound

/-!
# The strict curvature comparison at a critical point of U−V

The hypotheses below list the still needed analytic identities. The inverse
and Beta functions, the numerical thresholds, and the final differential
comparison are all concrete.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap
variable {q r z : ℝ}

theorem tangent_small (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    L q (r*s) ≤ L q r*(delta q r + (1-delta q r)*s) := by
  have hv := scaled_unit hr hs
  have hx := Ioo_subset_Icc_self hr
  have hy := Ioo_subset_Icc_self hv
  have hL := L_pos_unit hq hr
  have hs' := mul_lt_of_lt_one_right hr.1 hs.2
  have h₄ := (L_strict_left hq.1 (by linarith [hq.2])).deriv_lt_slope hy hx hs'
    (inverse_slope hq hr).1
  rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr hs')] at h₄
  have h₅ : L q r * w q r = r*deriv (L q) r := by rw [w, mul_div_cancel₀ _ hL.ne']
  rw [delta, sub_sub_cancel]
  linarith only [h₄,h₅,congrArg (fun x => x*s) h₅]

def qTerm (q r z : ℝ) := weight q (2*q-1) z * LStar q (r*z^q)

structure SmallIdentities (q r : ℝ) : Prop where
  phi : ∀ x ∈ Ioo (0:ℝ) 1, phi0 q + x*slope0 q ≤ Phi q x
  mono : MonotoneOn (LStar q) (Ioo 0 1)
  density : r^2*L q r*Q q r = 2*q * ∫ z in Ioo (0:ℝ) 1, qTerm q r z

theorem qTerm_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : slope0 q ≤ 0) (h : SmallIdentities q r) (hz : z ∈ Ioo (0:ℝ) 1) :
    phi0 q * qTerm q r z ≤
      r^2*L q r*((1-slope0 q)*delta q r*weight q (4*q-1) z +
        (1-delta q r)*weight q (5*q-1) z) := by
  have hp := pow_unit hq.1 hz
  have hv := scaled_unit hr hp
  have hd := (delta_range hq hv).1
  have hl := L_pos_unit hq hv
  have ht := h.phi ((r*z^q)^2) ⟨sq_pos_of_pos hv.1,pow_lt_one₀ hv.1.le hv.2 (by decide)⟩
  rw [Phi,if_neg (sq_pos_of_pos hv.1).ne',Real.sqrt_sq hv.1.le,le_div_iff₀ hd] at ht
  have he := h.mono hv hr (mul_lt_of_lt_one_right hr.1 hp.2).le
  have h₁ : phi0 q * LStar q (r*z^q) ≤
      (r*z^q)^2*(L q (r*z^q)-slope0 q * LStar q (r*z^q)) := by
    unfold LStar
    linarith only [mul_le_mul_of_nonneg_right ht hl.le]
  have h₂ : L q (r*z^q)-slope0 q * LStar q (r*z^q) ≤
      L q r*((1-slope0 q)*delta q r + (1-delta q r)*z^q) := by
    have h₀ := mul_le_mul_of_nonpos_left he hs
    unfold LStar at h₀ ⊢
    linarith only [h₀,tangent_small hq hr hp]
  have hw := weight_pos hq.2 (2*q-1) hz
  have hw₁ : weight q (4*q-1) z = weight q (2*q-1) z*(z^q)^2 := by
    unfold weight
    rw [show 4*q-1 = (2*q-1)+q+q by ring, Real.rpow_add hz.1, Real.rpow_add hz.1]
    ring
  have hw₂ : weight q (5*q-1) z = weight q (4*q-1) z*z^q := by
    unfold weight
    rw [show 5*q-1 = (4*q-1)+q by ring, Real.rpow_add hz.1]
    ring
  rw [hw₂,hw₁,qTerm,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))) hw.le).trans_eq (by ring)


theorem Q_estimate (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : slope0 q ≤ 0) (h : SmallIdentities q r) (hp : 0 < Q q r) :
    phi0 q/(2*q) * Q q r ≤
      (1-slope0 q)*delta q r*betaMean q (4*q-1)+(1-delta q r)*betaMean q (5*q-1) := by
  have hq₀ := hq.1
  have hq₂ : 0 < 2*q := by positivity
  have hL := L_pos_unit hq hr
  have hc := mul_pos (sq_pos_of_pos hr.1) hL
  have hqint : IntegrableOn (qTerm q r) (Ioo 0 1) := by
    by_contra hn
    have he := h.density
    rw [integral_undef hn,mul_zero] at he
    exact (mul_pos hc hp).ne' he
  have h₄ := (weight_integrable hq.2 (by linarith : -1 < 4*q-1)).integrable.const_mul
    ((1-slope0 q)*delta q r)
  have h₅ := (weight_integrable hq.2 (by linarith : -1 < 5*q-1)).integrable.const_mul
    (1-delta q r)
  have hu : phi0 q * (∫ z in Ioo (0:ℝ) 1, qTerm q r z) ≤
      r^2*L q r*((1-slope0 q)*delta q r*betaMean q (4*q-1) +
        (1-delta q r)*betaMean q (5*q-1)) := by
    rw [betaMean,betaMean, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add h₄ h₅, ← integral_const_mul]
    apply integral_mono_ae (hqint.integrable.const_mul _) ((h₄.add h₅).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact qTerm_bound hq hr hs h hz
  apply le_of_mul_le_mul_left _ hc
  refine le_trans (le_of_eq ?_) hu
  have he := h.density
  field_simp
  linarith only [congrArg (fun x => phi0 q*x) he]

/-- Remaining analytic inputs at one fixed exponent. The conditional
fields separate the two signs of the initial derivative of Phi. -/
structure CriticalInputs (q : ℝ) : Prop where
  regular : ∀ r ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ (U q) r ∧ DifferentiableAt ℝ (V q) r ∧
    DifferentiableAt ℝ (W q) r ∧ DifferentiableAt ℝ (Q q) r
  truncated : ∀ r ∈ Ioo (0:ℝ) 1, WIdentities q r
  lower_branch : slope0 q ≤ 0 → ∀ r ∈ Ioo (0:ℝ) 1, SmallIdentities q r
  upper_branch : 0 < slope0 q → ∀ r ∈ Ioo (0:ℝ) 1, QIdentities q r

/-- Equation (contact9) for the two actual logarithmic derivatives. -/
theorem contact (hq : q ∈ Ioo (0:ℝ) (1/2)) (h : CriticalInputs q)
    (hr : r ∈ Ioo (0:ℝ) 1) (he : W q r ≤ Q q r) :
    0 < W q r ∧ 0 < Q q r ∧
      r*deriv (Q q) r/Q q r < target q r ∧ target q r < r*deriv (W q) r/W q r := by
  obtain ⟨hW,hW'⟩ := W_bounds hq hr (h.truncated r hr)
  have hd := delta_range hq hr
  have hp : 0 < W q r :=
    (add_pos hd.1 (mul_pos
      (mul_pos (by linarith [hq.2] : 0 < 1-q) (sub_pos.mpr hd.2))
      (betaMean_pos hq (by linarith [hq.2] : -1 < -q)))).trans hW
  have hp' := hp.trans_le he
  have hs : 0 < slope0 q := by
    by_contra! hs
    have hl := h.lower_branch hs r hr
    exact he.not_gt (Q_lt_W hq hr hs hW (Q_estimate hq hr hs hl hp'))
  exact ⟨hp,hp',Q_upper hq hr hs (h.upper_branch hs r hr),(lt_div_iff₀ hp).mpr hW'⟩

theorem diff_identity (hq : q ∈ Ioo (0:ℝ) (1/2)) (h : CriticalInputs q)
    (hr : r ∈ Ioo (0:ℝ) 1) :
    deriv (fun t => U q t - V q t) r = L q r*(Q q r-W q r) := by
  obtain ⟨hu,hv,_⟩ := h.regular r hr
  have hl := L_pos_unit hq hr
  rw [show deriv (fun t => U q t - V q t) r = _ from
    (hu.hasDerivAt.sub hv.hasDerivAt).deriv,Q,W]
  field_simp
  ring

theorem critical (hq : q ∈ Ioo (0:ℝ) (1/2)) (h : CriticalInputs q)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (hz : deriv (fun t => U q t - V q t) r = 0) :
    deriv (deriv (fun t => U q t - V q t)) r < 0 := by
  have hl := L_pos_unit hq hr
  rw [diff_identity hq h hr] at hz
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hl.ne')
  obtain ⟨hp,_,h₁,h₂⟩ := contact hq h hr he.ge
  rw [he] at h₁
  have hlt := lt_of_mul_lt_mul_left ((div_lt_div_iff_of_pos_right hp).mp
    (h₁.trans h₂)) hr.1.le
  have hd : deriv (fun t => U q t - V q t) =ᶠ[𝓝 r]
      (fun t => L q t*(Q q t - W q t)) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact diff_identity hq h hx
  obtain ⟨_,_,hw,hu⟩ := h.regular r hr
  have ha := (inverse_slope hq hr).1.hasDerivAt.mul (hu.hasDerivAt.sub hw.hasDerivAt)
  rw [hd.deriv_eq, show deriv (fun t => L q t*(Q q t-W q t)) r = _ from ha.deriv]
  simp only [Pi.sub_apply,he,sub_self,mul_zero,zero_add]
  exact mul_neg_of_pos_of_neg hl (sub_neg.mpr hlt)

theorem overlap_data (hq : q ∈ Ioo (0:ℝ) (1/2)) (h : CriticalInputs q) :
    Arc.OverlapData (U q) (V q) (b q) := data hq.1 hq.2 (critical hq h)


end Lp.Overlap
end

#print axioms Lp.Overlap.contact
#print axioms Lp.Overlap.critical
#print axioms Lp.Overlap.overlap_data

