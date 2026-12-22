import Restore5Regular
import Restore5Weights

/-! Initial copy, Step 2. Differentiate V twice using the compact bounds
for the analytic extension of M and its derivatives. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace Lp.Overlap.Manuscript
variable {q r a z c : ℝ} {G : ℝ → ℝ}

def vKernel (q a : ℝ) (G : ℝ → ℝ) (r z : ℝ) := 2*q * weight q a z * G (r*z^q)
def vMean (q a : ℝ) (G : ℝ → ℝ) (r : ℝ) := ∫ z in Ioo (0:ℝ) 1, vKernel q a G r z

private theorem vKernel_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hc : c ∈ Ioo (0:ℝ) 1)
    (hG : AnalyticOnNhd ℝ G (Ico 0 1)) (a : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Ioc (0:ℝ) c, ∀ z ∈ Ioo (0:ℝ) 1,
      ‖vKernel q a G t z‖ ≤ C*weight q a z := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := c)).exists_bound_of_continuousOn
    (hG.continuousOn.mono (Icc_subset_Ico_right hc.2))
  refine ⟨2*q*M,?_⟩
  intro t ht z hz
  have hh := pow_unit hq.1 hz
  have hs : t*z^q ∈ Icc 0 c := ⟨(mul_pos ht.1 hh.1).le,
    (mul_le_of_le_one_right ht.1.le hh.2.le).trans ht.2⟩
  have hw := weight_pos hq.2 a hz
  have hq₀ := hq.1
  rw [vKernel,norm_mul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hM _ hs) (by positivity)).trans_eq (by ring)

private theorem vKernel_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hG : AnalyticOnNhd ℝ G (Ico 0 1)) (ha : -1 < a) :
    IntegrableOn (vKernel q a G r) (Ioo 0 1) := by
  obtain ⟨C,hC⟩ := vKernel_bound hq hr hG a
  have hm : Measurable (fun z => 2*q*weight q a z) := by unfold weight; fun_prop
  have hc : ContinuousOn (fun z : ℝ => G (r*z^q)) (Ioo 0 1) :=
    hG.continuousOn.comp (continuous_const.mul (Real.continuous_rpow_const hq.1.le)).continuousOn
      (fun _ hz => Ioo_subset_Ico_self (scaled_unit hr (pow_unit hq.1 hz)))
  apply ((weight_integrable hq.2 ha).integrable.const_mul C).mono'
    (hm.aestronglyMeasurable.mul (hc.aestronglyMeasurable measurableSet_Ioo))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact hC r ⟨hr.1,le_rfl⟩ z hz

private theorem vKernel_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) (hG : AnalyticOnNhd ℝ G (Ico 0 1)) (a : ℝ) :
    HasDerivAt (fun t => vKernel q a G t z) (vKernel q (a+q) (deriv G) r z) r := by
  have hd := (hG _ (Ioo_subset_Ico_self (scaled_unit hr (pow_unit hq.1 hz)))).differentiableAt
  apply ((hd.hasDerivAt.comp r ((hasDerivAt_id' r).mul_const (z^q))).const_mul
    (2*q*weight q a z)).congr_deriv
  rw [vKernel,← weight_mul_pow hz]
  ring

theorem vMean_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hG : AnalyticOnNhd ℝ G (Ico 0 1)) (ha : -1 < a) :
    HasDerivAt (vMean q a G) (vMean q (a+q) (deriv G) r) r := by
  obtain ⟨c,hc,hc'⟩ := exists_between hr.2
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds hr.1 hc)
  have ha' : -1 < a+q := by linarith [hq.1]
  have hd : AnalyticOnNhd ℝ (deriv G) (Ico 0 1) := fun _ hx => (hG _ hx).deriv
  obtain ⟨C,hC⟩ := vKernel_bound hq ⟨hr.1.trans hc,hc'⟩ hd (a+q)
  have hi := (weight_integrable hq.2 ha').integrable.const_mul C
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := vKernel q a G)
    (F' := vKernel q (a+q) (deriv G)) hε ?_ (vKernel_integrable hq hr hG ha).integrable
    (vKernel_integrable hq hr hd ha').integrable.aestronglyMeasurable ?_ hi ?_).2
  · filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact (vKernel_integrable hq ht hG ha).integrable.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact fun t ht => hC t (Ioo_subset_Ioc_self (he ht)) z hz
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact fun t ht => vKernel_deriv hq ⟨(he ht).1,(he ht).2.trans hc'⟩ hz hG a

theorem V_calculus (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (V q) (-(2*q/r^2)*qMean q r) r ∧ DifferentiableAt ℝ (deriv (V q)) r := by
  obtain ⟨G,hG,he,_⟩ := M_extension hq
  have hk (t : ℝ) (ht : 0 < t) (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) :
      vTerm q t z = vKernel q (3*q-1) G t z := by
    rw [vKernel,he (mul_pos ht (Real.rpow_pos_of_pos hz.1 q)).le]
    rfl
  have ha : -1 < 3*q-1 := by linarith [hq.1]
  have hb : -1 < 3*q-1+q := by linarith [hq.1]
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (V q) (vMean q (3*q-1+q) (deriv G) t) t := by
    apply (vMean_deriv hq ht hG ha).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht.1] with s hs
    exact setIntegral_congr_fun measurableSet_Ioo (hk s hs)
  constructor
  · apply (hd _ hr).congr_deriv
    rw [vMean,qMean,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    apply HasDerivAt.unique _ (vTerm_deriv hq hr hz)
    apply (vKernel_deriv hq hr hz hG (3*q-1)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr.1] with s hs using hk s hs z hz
  have hd' : AnalyticOnNhd ℝ (deriv G) (Ico 0 1) := fun _ hx => (hG _ hx).deriv
  apply (vMean_deriv hq hr hd' hb).differentiableAt.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht using (hd _ ht).deriv

theorem V_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (V q) (-(2*q/r^2)*qMean q r) r := (V_calculus hq hr).1

theorem Q_density (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    r^2 * L q r * Q q r = 2*q * qMean q r := by
  rw [Q,(V_deriv hq hr).deriv]
  have h₀ := hr.1
  have h₁ := L_pos_unit hq hr
  field_simp

theorem Q_pos_unit (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < Q q r := by
  rw [Q,(V_deriv hq hr).deriv,neg_mul,neg_neg]
  have hm := qMean_pos hq hr
  have h₀ := hr.1
  have h₁ := L_pos_unit hq hr
  have h₂ := hq.1
  positivity

theorem Q_density_scaled (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    r^2 * L q r * Q q r =
      2*(1-2*q) * (∫ s in Ioo (0:ℝ) 1, denominator q r s) ∧ 0 < Q q r := by
  have ha : 0 < 1-2*q := by linarith [hq.2]
  refine ⟨?_,Q_pos_unit hq hr⟩
  rw [Q_density hq hr,denominator_int_eq hq]
  field_simp

end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.V_calculus
#print axioms Lp.Overlap.Manuscript.Q_density_scaled
