import Restore5Smooth
import Restore5Parts
import Restore5Gain

/-! Initial copy, §5. Feed the manuscript comparisons and the differentiated
overlap integral into the critical-point and overlap theorems. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap.Manuscript

variable {q r x : ℝ}

theorem correction_smooth (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    (∀ m : ℕ, ContDiffOn ℝ m (fun r : ℝ => integralK q (r^(1/q))) (Ioo 0 1)) ∧
    StrictMonoOn (fun r : ℝ => integralK q (r^(1/q))) (Ioo 0 1) := by
  obtain ⟨hd,hm⟩ := integralK_smooth hq
  have hu := one_div_pos.mpr hq.1
  constructor
  · intro m
    exact (hd m).comp
      (f := fun r : ℝ => r^(1/q)) (s := Ioo (0:ℝ) 1)
      (fun _ hx => (Real.contDiffAt_rpow_const_of_ne hx.1.ne').contDiffWithinAt)
      (fun _ hx => pow_unit hu hx)
  exact fun _ hx _ hy h => hm (pow_unit hu hx) (pow_unit hu hy)
    (Real.rpow_lt_rpow hx.1.le h hu)

theorem integralK_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (integralK q) (deriv (integralK q) a) a ∧ 0 ≤ deriv (integralK q) a := by
  obtain ⟨hd,hm⟩ := integralK_smooth hq
  constructor
  · have hi : ContDiffOn ℝ 1 (integralK q) (Ioo 0 1) := by simpa using hd 1
    exact ((hi.differentiableOn le_rfl).differentiableAt (Ioo_mem_nhds ha.1 ha.2)).hasDerivAt
  rw [← derivWithin_of_isOpen isOpen_Ioo ha]
  exact hm.monotoneOn.derivWithin_nonneg

theorem K_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (K q) r ∧ (2/q - w q r)*K q r ≤ r * deriv (K q) r := by
  have ha := pow_unit (one_div_pos.mpr hq.1) hr
  have hL := L_pos_unit hq hr
  have hp := Real.hasDerivAt_rpow_const (p := 1/q) (Or.inl hr.1.ne')
  have hd := ((((hp.fun_pow 2).mul ((integralK_deriv hq ha).1.comp r hp)).const_mul
    (2*q*(1-2*q))).fun_div (inverse_slope hq hr).1.hasDerivAt hL.ne')
  refine ⟨hd.differentiableAt,?_⟩
  have hi := (integralK_deriv hq ha).2
  have h₀ := hr.1
  have h₁ := hq.1
  have h₂ : 0 < 1-2*q := by linarith [hq.2]
  have h₃ := ha.1
  rw [show deriv (K q) r = _ from hd.deriv,Real.rpow_sub_one h₀.ne']
  simp only [Function.comp_apply,Pi.mul_apply]
  apply sub_nonneg.mp
  convert (show 0 ≤ 2*q*(1-2*q)*(r^(1/q))^3 / (q*L q r) *
    (deriv (integralK q) (r^(1/q))) from by positivity) using 1
  unfold K w
  norm_num
  field_simp
  ring

/-- Moving the normalization inside the expectation before truncation. -/
theorem fullLoss_normalize (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    (∫ z in Ioo (0:ℝ) 1, factor q z * (L q (r/z^q) / L q r - 1)) =
      (∫ z in Ioo (0:ℝ) 1, fullLoss q r z) / L q r := by
  have hl := L_pos_unit hq hr
  rw [← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    unfold fullLoss
    field_simp

/-- Equation at lines 1385–1388, before clipping the argument to 1. -/
theorem W_untruncated (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    W q r = 1 - 2*q*(∫ z in Ioo (0:ℝ) 1, factor q z * (L q (r/z^q) / L q r - 1)) := by
  have hl := L_pos_unit hq hr
  rw [fullLoss_normalize hq hr,W,(U_deriv hq hr).deriv]
  field_simp
  ring
theorem W_expansion (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    W q r = 1 - 2*q*(∫ z in Ioo (0:ℝ) 1, loss q r z) + K q r := by
  have hL := L_pos_unit hq hr
  have h := residue_integral hq hr
  unfold residue at h
  rw [integral_sub ((loss_integrable hq hr).integrable.const_mul _) (fullLoss_integrable hq hr).integrable,
    integral_const_mul] at h
  rw [W_untruncated hq hr,fullLoss_normalize hq hr,K]
  field_simp
  linarith only [congrArg (fun x => 2*q*x) h]

theorem W_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (W q) r ∧
      2*q*(∫ z in Ioo (0:ℝ) 1, gain q r z) + (2/q - w q r)*K q r ≤ r * deriv (W q) r := by
  obtain ⟨hk,hk'⟩ := K_deriv hq hr
  have he : W q =ᶠ[𝓝 r] fun t =>
      1 - 2*q*(∫ z in Ioo (0:ℝ) 1, loss q t z) + K q t := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact W_expansion hq ht
  have hd := ((((loss_int_deriv hq hr).const_mul (2*q)).const_sub 1).add
    hk.hasDerivAt).congr_of_eventuallyEq he
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,mul_add]
  exact add_le_add (le_of_eq (by have h₀ := hr.1; field_simp)) hk'


end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.correction_smooth
#print axioms Lp.Overlap.Manuscript.W_deriv
