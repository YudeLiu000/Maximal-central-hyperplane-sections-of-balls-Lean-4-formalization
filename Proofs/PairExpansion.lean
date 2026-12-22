import MainTheorem
import ExactPairCutoff

/-! # A one-sided second-order bound for the two-coordinate diagonal
The Euler series bounds the variation of the logarithmic derivative directly. -/
noncomputable section
open Set Real Filter Topology Asymptotics
namespace Lp.Appendix
open Lp.Arc.Fourier Lp.Moments

variable {u v : ℝ}

def decay (u : ℝ) := log 2 - 3*u*Bounds.S (2*u) (u^2)

theorem decay_pos (hu : u ∈ Ioc (0:ℝ) (4/17)) : 0 < decay u :=
  sub_pos.mpr (Bounds.log_rate_cutoff hu.1 hu.2)

private theorem in_domain (hu : u ∈ Ioc (0:ℝ) (4/17)) : u ∈ Ioo (0:ℝ) (1/2) :=
  ⟨hu.1,hu.2.trans_lt (by norm_num)⟩

private theorem decay_upper (hu : u ∈ Ioc (0:ℝ) (4/17)) : decay u ≤ 1 := by
  have h : 0 ≤ 3*u*Bounds.S (2*u) (u^2) :=
    (term_sum (in_domain hu)).nonneg (fun _ => by have := hu.1; unfold term; positivity)
  exact (sub_le_self _ h).trans (by linarith [Real.log_le_sub_one_of_pos two_pos])

theorem decay_control (hu : u ∈ Ioc (0:ℝ) (4/17)) (hv : v ∈ Ioc (0:ℝ) (4/17)) (h : u < v) :
    decay v ≤ decay u ∧ decay u - decay v ≤ (1/u)*(v-u) := by
  have hx := in_domain hu
  have hy := in_domain hv
  have ha := hx.1
  have hb := hy.1
  have hl := log_rate_strict hx hy h
  have hr : 3*v*Bounds.S (2*v) (v^2)*u ≤ 3*u*Bounds.S (2*u) (u^2)*v := by
    refine hasSum_le ?_ ((term_sum hy).mul_right u) ((term_sum hx).mul_right v)
    intro k
    simp only [term,div_mul_eq_mul_div]
    rw [show 3*v*u = 3*u*v by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  refine ⟨sub_le_sub_left hl.le _,?_⟩
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ ha]
  have hc := mul_nonneg (decay_pos hu).le (sub_nonneg.mpr h.le)
  have hd := mul_nonneg (show 0 ≤ 1-log 2 by linarith [Real.log_le_sub_one_of_pos two_pos])
    (sub_nonneg.mpr h.le)
  unfold decay at *
  linarith only [hc,hd,hr]

theorem pair_deriv (hu : u ∈ Ioc (0:ℝ) (4/17)) :
    HasDerivAt (W 2) (-decay u*W 2 u) u := by
  have hd := (all_inputs.log_deriv u hu).exp
  rw [Real.exp_log (W_two_positive (in_domain hu)),mul_comm,
    show 3*u*Bounds.S (2*u) (u^2) - log 2 = -decay u by unfold decay; ring] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (in_domain hu).1 (in_domain hu).2] with r hr
  exact (Real.exp_log (W_two_positive hr)).symm

theorem pair_remainder (hu : u ∈ Ioc (0:ℝ) (4/17)) (hv : v ∈ Ioc (0:ℝ) (4/17))
    (h : u < v) (he : W 2 u = 1) :
    |W 2 v-1+decay u*(v-u)| ≤ (1/u+1)*(v-u)^2 := by
  have hsub : Icc u v ⊆ Ioc (0:ℝ) (4/17) := fun _ hx =>
    ⟨hu.1.trans_le hx.1,hx.2.trans hv.2⟩
  obtain ⟨r,hr,hs⟩ := exists_hasDerivAt_eq_slope (W 2) (fun r => -decay r*W 2 r) h
    (fun x hx => (pair_deriv (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx => pair_deriv (hsub (Ioo_subset_Icc_self hx)))
  have hr' := hsub (Ioo_subset_Icc_self hr)
  have hd := decay_control hu hr' hr.1
  have hw₀ := W_two_positive (in_domain hr')
  have hw : W 2 r < 1 := (all_inputs.comparison.toCrossing.dec_two hu hr' hr.1).trans_eq he
  have hw' := all_inputs.comparison.toCrossing.dec_two hr' hv hr.2
  have heq : W 2 v-1 = -decay r*W 2 r*(v-u) := by
    rw [he] at hs
    exact (eq_div_iff (sub_pos.mpr h).ne').mp hs |>.symm
  have hd₀ := decay_pos hr'
  have hd₁ := decay_upper hr'
  have hf : 0 ≤ decay u-decay r*W 2 r :=
    sub_nonneg.mpr ((mul_le_of_le_one_right hd₀.le hw.le).trans hd.1)
  have hf₁ : decay u-decay r*W 2 r ≤ (1/u+1)*(v-u) := by
    have hr₁ : 1-W 2 r ≤ v-u := by
      have h₁ := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right hd₀.le hw.le).trans hd₁) (sub_nonneg.mpr h.le)
      linarith only [h₁,heq,hw']
    have h₂ := hd.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2.le u)
      (one_div_pos.mpr hu.1).le)
    have h₃ := mul_le_mul_of_nonneg_right hd₁ (sub_nonneg.mpr hw.le)
    linarith only [h₂,h₃,hr₁]
  rw [heq,show -decay r*W 2 r*(v-u)+decay u*(v-u) = (decay u-decay r*W 2 r)*(v-u) by ring,
    abs_of_nonneg (mul_nonneg hf (sub_nonneg.mpr h.le)),sq,←mul_assoc]
  exact mul_le_mul_of_nonneg_right hf₁ (sub_nonneg.mpr h.le)

theorem theta_differentiable (hu : 0 < u) : DifferentiableAt ℝ theta u := by
  have h (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ Gamma x :=
    Real.differentiableAt_Gamma (by intro m; linarith [Nat.cast_nonneg (α := ℝ) m])
  have h₁ := (h (u+1) (by positivity)).comp u
    (show DifferentiableAt ℝ (fun r => r+1) u by fun_prop)
  have h₃ := (h (3*u+1) (by positivity)).comp u
    (show DifferentiableAt ℝ (fun r => 3*r+1) u by fun_prop)
  have h₅ := (h (5*u+1) (by positivity)).comp u
    (show DifferentiableAt ℝ (fun r => 5*r+1) u by fun_prop)
  have hn := Real.Gamma_pos_of_pos (show 0 < 3*u+1 by positivity)
  exact (((h₅.mul h₁).div (h₃.pow 2) (pow_ne_zero 2 hn.ne')).const_mul (3/5)).const_sub 1

end Lp.Appendix
end
#print axioms Lp.Appendix.pair_remainder
