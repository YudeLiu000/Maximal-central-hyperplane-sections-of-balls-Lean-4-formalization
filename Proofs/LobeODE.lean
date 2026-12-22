import Oscillation

noncomputable section
open MeasureTheory Set Filter Real Topology

namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q p a x v : ℝ}


theorem hazard_cont (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    ContinuousOn (hazard q) (Ico (0:ℝ) (rho q ^ 2)) :=
  (profileSlope_cont hq).continuousOn.div (profile_cont hq.1).continuousOn
    fun _ hx => (profile_pos hq hx).ne'

theorem hazard_eq (_hq : q ∈ Ioo (0 : ℝ) (1/2)) (x : ℝ) :
    hazard q x =
      intensity q * ∫ v, profile q (v^2*x) / profile q x ∂mix (1/q) := by
  rw [hazard, profileSlope, integral_div, mul_div_assoc]

theorem scale_mem (hx : x ∈ Ico (0:ℝ) (rho q ^ 2)) (hv : v ∈ Ioo (0:ℝ) 1) :
    v^2 * x ∈ Ico (0:ℝ) (rho q ^ 2) :=
  ⟨mul_nonneg (sq_nonneg v) hx.1,
    (mul_le_of_le_one_left hx.1 (pow_le_one₀ hv.1.le hv.2.le)).trans_lt hx.2⟩

theorem hazard_nonneg (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hx : x ∈ Ico (0:ℝ) (rho q ^ 2)) :
    0 ≤ hazard q x := by
  rw [hazard_eq hq]
  apply mul_nonneg (intensity_pos hq).le
  apply integral_nonneg_of_ae
  filter_upwards [mix_range (q_domain hq)] with v hv
  exact (div_pos (profile_pos hq (scale_mem hx hv)) (profile_pos hq hx)).le

theorem scaled_mem {s : ℝ} (hx : x ∈ Ico (0:ℝ) (rho q ^ 2))
    (hs : s ∈ Icc (0:ℝ) 1) : s*x ∈ Ico (0:ℝ) (rho q ^ 2) :=
  ⟨mul_nonneg hs.1 hx.1, (mul_le_of_le_one_left hx.1 hs.2).trans_lt hx.2⟩

theorem hazard_int {s : ℝ} (hq : q ∈ Ioo (0 : ℝ) (1/2))
    (hx : x ∈ Ico (0:ℝ) (rho q ^ 2)) (hs : s ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun u => hazard q (u*x)) volume s 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hs.2]
  exact (hazard_cont hq).comp (continuous_id'.mul continuous_const).continuousOn
    fun _ hu => scaled_mem hx ⟨hs.1.trans hu.1,hu.2⟩

theorem hazard_log {s : ℝ} (hq : q ∈ Ioo (0 : ℝ) (1/2))
    (hx : x ∈ Ico (0:ℝ) (rho q ^ 2)) (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ u in s..1, x * hazard q (u*x)) = log (profile q (s*x) / profile q x) := by
  rcases hx.1.eq_or_lt with h | h
  · simp [← h, profile_zero hq.1]
  have hmem (u : ℝ) (hu : u ∈ Icc s 1) : u*x ∈ Ico (0:ℝ) (rho q ^ 2) :=
    scaled_mem hx ⟨hs.1.trans hu.1,hu.2⟩
  have hc : ContinuousOn (fun u => -log (profile q (u*x))) (Icc s 1) :=
    (((profile_cont hq.1).comp (continuous_id'.mul continuous_const)).continuousOn.log
      fun u hu => (profile_pos hq (hmem u hu)).ne').neg
  have hd (u : ℝ) (hu : u ∈ Ioo s 1) : HasDerivAt (fun u => -log (profile q (u*x)))
      (x * hazard q (u*x)) u := by
    have hu₀ := mul_pos (hs.1.trans_lt hu.1) h
    have h₁ := (profile_deriv hq hu₀).comp u ((hasDerivAt_id' u).mul_const x)
    have h₂ : (profile q ∘ (fun t => t*x)) u ≠ 0 :=
      (profile_pos hq (hmem u ⟨hu.1.le,hu.2.le⟩)).ne'
    convert (h₁.log h₂).neg using 1
    simp only [Function.comp_apply, hazard]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 hc hd
    ((hazard_int hq hx hs).const_mul x), one_mul,
    Real.log_div (profile_pos hq (scaled_mem hx hs)).ne' (profile_pos hq hx).ne']
  ring

theorem potential_repr (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) (rho q ^ 2)) :
    potential q x = ∫ u in (0:ℝ)..1, hazard q (u*x) := by
  have h := hazard_log hq (show x ∈ Ico (0:ℝ) (rho q ^ 2) from ⟨hx.1.le,hx.2⟩)
    (left_mem_Icc.mpr zero_le_one)
  rw [intervalIntegral.integral_const_mul, zero_mul, profile_zero hq.1, one_div, Real.log_inv] at h
  change -Real.log (profile q x) / x = _
  exact (div_eq_iff hx.1.ne').mpr (by rw [mul_comm]; exact h.symm)

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.profile_deriv
#print axioms Lp.Arc.Fourier.potential_repr



