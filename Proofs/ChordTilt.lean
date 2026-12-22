import ChordMoments

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}


theorem mix_pow_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    Integrable (fun v => v^n) (mix (1/q)) := by
  haveI := scale_finite hq
  apply (integrable_const (1:ℝ)).mono' (by fun_prop)
  filter_upwards [mix_range (q_domain hq)] with u hu
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hu.1.le _)]
  exact pow_le_one₀ hu.1.le hu.2.le

def tiltEta (q : ℝ) := 3*theta q/(7*(1-theta q))

theorem eta_range (hq : q ∈ Ioo (0:ℝ) (1/2)) : tiltEta q ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨h₀,h₁⟩ := theta_range hq
  have h₂ : 0 < 7*(1-theta q) := by linarith
  exact ⟨div_pos (by positivity) h₂,(div_lt_one h₂).mpr (by linarith)⟩

theorem mix_fourth (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    (∫ v, v^4 ∂mix (1/q)) ≤ (1-tiltEta q)*(∫ v, v^2 ∂mix (1/q)) := by
  haveI := scale_finite hq
  have h₀ := (theta_range hq).2
  have h₁ : 0 < 1-theta q := by linarith
  have h₂ := mix_pow_int hq 2
  have h₄ := mix_pow_int hq 4
  have hd : Integrable (fun v => 1-v^2) (mix (1/q)) := (integrable_const _).sub h₂
  have ht : Integrable (fun v => v^2-v^4) (mix (1/q)) := h₂.sub h₄
  have he : tiltTest = fun v => (v^2-v^4) - 3/7*(1-v^2) := by
    ext v
    unfold tiltTest
    ring
  have hi := tilt_nonneg hq
  rw [he,integral_sub ht (hd.const_mul (3/7)),integral_sub h₂ h₄,integral_const_mul,
    integral_sub (integrable_const _) h₂,mix_second hq] at hi
  rw [mix_second hq,← mul_assoc,sub_mul,one_mul,tiltEta,
    show 3*theta q / (7*(1-theta q))*(1-theta q) = 3/7*theta q by field_simp]
  linarith only [hi]

theorem mix_order (hq : q ∈ Ioo (0:ℝ) (1/2)) (ha : a ∈ Ioo (0:ℝ) 1)
    {f : ℝ → ℝ} (hf : AntitoneOn f (Ioo 0 1)) (hp : ∀ u ∈ Ioo (0:ℝ) 1, 0 < f u)
    {n : ℕ} (hi : Integrable (fun v => v^n * f v) (mix (1/q)))
    (hj : Integrable (fun v => v^(n+2)*f v) (mix (1/q)))
    (h : (∫ v, v^(n+2) ∂mix (1/q)) ≤ a * (∫ v, v^n ∂mix (1/q))) :
    (∫ v, v^(n+2) * f v ∂mix (1/q)) ≤ a * (∫ v, v^n * f v ∂mix (1/q)) := by
  have hs : √a ∈ Ioo (0:ℝ) 1 := ⟨sqrt_pos.mpr ha.1,by simpa using sqrt_lt_sqrt ha.1.le ha.2⟩
  have h₁ : Integrable (fun v => v^(n+2) - a * v^n) (mix (1/q)) :=
    (mix_pow_int hq _).sub ((mix_pow_int hq _).const_mul _)
  have h₂ : (∫ v, (v^(n+2)*f v - a * (v^n * f v)) ∂mix (1/q)) ≤
      ∫ v, (v^(n+2) - a * v^n) * f (√a) ∂mix (1/q) := by
    apply integral_mono_ae (hj.sub (hi.const_mul _)) (h₁.mul_const _)
    filter_upwards [mix_range (q_domain hq)] with v hv
    simp only [Pi.sub_apply,pow_add]
    rw [show v^n*v^2*f v - a*(v^n*f v) = (v^n*v^2-a*v^n)*f v by ring]
    have hv' := pow_nonneg hv.1.le n
    rcases le_total v (√a) with h|h
    · have he := pow_le_pow_left₀ hv.1.le h 2
      rw [sq_sqrt ha.1.le] at he
      apply mul_le_mul_of_nonpos_left (hf hv hs h)
      linarith only [mul_le_mul_of_nonneg_left he hv']
    have he := pow_le_pow_left₀ hs.1.le h 2
    rw [sq_sqrt ha.1.le] at he
    apply mul_le_mul_of_nonneg_left (hf hs hv h)
    linarith only [mul_le_mul_of_nonneg_left he hv']
  rw [integral_sub hj (hi.const_mul _),integral_const_mul,integral_mul_const,
    integral_sub (mix_pow_int hq _) ((mix_pow_int hq _).const_mul _),integral_const_mul] at h₂
  exact sub_nonpos.mp (h₂.trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (hp _ hs).le))

theorem profile_anti (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    AntitoneOn (profile q) (Icc 0 (rho q ^ 2)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (profile_cont hq.1).continuousOn ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (profile_deriv hq hx.1).differentiableAt.differentiableWithinAt
  intro x hx
  rw [interior_Icc] at hx
  rw [(profile_deriv hq hx.1).deriv]
  exact neg_nonpos.mpr (profileSlope_pos hq (Ioo_subset_Icc_self hx)).le

theorem profileSlope_anti (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    AntitoneOn (profileSlope q) (Icc 0 (rho q ^ 2)) := by
  intro x hx y hy h
  unfold profileSlope
  apply mul_le_mul_of_nonneg_left _ (intensity_pos hq).le
  apply integral_mono_ae (profile_int hq y) (profile_int hq x)
  filter_upwards [mix_range (q_domain hq)] with v hv
  exact profile_anti hq (scaled_Icc hx hv) (scaled_Icc hy hv)
    (mul_le_mul_of_nonneg_left h (sq_nonneg v))

theorem mix_shift_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (n : ℕ)
    {g : ℝ → ℝ} (hg : Integrable g (mix (1/q))) :
    Integrable (fun v => v^n * g v) (mix (1/q)) := by
  apply hg.norm.mono' ((by fun_prop : Measurable (fun v : ℝ => v^n)).aestronglyMeasurable.mul
    hg.aestronglyMeasurable)
  filter_upwards [mix_range (q_domain hq)] with u hu
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hu.1.le _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hu.1.le hu.2.le)

theorem mix_ratio (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ico (0:ℝ) (rho q^2)) :
    slopeRate q x ≤ (1-theta q) * hazard q x := by
  have ht : 1-theta q ∈ Ioo (0:ℝ) 1 := by
    constructor <;> linarith [(theta_range hq).1,(theta_range hq).2]
  have hx' := Ico_subset_Icc_self hx
  have hm : (∫ v, v^2*profile q (v^2*x) ∂mix (1/q)) ≤
      (1-theta q) * (∫ v, profile q (v^2*x) ∂mix (1/q)) := by
    have hg := profile_int hq x
    have hh := mix_order hq ht (f := fun v => profile q (v^2*x)) (n := 0)
      (fun u hu v hv h => profile_anti hq (scaled_Icc hx' hu) (scaled_Icc hx' hv)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.1.le h _) hx.1))
      (fun _ hu => profile_pos hq (scale_mem hx hu))
      (by simpa using hg) (mix_shift_int hq 2 hg) (by simpa using (mix_second hq).le)
    simpa using hh
  have hb : slopeMean q x ≤ hazard q x * intensity q *
      (∫ v, v^2*profile q (v^2*x) ∂mix (1/q)) := by
    rw [slopeMean,mul_comm (hazard q x),mul_assoc,← integral_const_mul (hazard q x)]
    apply mul_le_mul_of_nonneg_left _ (intensity_pos hq).le
    apply integral_mono_ae (term_int hq x) ((mix_shift_int hq 2 (profile_int hq x)).const_mul _)
    filter_upwards [mix_range (q_domain hq)] with v hv
    have hxv := scale_mem hx hv
    have he := hazard_mono hq hxv hx (mul_le_of_le_one_left hx.1 (pow_le_one₀ hv.1.le hv.2.le))
    rw [hazard] at he
    rw [slopeTerm,mul_left_comm (hazard q x)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (profile_pos hq hxv)).mp he) (sq_nonneg _)
  rw [slopeRate,div_le_iff₀ (profileSlope_pos hq hx')]
  apply hb.trans
  apply le_trans (mul_le_mul_of_nonneg_left hm (mul_nonneg (hazard_nonneg hq hx)
    (intensity_pos hq).le))
  unfold profileSlope
  exact le_of_eq (by ring)

end Lp.Arc.Fourier
end

