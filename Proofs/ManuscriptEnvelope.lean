import S4Products
import FamilyZeros

/-! # First-lobe envelope including both endpoints and the first zero -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail
variable {q s t : ℝ}

private theorem chi_envelope (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : rho q ≤ t) (hc : s ≤ 1/3 ∨ √s*t ≤ rho q) :
    |chi q (√s*t)| ≤ (1-s)*exp (-s*Y (rho q) t) := by
  rcases hs.1.eq_or_lt with he|hs₀
  · subst s
    have he : chi q 0 = 1 := (standard_density hq.1).transform_zero
    simp [he]
  rcases hs.2.eq_or_lt with he|hs₁
  · subst s
    have he : t = rho q := (by simpa using hc.resolve_left (by norm_num) : t ≤ rho q).antisymm ht
    simp [he,(first_zero hq).2.1]
  rcases ht.eq_or_lt with he|ht'
  · subst t
    have hr := (first_zero hq).1
    have hs' : √s < 1 := by nlinarith [sq_sqrt hs.1]
    have hp := (first_zero hq).2.2 _ ⟨mul_pos (sqrt_pos.mpr hs₀) hr,
      mul_lt_of_lt_one_left hr hs'⟩
    rw [abs_of_pos hp]
    apply (boundary hq s ⟨hs₀,hs₁⟩).trans
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs.2)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hs.1)
    rw [Y,sub_self,zero_add]
    exact min_le_left _ _
  by_cases hy : √s*t ≤ rho q
  · exact envelope_of_boundary hq (boundary hq) ⟨hs₀,hs₁⟩ ht' hy
  have hχ := (fourzeros hq).2.2.2.2.2.2 _ (lt_of_not_ge hy).le
  exact hχ.1.trans (envelope_low ⟨hs₀,hs₁⟩ (hc.resolve_right hy) _ _)

namespace LobeFamily


theorem lobeenvelope (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : rho q ≤ t) :
    H₀ q (s*(t^2/2)) ≤ (1-s)*exp (-s*Y (rho q) t) ∧
    (s ≤ 1/3 → |H q (s*(t^2/2))| ≤ (1-s)*exp (-s*Y (rho q) t)) := by
  have ht₀ := (first_zero hq).1.trans_le ht
  have he : H q (s*(t^2/2)) = chi q (√s*t) := by
    rw [H,profile,show 2*(s*(t^2/2)) = s*t^2 by ring,sqrt_mul hs.1,sqrt_sq ht₀.le]
  refine ⟨?_,fun hl => ?_⟩
  · rw [H₀]
    by_cases h : s*(t^2/2) ∈ Icc 0 (rho q^2/2)
    · have h₁ : √s*t ≤ rho q := by
        apply le_of_sq_le_sq _ (first_zero hq).1.le
        rw [mul_pow,sq_sqrt hs.1]
        linarith [h.2]
      rw [indicator_of_mem h,he]
      exact (le_abs_self _).trans (chi_envelope hq hs ht (.inr h₁))
    rw [indicator_of_notMem h]
    exact mul_nonneg (sub_nonneg.mpr hs.2) (exp_pos _).le
  rw [he]
  exact chi_envelope hq hs ht (.inl hl)


/-- Apply the closed envelope to the frequencies in the tail integral. -/
theorem tail_envelope (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : s ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioi (rho q)) (hc : s ≤ 1/3 ∨ √s*t ≤ rho q) :
    |chi q (√s*t)| ≤ (1-s)*exp (-s*Y (rho q) t) := by
  have hr := (first_zero hq).1
  have ht₀ := hr.trans ht
  have he : H q (s*(t^2/2)) = chi q (√s*t) := by
    rw [H,profile,show 2*(s*(t^2/2)) = s*t^2 by ring,sqrt_mul hs.1.le,sqrt_sq ht₀.le]
  obtain ⟨h,h'⟩ := lobeenvelope hq (Ioo_subset_Icc_self hs) (le_of_lt ht)
  rcases hc with hc|hc
  · rw [← he]
    exact h' hc
  have hx := mul_pos (sqrt_pos.mpr hs.1) ht₀
  have hm : s*(t^2/2) ∈ Icc 0 (rho q^2/2) := by
    have hv := pow_le_pow_left₀ hx.le hc 2
    rw [mul_pow,sq_sqrt hs.1.le] at hv
    exact ⟨mul_nonneg hs.1.le (by positivity), by linarith⟩
  have hp : 0 ≤ chi q (√s*t) := by
    rcases hc.eq_or_lt with h₁|h₁
    · rw [h₁,(first_zero hq).2.1]
    exact ((first_zero hq).2.2 _ ⟨hx,h₁⟩).le
  rw [H₀,indicator_of_mem hm,he] at h
  rwa [abs_of_nonneg hp]

end LobeFamily
end Lp.Arc.Fourier
end

#print axioms Lp.Arc.Fourier.LobeFamily.lobeenvelope
