import ProfilePair

noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.PairOverlap
open Overlap Density Diagonal
variable {q : ℝ}

theorem pair_spec (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ C, Radial.PairKernel (profile 1 q) (slope q) C := by
  have hs := Diagonal.sigma_pos hq.1
  have hm := magnitude_cont hq
  have hn (s : ℝ) : 0 ≤ slope q |s| :=
    mul_nonneg (by positivity) (div_nonneg (magnitude_nonneg hq _) (by positivity))
  refine ⟨max (exp (logNormal q)) (exp (logNormal q)^2 *
    (∫ v in Ioi (0:ℝ), exp (-v)*v)),?_,?_,?_,?_,hn,profile_diff hq,?_,?_⟩
  · intro x hx y hy hxy
    have hu : 0 < sigma q * x := mul_pos hs hx
    have hv : 0 < sigma q * y := mul_pos hs hy
    rw [slope,slope,magnitude_div q hu,magnitude_div q hv]
    exact mul_lt_mul_of_pos_left (mixedSlope_anti hq.1 (by linarith [hq.2])
      hu hv (mul_lt_mul_of_pos_left hxy hs)) (by positivity)
  · intro x hx
    have hx' : 0 < x := hx
    unfold slope
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · have he := (magnitude_vanish hq).comp (tendsto_id.const_mul_atTop hs)
    simpa only [slope,Function.comp_def,id_eq,mul_zero] using
      he.const_mul (exp (logNormal q)^2*sigma q)
  · unfold slope
    fun_prop
  · intro s
    by_cases h : s = 0
    · subst s
      rw [mul_zero,norm_zero]
      exact le_max_of_le_left (exp_pos _).le
    apply le_max_of_le_right
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn s),slope]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (magnitude_le hq (sigma q*|s|)) (sq_nonneg _))
    rw [Real.norm_of_nonneg (magnitude_nonneg hq _)]
    have hs' := abs_pos.mpr h
    exact le_of_eq (by field_simp)
  · intro s
    exact le_max_of_le_left (test_bounded 1 hq _)

theorem step (hq : q ∈ Ioo (0:ℝ) (1/2)) (n : ℕ)
    (h : StrictConvexOn ℝ (Ici 0) (test n q)) :
    StrictConvexOn ℝ (Ici 0) (test (n+2) q) := by
  obtain ⟨_,hK⟩ := pair_spec hq
  apply Radial.convolution_strict hK (test_continuous n hq) h (profile_int n hq)
    (test_continuous (n+2) hq)
  intro y
  rw [← profile_step n hq,profile,test,test,Real.sqrt_sq (Real.sqrt_nonneg y)]

theorem odd_convex (hq : q ∈ Ioo (0:ℝ) (1/2)) (k : ℕ) :
    StrictConvexOn ℝ (Ici 0) (test (2*k+1) q) := by
  induction k with
  | zero => exact test_pair_convex hq
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+2 by omega]
    exact step hq _ ih

theorem odd_derivative (hq : q ∈ Ioo (0:ℝ) (1/2)) (k : ℕ) :
    0 < deriv (W (2*k+3)) q := by
  rw [show 2*k+3=2*k+1+2 by omega,W_test_deriv (2*k+1) hq]
  exact mul_pos (by positivity) (test_positive hq (odd_convex hq k))

theorem of_triple (hq : q ∈ Ioo (0:ℝ) (1/2))
    (h : StrictConvexOn ℝ (Ici 0) (test 2 q)) (n : ℕ) (hn : 1 ≤ n) :
    StrictConvexOn ℝ (Ici 0) (test n q) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h₁ : n = 1
    · subst n; exact test_pair_convex hq
    by_cases h₂ : n = 2
    · subst n; exact h
    have hs := step hq (n-2) (ih (n-2) (by omega) (by omega))
    rwa [Nat.sub_add_cancel (show 2 ≤ n by omega)] at hs

end Lp.PairOverlap
end
#print axioms Lp.PairOverlap.odd_derivative
#print axioms Lp.PairOverlap.of_triple
