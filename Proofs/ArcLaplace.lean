import ArcTail

/-! §4.3. The estimate for J uses the original decreasing logarithm and sinh comparison. -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Arc.Fourier

variable {m : ℕ} {q θ s ρ t : ℝ}

open TailFactor
def mgfBound (θ u : ℝ) := exp (-((1/3 + 2*k θ)*u)) * (Real.sinh u / u)

private theorem k_lower (hθ : θ ∈ Ioo (0:ℝ) (2/5)) : 5/9 ≤ k θ :=
  (k_range hθ).1.le

private theorem mgf_pos (ht : 0 < t) (θ : ℝ) : 0 < mgfBound θ t :=
  mul_pos (Real.exp_pos _) (div_pos (Real.sinh_pos_iff.mpr ht) ht)


private theorem A_estimate (hθ : θ ∈ Ioo (0 : ℝ) (2/5)) (ht : 0 < t) :
    √(1+t) * TailFactor.A (k θ) t * mgfBound θ (2*t) ≤ T t := by
  have h := (E_decreasing ht).antitoneOn
    (Set.mem_Ici.mpr le_rfl) (show k θ ∈ Ici (5/9 : ℝ) from k_lower hθ) (k_lower hθ)
  have hs := Real.sinh_pos_iff.mpr (show 0 < 2*t by positivity)
  have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sqrt_nonneg (1+t)))
    (div_pos hs (show 0 < 2*t by positivity)).le
  unfold T
  unfold mgfBound
  rw [← mul_assoc,mul_assoc (√(1+t))]
  exact hr

private theorem coeff_estimate (m : ℕ) (hθ : θ ∈ Ioo (0 : ℝ) (2/5))
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    (1 - s) ^ 2 * invWeight m θ s ≤ A (k θ) (m * s / 2) := by
  have hs1 := sub_pos.mpr hs.2
  have he : (1 - s) ^ 2 * invWeight m θ s = A (k θ) (m * s / 2) +
      (1 - 2 * k θ) * m * s ^ 2 / 2 := by
    unfold invWeight A
    field_simp
    ring
  rw [he]
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by linarith [k_lower hθ]) (Nat.cast_nonneg _)) (sq_nonneg _)) two_pos.le)

private theorem J_estimate (hm : 2 ≤ m) (hθ : θ ∈ Ioo (0 : ℝ) (2/5))
    (hs : s ∈ Ioo (0 : ℝ) 1) (hl : laplace m q ρ s ≤ mgfBound θ (m*s)) :
    J m q ρ θ s ≤ (1-s)^(m-2) * T (m*s/2) := by
  have hm0 : 0 < m := by omega
  have hs0 := hs.1
  have hs1 := sub_pos.mpr hs.2
  have hw : 0 < invWeight m θ s := by
    rw [← weight_inv hm0 hθ hs]
    exact one_div_pos.mpr (weight_spec (by positivity) hθ hs).1.1
  have ht : 0 < (m : ℝ) * s / 2 := by positivity
  have h2 : 2 * ((m : ℝ) * s / 2) = m * s := by ring
  calc
    _ = (1-s)^(m-2) * (√(1 + m*s / 2) * ((1-s)^2 * invWeight m θ s) *
        laplace m q ρ s) := by
      unfold J U
      rw [show (1-s)^m = (1-s)^(m-2) * (1-s)^2 by rw [← pow_add, Nat.sub_add_cancel hm]]
      ring
    _ ≤ (1-s)^(m-2) * (√(1 + m*s / 2) * A (k θ) (m*s / 2) * mgfBound θ (m*s)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (mul_le_mul_of_nonneg_left hl (by positivity :
        0 ≤ √(1 + m*s / 2) * ((1-s)^2 * invWeight m θ s))).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (coeff_estimate m hθ hs) (Real.sqrt_nonneg _))
        (mgf_pos (by positivity) _).le
    _ ≤ _ := by
      have h := A_estimate hθ ht
      rw [h2] at h
      exact mul_le_mul_of_nonneg_left h (by positivity)

theorem tail_small (hm : 2 ≤ m) (hθ : θ ∈ Ioo (0 : ℝ) (2/5))
    (hs : s ∈ Ioo (0 : ℝ) 1) (hcase : m + 2 = 4 ∨ s ≤ 1/2)
    (hl : laplace m q ρ s ≤ mgfBound θ (m*s)) :
    J m q ρ θ s < 1 - budget (m+2) s := by
  have hj := J_estimate hm hθ hs hl
  have hs0 := hs.1
  have hs1 := sub_pos.mpr hs.2
  refine hj.trans_lt ?_
  unfold budget
  rcases eq_or_lt_of_le hm with htwo | hthree
  · subst m
    rw [if_pos (rfl : 2+2 = 4)]
    norm_num [show 2*s / 2 = s by ring]
    split
    · simpa using T_one hs0
    · linarith [T_eight_ninths (show 1/3 < s by linarith)]
  · rw [if_neg (by omega : m+2 ≠ 4)]
    have hm3 : 3 ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
    have hs2 := hcase.resolve_left (by omega : m+2 ≠ 4)
    have hp : (1-s)^(m-2) ≤ 1-s := pow_le_of_le_one hs1.le (by linarith) (by omega)
    split
    · exact (mul_lt_of_lt_one_right (by positivity)
        (T_one (by positivity))).trans_le hp
    · have ht : 1/2 < (m : ℝ) * s / 2 := by nlinarith
      have h := mul_lt_mul_of_pos_left (T_five_sixths ht)
        (by positivity : 0 < (1-s)^(m-2))
      linarith

/-! ## Linking the first zero and transform estimates to the chord -/

open Lp.FourierTail

theorem cutoff_bound (hq : 0 < q) (hz : chi q ρ = 0) : 1 ≤ ρ ^ 2 / 2 := by
  let g := standard q
  have hd := standard_density hq
  have hc : Continuous (fun x => Real.cos (ρ * x) * g x) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hd.cont
  have hi : Integrable (fun x => Real.cos (ρ * x) * g x) := by
    refine hd.integrable.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    change ‖Real.cos (ρ*x) * standard q x‖ ≤ standard q x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hd.pos _)]
    exact mul_le_of_le_one_left (hd.pos _).le (Real.abs_cos_le_one _)
  have hb (u : ℝ) : 1 - u ^ 2 / 2 ≤ Real.cos u := by
    have he := Real.cos_two_mul' (u / 2)
    rw [show 2 * (u / 2) = u by ring] at he
    linarith [Real.sin_sq_add_cos_sq (u / 2), Real.sin_sq_le_sq (x := u / 2)]
  have hx := hd.second_integrable.const_mul (ρ ^ 2 / 2)
  have hle : (∫ x, g x - (ρ ^ 2 / 2) * (x ^ 2 * g x)) ≤ chi q ρ := by
    refine integral_mono (hd.integrable.sub hx) hi ?_
    intro x
    change g x - ρ ^ 2 / 2 * (x ^ 2 * g x) ≤ Real.cos (ρ*x) * g x
    have hx' : 0 < g x := hd.pos x
    linarith only [mul_le_mul_of_nonneg_right (hb (ρ*x)) hx'.le]
  unfold g at hle
  rw [integral_sub hd.integrable hx, hd.mass, integral_const_mul, hd.second, hz] at hle
  linarith

theorem lam_strict : lam < 2/(3*Real.exp 1) := by
  have hl : lam < 2/9 := by nlinarith [lam_sq,sq_nonneg (lam-2/9)]
  exact hl.trans (div_lt_div_of_pos_left two_pos (by positivity) (by linarith [Real.exp_one_lt_d9]))

theorem envelope_low (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s ≤ 1/3) (ρ t : ℝ) :
    lam ≤ (1 - s) * Real.exp (-s * Y ρ t) := by
  have hy : Y ρ t ≤ 3 := min_le_right _ _
  have he : Real.exp (-1) ≤ Real.exp (-s * Y ρ t) :=
    Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hy hs.1.le])
  refine lam_strict.le.trans ?_
  rw [show 2/(3*Real.exp 1) = 2/3 * Real.exp (-1) by rw [Real.exp_neg]; ring]
  exact mul_le_mul (by linarith) he (Real.exp_pos _).le (by linarith [hs.2])

/-- The remaining lobe facts involve the actual characteristic function and
the actual weighted Laplace integral. No inequality between sections is assumed. -/
structure Lobe (m : ℕ) (q ρ θ : ℝ) : Prop where
  radius : 0 < ρ
  zero : chi q ρ = 0
  positive : ∀ t ∈ Ioo (0 : ℝ) ρ, 0 < chi q t
  moment : θ ∈ Ioo (0 : ℝ) (2/5)
  potential_convex : ConvexOn ℝ (Ioo 0 (ρ ^ 2)) (potential q)
  strict : StrictConvexOn ℝ (Icc (coord m θ 1) (coord m θ 0)) (major q ρ θ)
  oscillation : ∀ t ∈ Ioi ρ, |chi q t| ≤ lam
  envelope : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioi ρ, √s * t ≤ ρ →
    |chi q (√s * t)| ≤ (1 - s) * exp (-s * Y ρ t)
  mgf : ∀ u : ℝ, 0 < u → expectation q ρ (fun t => exp (-u * Y ρ t)) ≤ mgfBound θ u

theorem Lobe.shape (h : Lobe m q ρ θ) (hm : 2 ≤ m) (hq : 0 < q) :
    Shape m q ρ θ where
  radius := h.radius
  cutoff := cutoff_bound hq h.zero
  oscillation := h.oscillation
  envelope := by
    intro s hs t ht hc
    by_cases hy : √s * t ≤ ρ
    · exact h.envelope s hs t ht hy
    exact (h.oscillation _ (lt_of_not_ge hy)).trans
      (envelope_low hs (hc.resolve_right hy) _ _)
  small := by
    intro s hs hc
    have hs0 := hs.1
    have hm0 : 0 < m := by omega
    apply tail_small hm h.moment hs hc
    simpa only [laplace, neg_mul] using h.mgf (m*s) (by positivity)
  moment := h.moment
  positive := h.positive
  potential_convex := h.potential_convex
  strict := h.strict

theorem chord_of_lobe {n : ℕ} {p : ℝ} (hn : 4 ≤ n) (hp : 2 < p)
    (h : ∃ ρ θ, Lobe (n - 2) (1/p) ρ θ) :
    ∃ m θ C P R B J, ChordEstimates n (fun s => sectionVol p (arc n s)) m θ C P R B J := by
  obtain ⟨ρ, θ, hs⟩ := h
  exact chord_estimates hn hp ⟨ρ, θ, hs.shape (by omega) (one_div_pos.mpr (by linarith))⟩

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.tail_small
#print axioms Lp.Arc.Fourier.chord_of_lobe
