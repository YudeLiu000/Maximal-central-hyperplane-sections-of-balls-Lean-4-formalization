import DiagonalHazard
import AppendixUniform

/-! # A cubic upper estimate for the inverse first lobe -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail
variable {q x z t s : ℝ}

private def rat (z : ℝ) := z + 4*z^2 / (8-7*z)
private def rat' (z : ℝ) := 1 + (64*z-28*z^2) / (8-7*z)^2

private theorem rat_diff (hz : z < 1) : HasDerivAt rat (rat' z) z := by
  have h := hasDerivAt_id' z
  have hd : 0 < 8-7*z := by linarith
  convert h.add (((h.pow 2).const_mul 4).div ((h.const_mul 7).const_sub 8) hd.ne') using 1
  norm_num [rat']
  field_simp
  ring

private theorem rat_bound (hz : z < 1) :
    rat' z ≤ 1 + z/(1-z) + 3/7*(z/(1-z))^2 := by
  have h₁ : 0 < 1-z := by linarith
  have h₂ : 0 < 8-7*z := by linarith
  have h₃ : 0 < 52-49*z := by linarith
  have he : 1 + z/(1-z) + 3/7*(z/(1-z))^2 - rat' z =
      z^2*(52-49*z)/(7*(1-z)^2*(8-7*z)^2) := by
    unfold rat'
    generalize he' : 8-7*z = c at h₂ ⊢
    field_simp [h₁.ne',h₂.ne']
    rw [← he']
    ring
  exact sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ z^2*(52-49*z)/(7*(1-z)^2*(8-7*z)^2)))

def scaledInv (q s : ℝ) := theta q * invLobe q s / 2

theorem scaledInv_lt (hq : q ∈ Ioo (0:ℝ) (1/2)) (s : ℝ) : scaledInv q s < 1 := by
  have hr := invLobe_range hq s
  have hP := profile_pos hq hr
  have hpow := (LobeFamily.fourshape hq).2.1 _ (Ico_subset_Icc_self hr)
  by_contra! h
  unfold scaledInv at h
  rw [max_eq_left (by linarith : 1 - theta q * invLobe q s / 2 ≤ 0),
    Real.zero_rpow (one_div_pos.mpr (theta_range hq).1).ne'] at hpow
  exact hP.not_ge hpow

private theorem rat_speed (hq : q ∈ Ioo (0:ℝ) (1/2)) (s : ℝ) :
    rat' (scaledInv q s) * speed q s ≤ 2 := by
  have h := invLobe_range hq s
  have hh := hazard_refined hq h
  have hg := scaledInv_lt hq s
  unfold scaledInv at hg
  have he : scaledInv q s / (1 - scaledInv q s) =
      theta q * (invLobe q s / (2-theta q * invLobe q s)) := by
    have h₁ : 0 < 1 - theta q * invLobe q s / 2 := by linarith
    unfold scaledInv
    field_simp
  have h₁ := rat_bound (scaledInv_lt hq s)
  rw [he] at h₁
  rw [speed, ← div_eq_mul_inv, div_le_iff₀ (hazard_pos hq h)]
  exact h₁.trans hh

private theorem rat_estimate (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : 0 < s) :
    rat (scaledInv q s) ≤ theta q*s := by
  let F := fun t => theta q*t - rat (scaledInv q t)
  have ha : MonotoneOn F (Ici 0) := by
    have h₁ := invLobe_cont hq
    have h₂ : Continuous (scaledInv q) := by unfold scaledInv; fun_prop
    have h₃ : Continuous (fun t => rat (scaledInv q t)) :=
      h₂.add (((continuous_const.mul (h₂.pow 2))).div
        (continuous_const.sub (continuous_const.mul h₂))
        (fun t => by have := scaledInv_lt hq t; linarith))
    have hc : Continuous F := (continuous_const.mul continuous_id').sub h₃
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ)) hc.continuousOn
      (f' := fun t => theta q - theta q / 2 * (rat' (scaledInv q t) * speed q t)) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      have hd := ((invLobe_deriv hq (show 0 < t from ht)).const_mul (theta q)).div_const 2
      apply HasDerivAt.hasDerivWithinAt
      convert ((hasDerivAt_id' t).const_mul (theta q)).sub
        ((rat_diff (scaledInv_lt hq t)).comp t hd) using 1
      ring
    · intro t _
      linarith only [mul_le_mul_of_nonneg_left (rat_speed hq t) (theta_range hq).1.le]
  have h := ha left_mem_Ici (mem_Ici.mpr hs.le) hs.le
  have hz : F 0 = 0 := by simp [F,scaledInv,rat,invLobe_zero hq]
  rw [hz] at h
  exact sub_nonneg.mp h

private theorem cubic_algebra (hx : 0 < x) (hz₀ : 0 < z) (hz : z < 1) (h : rat z ≤ x) :
    √(z/x) ≤ 1 - x/4 + 3*x^3/64 := by
  let u := √(z/x)
  have hu₀ : 0 < u := sqrt_pos.mpr (div_pos hz₀ hx)
  have hux : u^2*x = z := by
    unfold u
    rw [Real.sq_sqrt (div_pos hz₀ hx).le, div_mul_cancel₀ _ hx.ne']
  have hz' : 0 < 8-7*z := by linarith
  have hxz : z ≤ x := (le_add_of_nonneg_right
    (div_nonneg (show 0 ≤ 4*z^2 by positivity) hz'.le)).trans h
  have hu₁ : u^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ hx
    rw [one_mul,hux]
    exact hxz
  have hu : u ≤ 1 := by nlinarith
  unfold rat at h
  have hh : 4*z^2 / (8-7*z) ≤ x-z := by linarith only [h]
  rw [div_le_iff₀ hz', ← hux] at hh
  have hfrac : x * (u^2*(7-3*u^2)/(2*(1+u))) ≤ 4*(1-u) := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 2*(1+u))]
    apply le_of_mul_le_mul_right _ hx
    linarith only [hh]
  have hdec : u^2*(7-3*u^2)/(2*(1+u)) =
      1-3*(1-u)^2+(1-u)^2*(4-3*u^2)/(2*(1+u)) := by
    field_simp
    ring
  rw [hdec] at hfrac
  have hrem := div_nonneg (mul_nonneg (sq_nonneg (1-u))
    (by linarith : 0 ≤ 4-3*u^2)) (by positivity : 0 ≤ 2*(1+u))
  have h₁ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrem) hx.le).trans hfrac
  change u ≤ _
  rcases le_total (1-u) (x/4) with h₂ | h₂
  · have h₃ := pow_le_pow_left₀ (sub_nonneg.mpr hu) h₂ 2
    linarith only [h₁,mul_le_mul_of_nonneg_left h₃ hx.le]
  linarith [pow_nonneg hx.le 3]

theorem inverse_lobe_cubic (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : 0 < s) :
    √(invLobe q s/(2*s)) ≤ 1 - theta q*s/4 + 3*(theta q*s)^3/64 := by
  have ht := (theta_range hq).1
  have hz := invLobe_inside hq hs
  have h := cubic_algebra (mul_pos ht hs) (half_pos (mul_pos ht hz.1))
    (scaledInv_lt hq s) (rat_estimate hq hs)
  rw [show theta q * invLobe q s / 2 / (theta q*s) = invLobe q s/(2*s) by field_simp] at h
  exact h

theorem lens_cubic (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (ht : 0 < t) :
    lens q y t ≤ √2 * √t * (1 - theta q*(y*t)/4 + 3*(theta q*(y*t))^3/64) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (inverse_lobe_cubic hq (mul_pos hy ht))
    (by positivity : 0 ≤ √2 * √t))
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.sqrt_mul (by positivity),lens]
  apply le_of_eq
  congr 1
  field_simp

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.inverse_lobe_cubic
#print axioms Lp.Arc.Fourier.lens_cubic

/-! # Evaluating the gamma moments of the layer bound -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail

variable {q y : ℝ}

def gammaMonomial (n : ℕ) (t : ℝ) := exp (-t)*√t*t^n

private theorem gammaMonomial_eq (n : ℕ) :
    gammaMonomial n =ᵐ[volume.restrict (Ioi (0:ℝ))] Mixing.gammaWeight (3/2+n) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht₀ : 0 < t := ht
  rw [gammaMonomial,Mixing.gammaWeight,Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_natCast,
    ← Real.rpow_add ht₀,show 3/2+(n:ℝ)-1 = 1/2+n by ring]

theorem gammaMonomial_int (n : ℕ) :
    IntegrableOn (gammaMonomial n) (Ioi 0) :=
  (Mixing.gamma_int (by positivity : 0 < 3/2+(n:ℝ))).congr (gammaMonomial_eq n).symm

theorem gammaMonomial_value (n : ℕ) :
    (∫ t in Ioi (0:ℝ), gammaMonomial n t) = Gamma (3/2+n) := by
  rw [integral_congr_ae (gammaMonomial_eq n),Gamma_eq_integral (by positivity : 0 < 3/2+(n:ℝ))]
  rfl

theorem gammaMonomial_zero :
    (∫ t in Ioi (0:ℝ), gammaMonomial 0 t) = √π/2 := by
  rw [gammaMonomial_value,Nat.cast_zero,add_zero,show (3:ℝ)/2 = 1/2 + 1 by norm_num,
    Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),Gamma_one_half_eq]
  ring

theorem gammaMonomial_succ (n : ℕ) :
    (∫ t in Ioi (0:ℝ), gammaMonomial (n+1) t) =
      (3/2+n)*(∫ t in Ioi (0:ℝ), gammaMonomial n t) := by
  rw [gammaMonomial_value,gammaMonomial_value,Nat.cast_succ,← add_assoc,
    Gamma_add_one (by positivity : 3/2+(n:ℝ) ≠ 0)]

def diagonalMain (q : ℝ) (n : ℕ) := 2/√π * comparison q (rho q) (1/(n:ℝ))

-- Expectation for Gamma(3/2,1), with density 2 exp(-t) √t / √π.
def gammaMean (f : ℝ → ℝ) : ℝ :=
  2/√π * (∫ t in Ioi (0:ℝ), gammaMonomial 0 t * f t)

theorem gamma_moments :
    gammaMean (fun _ => 1) = 1 ∧ gammaMean (fun t => t) = 3/2 ∧
    gammaMean (fun t => t^2) = 15/4 ∧ gammaMean (fun t => t^3) = 105/8 := by
  have hm (n : ℕ) : gammaMean (fun t => t^n) =
      2/√π * (∫ t in Ioi (0:ℝ), gammaMonomial n t) := by
    simp [gammaMean,gammaMonomial]
  have hp := Real.pi_pos
  have h0 := hm 0
  have h1 := hm 1
  simp only [pow_zero] at h0
  simp only [pow_one] at h1
  rw [h0,h1,hm 2,hm 3,gammaMonomial_succ 2,gammaMonomial_succ 1,
    gammaMonomial_succ 0,gammaMonomial_zero]
  norm_num only [Nat.cast_ofNat,Nat.cast_zero]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> try ring

def lensRatio (q y t : ℝ) := √(invLobe q (y*t)/(2*(y*t)))

theorem lens_gamma (hy : 0 < y) (ht : 0 < t) :
    exp (-t)*lens q y t = √2 * (gammaMonomial 0 t * lensRatio q y t) := by
  have h : lens q y t = √2 * √t * lensRatio q y t := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),lensRatio,← Real.sqrt_mul (by positivity),lens]
    congr 1
    field_simp
  rw [h,gammaMonomial]
  ring

theorem gamma_layer (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) :
    2/√π * comparison q (rho q) y = gammaMean (lensRatio q y) := by
  unfold gammaMean
  apply congrArg (2/√π * ·)
  apply mul_left_cancel₀ (by positivity : (√2:ℝ) ≠ 0)
  rw [comparison_layer hq hy, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact lens_gamma hy ht

theorem comparison_upper (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) :
    Lp.Appendix.A (theta q)*y - 315*(theta q)^3*y^3/512 ≤
      1 - 2/√π * comparison q (rho q) y := by
  let a := theta q * y/4
  let b := 3*(theta q*y)^3/64
  let f := fun t => gammaMonomial 0 t - a*gammaMonomial 1 t + b*gammaMonomial 3 t
  have h₀ := gammaMonomial_int 0
  have h₁ := (gammaMonomial_int 1).const_mul a
  have h₃ := (gammaMonomial_int 3).const_mul b
  have hg : IntegrableOn (fun t => gammaMonomial 0 t * lensRatio q y t) (Ioi 0) := by
    refine ((lens_int hq hy).div_const (√2)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change exp (-t)*lens q y t / √2 = _
    rw [lens_gamma hy ht,mul_div_cancel_left₀ _ (by positivity : (√2:ℝ) ≠ 0)]
  have h : (∫ t in Ioi (0:ℝ), gammaMonomial 0 t * lensRatio q y t) ≤
      ∫ t in Ioi (0:ℝ), f t := by
    refine integral_mono_ae hg ((h₀.sub h₁).add h₃) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change gammaMonomial 0 t * lensRatio q y t ≤ f t
    have ht' : 0 < t := ht
    refine (mul_le_mul_of_nonneg_left (inverse_lobe_cubic hq (mul_pos hy ht'))
        (show 0 ≤ gammaMonomial 0 t by unfold gammaMonomial; positivity)).trans_eq ?_
    unfold f gammaMonomial a b
    ring
  have hi := integral_add (h₀.sub h₁) h₃
  simp only [Pi.sub_apply] at hi
  unfold f at h
  rw [hi,integral_sub h₀ h₁,integral_const_mul,integral_const_mul] at h
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ 2/√π by positivity)
  rw [gamma_layer hq hy]
  unfold gammaMean Lp.Appendix.A
  unfold a b at he
  obtain ⟨h0,h1,_,h3⟩ := gamma_moments
  unfold gammaMean at h0 h1 h3
  simp only [mul_one] at h0
  simp_rw [show ∀ t : ℝ, gammaMonomial 0 t * t = gammaMonomial 1 t by
    intro t; simp [gammaMonomial]] at h1
  simp_rw [show ∀ t : ℝ, gammaMonomial 0 t * t^3 = gammaMonomial 3 t by
    intro t; simp [gammaMonomial]] at h3
  linarith only [he,h0,congrArg (theta q*y * ·) h1,congrArg ((theta q*y)^3 * ·) h3]

theorem mainpart_lower (hq : q ∈ Ioo (0:ℝ) (1/2)) {n : ℕ} (hn : 3 ≤ n) :
    Lp.Appendix.A (theta q)/(n:ℝ) - 315*(theta q)^3/(512*(n:ℝ)^3) ≤ 1-diagonalMain q n := by
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine le_trans (le_of_eq ?_) (comparison_upper hq (one_div_pos.mpr hn₀))
  ring

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.comparison_upper
#print axioms Lp.Arc.Fourier.mainpart_lower

