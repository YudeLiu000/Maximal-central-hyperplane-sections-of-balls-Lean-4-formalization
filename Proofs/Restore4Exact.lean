import Restore4Log

/-! Auxiliary endpoint normalizations and the fourth-root secant in §4.3. -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Arc.Fourier.TailFactor

variable {t x : ℝ}


def fourthRoot (x : ℝ) := (1-x)^(-(1:ℝ)/4)

theorem fourthRoot_deriv (hx : x < 1) :
    HasDerivAt fourthRoot ((1-x)^(-(5:ℝ)/4)/4) x := by
  apply (((hasDerivAt_id' x).const_sub 1).rpow_const (p := -(1:ℝ)/4)
    (Or.inl (sub_pos.mpr hx).ne')).congr_deriv
  rw [show -(1:ℝ)/4-1 = -5/4 by norm_num]
  ring

theorem fourthRoot_convex : StrictConvexOn ℝ (Iio 1) fourthRoot := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Iio _)
    (fun _ hx => (fourthRoot_deriv hx).continuousAt.continuousWithinAt)
  rw [interior_Iio]
  intro x hx y hy hxy
  rw [(fourthRoot_deriv hx).deriv,(fourthRoot_deriv hy).deriv]
  exact div_lt_div_of_pos_right
    (Real.rpow_lt_rpow_of_neg (sub_pos.mpr hy) (by linarith) (by norm_num)) (by norm_num)

theorem fourthRoot_pow (hx : x < 1) : fourthRoot x ^ 4 * (1-x) = 1 := by
  have hp := sub_pos.mpr hx
  rw [fourthRoot,← Real.rpow_mul_natCast hp.le,
    show ((-(1:ℝ)/4)*(↑(4:ℕ):ℝ)) = -1 by norm_num,Real.rpow_neg_one,inv_mul_cancel₀ hp.ne']

theorem fourthRoot_quarter : fourthRoot (1/4) < 13/12 := by
  apply lt_of_pow_lt_pow_left₀ 4 (by norm_num)
  linarith [fourthRoot_pow (x := 1/4) (by norm_num)]

theorem fourthRoot_chord (hx : x ∈ Icc (0:ℝ) (1/4)) : fourthRoot x ≤ 1+x/3 := by
  have h := fourthRoot_convex.convexOn.2
    (show (0:ℝ) ∈ Iio 1 by norm_num) (show (1:ℝ)/4 ∈ Iio 1 by norm_num)
    (show 0 ≤ 1-4*x by linarith [hx.2]) (show 0 ≤ 4*x by linarith [hx.1]) (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,show 4*x*(1/4)=x by ring,
    show fourthRoot 0 = 1 by simp [fourthRoot]] at h
  linarith [mul_le_mul_of_nonneg_left fourthRoot_quarter.le hx.1]

theorem fourthRoot_secant (hx : x ∈ Icc (0:ℝ) (1/4)) :
    1 ≤ (1+x/3)^4 * (1-x) := by
  have hx' : x < 1 := by linarith [hx.2]
  have hp := sub_pos.mpr hx'
  have hf : 0 ≤ fourthRoot x := by unfold fourthRoot; positivity
  exact (fourthRoot_pow hx').symm.le.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hf (fourthRoot_chord hx) _) hp.le)

def d (s : ℝ) := (1 - s) / (1 + s)

theorem two_geom {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : 1 / 3 < s) :
    √(U 2 s) / √(√s) ≤ (1 + d s ^ 2 / 3) * √(U 2 1) := by
  have hs0 := hs.1
  have hd : d s ≤ 1 / 2 := by
    unfold d
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hp : 0 ≤ d s := div_nonneg (sub_nonneg.mpr hs.2.le) (by positivity)
  have hq : d s ^ 2 ≤ 1 / 4 := by nlinarith
  have h2 := fourthRoot_secant (x := d s ^ 2) ⟨sq_nonneg _,hq⟩
  have h3 : (√(U 2 s) / √(√s)) ^ 4 * (1 - d s ^ 2) = 4 := by
    have hu : U 2 s = 1 + s := by unfold U; push_cast; ring
    rw [hu, div_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt hs0.le]
    unfold d
    field_simp
    ring
  have h4 : √(U 2 1) ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by unfold U; positivity)]
    norm_num [U]
  by_contra! hlt
  have hpow := pow_lt_pow_left₀ hlt (by positivity) (by decide : 4 ≠ 0)
  rw [mul_pow, h4] at hpow
  have hl := mul_lt_mul_of_pos_right hpow (by linarith : 0 < 1 - d s ^ 2)
  linarith only [hl, h3, h2]

end Lp.Arc.Fourier.TailFactor
end

#print axioms Lp.Arc.Fourier.TailFactor.F_continuous
#print axioms Lp.Arc.Fourier.TailFactor.fourthRoot_secant

#print axioms Lp.Arc.Fourier.TailFactor.two_geom