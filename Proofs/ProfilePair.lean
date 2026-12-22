import Magnitude
import ProfileStep

noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.PairOverlap
open Overlap Density Diagonal
variable {q : ℝ}

def slope (q s : ℝ) := exp (logNormal q)^2 * sigma q *
    (magnitude q (sigma q * s) / (sigma q * s))

theorem profile_pair (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    profile 1 q x = exp (logNormal q)^2 / sigma q * pair q (sigma q * x) := by
  have hs := Diagonal.sigma_pos hq.1
  rw [profile_succ 0 hq]
  simp_rw [profile_zero hq,product_pair hq.1]
  rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul, abs_of_pos (inv_pos.mpr hs),
    pair, div_eq_mul_inv, mul_assoc]

theorem profile_diff (hq : q ∈ Ioo (0:ℝ) (1/2)) (s : ℝ) :
    HasDerivAt (profile 1 q) (-(slope q |s| * s)) s := by
  have hs := Diagonal.sigma_pos hq.1
  by_cases h : s = 0
  · subst s
    obtain ⟨_,hd⟩ := pair_deriv_raw hq (sigma q * 0)
    have hd' := (hd.comp 0 ((hasDerivAt_id' (0:ℝ)).const_mul (sigma q))).const_mul
      (exp (logNormal q)^2/sigma q)
    let d := exp (logNormal q)^2/sigma q * ((∫ y, kernel₁ q (sigma q * 0) y) * (sigma q * 1))
    have he : HasDerivAt (profile 1 q) d 0 := by rw [funext (profile_pair hq)]; exact hd'
    have he' : HasDerivAt (profile 1 q) (-d) 0 := by
      have hn := (show HasDerivAt (profile 1 q) d (-(0:ℝ)) by simpa using he).comp (0:ℝ)
        (show HasDerivAt (fun x : ℝ => -x) (-1) 0 from (hasDerivAt_id' _).neg)
      simpa only [Function.comp_def,profile,neg_sq,mul_neg,mul_one] using hn
    have hzero : d = 0 := by linarith [he.unique he']
    rw [mul_zero,neg_zero]
    rw [hzero] at he
    exact he
  have hd' : HasDerivAt (fun x : ℝ => x^2) (2*s) s := by simpa using (hasDerivAt_id' s).pow 2
  have hd := (test_pair_diff hq (sq_pos_of_ne_zero h)).comp (h := fun x : ℝ => x^2) s hd'
  rw [Real.sqrt_sq_eq_abs] at hd
  rw [slope,magnitude_div q (mul_pos hs (abs_pos.mpr h))]
  convert hd using 1
  ring

end Lp.PairOverlap
end
