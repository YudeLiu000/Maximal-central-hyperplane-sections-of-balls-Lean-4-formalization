import TripleWindow
import WidthLaw

noncomputable section
open Set Real MeasureTheory
namespace Lp.Triple
open Layers Curv
variable {p α β γ s : ℝ}

def sumDensity (p β γ s : ℝ) :=
  ∫ w in (0:ℝ)..s, d p β w * d p γ (s-w)

def ratioCoeff (p α β γ : ℝ) :=
  (p*c p*β^(-(p+1))) * (p*c p*γ^(-(p+1))) / (p*c p*α^(-(p+1)))

theorem d_positive (hp : 2 < p) (ha : 0 < α) (hs : 0 < s) : 0 < d p α s := by
  have h := c_pos hp
  have hp' : 0 < p := by linarith
  rw [d_power hp ha hs]
  positivity

theorem sum_density (hp : 2 < p) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ) (hs : 0 < s) :
    sumDensity p β γ s / d p α s =
      ratioCoeff p α β γ * ratio (weight p) (phase p α β γ) (s^p) := by
  let K w := d p β w * d p γ (s-w)
  have he : (∫ w in (0:ℝ)..s, K w) = ∫ u in (0:ℝ)..1, s*K (s*u) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left K hs.ne',
      mul_zero,mul_one,smul_eq_mul,mul_inv_cancel_left₀ hs.ne']
  rw [sumDensity,he,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ratio,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ← integral_div,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have h₁ := hu.1
  have h₂ := sub_pos.mpr hu.2
  dsimp only [K]
  rw [show s-s*u = s*(1-u) by ring,d_power hp ha hs,d_power hp hb (mul_pos hs h₁),
    d_power hp hc (mul_pos hs h₂),Real.mul_rpow hs.le h₁.le,Real.mul_rpow hs.le h₂.le,
    Real.mul_rpow hs.le h₁.le,Real.mul_rpow hs.le h₂.le,Real.rpow_sub hs,Real.rpow_one]
  unfold weight phase ratioCoeff
  rw [show -s^p * (β^(-p)*u^p + γ^(-p)*(1-u)^p - α^(-p)) =
    (-(β^(-p))*(s^p*u^p) + -(γ^(-p))*(s^p*(1-u)^p)) - (-(α^(-p))*s^p) by ring,
    Real.exp_sub,Real.exp_add]
  have h := c_pos hp
  have hp' : 0 < p := by linarith
  field_simp

theorem sum_strict (hp : 2 < p) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ)
    (ht : Triangle p α β γ) :
    StrictMonoOn (fun s => sumDensity p β γ s / d p α s) (Ioi 0) := by
  intro x hx y hy hxy
  have h := c_pos hp
  have hp' : 0 < p := by linarith
  dsimp only
  rw [sum_density hp ha hb hc hx,sum_density hp ha hb hc hy]
  exact mul_lt_mul_of_pos_left (triple_increasing hp ha hb hc ht hx hy hxy)
    (by unfold ratioCoeff; positivity)

end Lp.Triple
end
#print axioms Lp.Triple.sum_strict
