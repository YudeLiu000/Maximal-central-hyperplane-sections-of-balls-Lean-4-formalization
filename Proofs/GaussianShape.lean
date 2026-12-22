import ShapeBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! A normalized approximate identity consisting of smooth radial
marginals with exponent two. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
open Width

def bell (x : ℝ) := exp (-(1:ℝ) * x^2) / √Real.pi
def mollifier (t x : ℝ) := bell (x/t) / t

theorem bell_pos (x : ℝ) : 0 < bell x := by unfold bell; positivity
theorem bell_int : Integrable bell := (integrable_exp_neg_mul_sq one_pos).div_const _
theorem bell_total : (∫ x, bell x) = 1 := by
  unfold bell
  rw [integral_div,integral_gaussian,div_one,div_self (by positivity)]

theorem quadratic_tail {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Width.tail 2 a x = (2*a)⁻¹ * exp (-a*x^2) := by
  let G := fun r : ℝ => -(2*a)⁻¹ * exp (-a*r^2)
  have hd (r : ℝ) : HasDerivAt G (integrand 2 a r) r := by
    convert ((((hasDerivAt_id' r).pow 2).const_mul (-a)).exp.const_mul (-(2*a)⁻¹)) using 1
    unfold integrand decay
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hd' := fun r (_ : r ∈ Ioi |x|) => hd r
  have hi := (integrable_radial ha (le_refl 2)).mono_set (Ioi_subset_Ioi (abs_nonneg x))
  have hg : IntegrableOn G (Ioi |x|) := ((integrable_exp_neg_mul_sq ha).const_mul _).integrableOn
  have hz := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd' hi hg
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    (hd |x|).continuousAt.continuousWithinAt hd' hi hz
  unfold Width.tail
  rw [he]
  simp [G,sq_abs]

theorem gaussian_shape {t : ℝ} (ht : 0 < t) :
    mollifier t = radialMarginal t (2/(√Real.pi*t^3)) 2 := by
  funext x
  rw [mollifier,bell,marginal_eq,initialF,quadratic_tail (by positivity),
    show -(1:ℝ)*(x/t)^2 = -(t^2)⁻¹*x^2 by ring]
  have := Real.pi_pos
  field_simp

end Lp.Layers
end
