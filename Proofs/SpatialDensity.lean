import GeneratedRay
import PairOverlap
import OverlapIntegrals

/-!
## The scaled one-dimensional density and its width law

The positive half of the negative spatial derivative is exactly the
density of half-widths used by the transfer argument. The characteristic
scale a is independent of the curvature parameter p.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Lp.Layers
variable {p a x : ℝ}


def d (p a x : ℝ) := c p / a^2 * Curv.D p (x/a) * exp (-|x/a|^p)

theorem c_pos (hp : 2 < p) : 0 < c p := by
  have hp₀ : 0 < p := by linarith
  have hj : 0 < Overlap.J p := Real.Gamma_pos_of_pos (by positivity)
  unfold c
  positivity

theorem f_pos (hp : 2 < p) (ha : 0 < a) (x : ℝ) : 0 < f p a x :=
  mul_pos (div_pos (c_pos hp) ha) (Real.exp_pos _)

theorem f_even (p a x : ℝ) : f p a (-x) = f p a x := by
  simp [f, neg_div]

theorem d_odd (p a x : ℝ) : d p a (-x) = -d p a x := by
  simp [d, Curv.D, neg_div]

theorem f_le (hp : 2 < p) (ha : 0 < a) (x : ℝ) : f p a x ≤ c p / a :=
  mul_le_of_le_one_right (div_pos (c_pos hp) ha).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

theorem f_deriv (hp : 2 < p) (a x : ℝ) :
    HasDerivAt (f p a) (-d p a x) x := by
  have hd := ((Curv.pow_deriv hp (x/a)).comp x ((hasDerivAt_id' x).div_const a)).neg.exp
  convert hd.const_mul (c p / a) using 1
  simp only [Pi.neg_apply, Function.comp_apply, d]
  ring

theorem f_cont (hp : 2 < p) (a : ℝ) : Continuous (f p a) :=
  continuous_iff_continuousAt.mpr fun x => (f_deriv hp a x).continuousAt

theorem d_cont (hp : 2 < p) (a : ℝ) : Continuous (d p a) := by
  have hd : Continuous (Curv.D p) :=
    continuous_iff_continuousAt.mpr fun x => (Curv.D_deriv hp x).continuousAt
  have hr := Real.continuous_rpow_const (by linarith : 0 ≤ p)
  exact (continuous_const.mul (hd.comp (continuous_id.div_const a))).mul
    (hr.comp (continuous_id.div_const a).abs).neg.rexp

theorem d_meas (p : ℝ) : Measurable (Function.uncurry (d p)) := by
  unfold Function.uncurry d Curv.D
  fun_prop

theorem d_bound (hp : 2 < p) (a x : ℝ) : |d p a x| ≤ c p / a^2 * p := by
  have hc := c_pos hp
  rw [d, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c p / a^2),
    abs_of_pos (Real.exp_pos _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right
    (PairOverlap.D_exp_bound hp (x/a)) (Real.exp_pos _).le)
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem d_power (hp : 2 < p) (ha : 0 < a) (hx : 0 < x) :
    d p a x = p * c p * a^(-(p+1)) * x^(p-1) * exp (-(a^(-p))*x^p) := by
  rw [d, Curv.D, abs_of_pos (div_pos hx ha), Real.div_rpow hx.le ha.le,
    Real.div_rpow hx.le ha.le, Real.rpow_neg ha.le, Real.rpow_add ha,
    Real.rpow_one, Real.rpow_sub hx, Real.rpow_sub ha, Real.rpow_two,
    Real.rpow_two, Real.rpow_sub hx, Real.rpow_one, Real.rpow_neg ha.le,
    show -(a^p)⁻¹ * x^p = -(x^p / a^p) by ring]
  field_simp

theorem d_width (hp : 2 < p) (ha : 0 < a) (hx : 0 < x) :
    d p a x = Width.rho p a x := by
  rw [d_power hp ha hx, Width.rho, c, Overlap.J, div_eq_mul_inv p]

theorem d_abs (hp : 2 < p) (ha : 0 < a) (x : ℝ) :
    |d p a x| = d p a |x| := by
  have hn (r : ℝ) (hr : 0 ≤ r) : 0 ≤ d p a r := by
    have hc := c_pos hp
    have hp₀ : 0 < p := by linarith
    unfold d Curv.D
    positivity
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h, abs_of_nonneg (hn x h)]
  rw [abs_of_nonpos h, ← abs_neg (d p a x), ← d_odd,
    abs_of_nonneg (hn (-x) (neg_nonneg.mpr h))]

theorem f_one_int (hp : 2 < p) : Integrable (f p 1) := by
  have hi := PairOverlap.base_integrable (Overlap.reciprocal hp).1
  simp only [one_div_one_div] at hi
  unfold f
  simp only [div_one]
  exact hi.const_mul _

theorem f_int (hp : 2 < p) (ha : 0 < a) : Integrable (f p a) := by
  have h : f p a = fun x => a⁻¹ * f p 1 (x * a⁻¹) := by
    ext1 x
    rw [f, f, div_one, div_one, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [h]
  exact ((f_one_int hp).comp_mul_right' (inv_ne_zero ha.ne')).const_mul _

theorem d_int (hp : 2 < p) (ha : 0 < a) : Integrable (d p a) := by
  have hp₀ : 0 < p := by linarith
  have hD : Integrable (d p a) Curv.posVol := by
    have hw := Curv.wt_int hp₀ (Real.rpow_pos_of_pos ha (-p))
      (by linarith : -1 < p-1)
    apply (hw.const_mul (p*c p*a^(-(p+1)))).congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    rw [d_power hp ha hx, Curv.wt]
    ring
  refine (Diagonal.integrate_abs hD).mono' (d_cont hp a).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => le_of_eq (by rw [Real.norm_eq_abs, d_abs hp ha])

theorem f_mass (hp : 2 < p) : (∫ x, f p 1 x) = 1 := by
  have hp₀ : 0 < p := by linarith
  have hj := Gamma_pos_of_pos (by positivity : 0 < 1+1/p)
  unfold f c Overlap.J
  simp only [div_one]
  rw [integral_const_mul, integral_comp_abs (f := fun x => exp (-x^p)), integral_exp_neg_rpow hp₀,
    add_comm (1/p) 1, inv_mul_cancel₀ (by positivity)]

end Lp.Layers
end
