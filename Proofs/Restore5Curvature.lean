import ThreeDerivative
import SpatialDensity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Section 6, lines 1590–1601. Differentiate the convolution twice,
then integrate by parts at zero to obtain the density energy. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap.Manuscript
open Curv PairOverlap

variable {p q t : ℝ}

def e (p y : ℝ) := Real.exp (-|y|^p)
def e₁ (p y : ℝ) := -D p y * e p y

theorem e_deriv (hp : 2 < p) (y : ℝ) : HasDerivAt (e p) (e₁ p y) y := by
  convert (pow_deriv hp y).neg.exp using 1
  simp only [e₁,e,Pi.neg_apply]
  ring

theorem e_int (hp : 2 < p) : Integrable (e p) := by
  have hi := base_integrable (reciprocal hp).1
  simpa only [e,one_div_one_div] using hi

theorem e₁_bound (hp : 2 < p) (y : ℝ) : ‖e₁ p y‖ ≤ p := by
  rw [e₁,e,norm_mul,norm_neg,Real.norm_eq_abs,Real.norm_of_nonneg (exp_pos _).le]
  apply le_trans (mul_le_mul_of_nonneg_right (D_exp_bound hp y) (exp_pos _).le)
  rw [mul_assoc,← exp_add,add_neg_cancel,Real.exp_zero,mul_one]

theorem e_bound (p y : ℝ) : ‖e p y‖ ≤ 1 := by
  rw [e,Real.norm_of_nonneg (exp_pos _).le,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg _) _)

theorem e₁_odd (p y : ℝ) : e₁ p (-y) = - e₁ p y := by
  simp only [e₁,D,e,abs_neg]
  ring

theorem e₁_scaled (hp : 2 < p) (y : ℝ) : e₁ p y = -(2*J p)*Layers.d p 1 y := by
  have hp₀ : 0 < p := by linarith
  have hj : 0 < J p := Real.Gamma_pos_of_pos (by positivity)
  unfold e₁ e Layers.d Layers.c
  simp only [div_one,one_pow]
  field_simp

theorem e₁_int (hp : 2 < p) : Integrable (e₁ p) := by
  rw [show e₁ p = fun y => -(2*J p)*Layers.d p 1 y from funext (e₁_scaled hp)]
  exact (Layers.d_int hp one_pos).const_mul _

def e₂ (p y : ℝ) := ((D p y)^2-DD p y) * e p y

theorem e₁_deriv (hp : 2 < p) (y : ℝ) : HasDerivAt (e₁ p) (e₂ p y) y := by
  convert (Curv.D_deriv hp y).neg.mul (e_deriv hp y) using 1
  simp only [e₂,e₁,Pi.neg_apply]
  ring

theorem e₂_bound (hp : 2 < p) (y : ℝ) : ‖e₂ p y‖ ≤ 5*p^2 := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p-1 := by linarith
  let r := |y|^p
  have hr : 0 ≤ r := by unfold r; positivity
  have hD : |D p y| ≤ p*(2*exp (r/2)) := by
    rw [D, abs_mul, abs_mul, abs_of_pos hp₀, abs_of_nonneg (by positivity : 0 ≤ |y|^(p-2)),
      mul_assoc, mul_comm |y|, ← Real.rpow_add_one' (abs_nonneg _) (by linarith : p-2+1 ≠ 0)]
    apply mul_le_mul_of_nonneg_left _ hp₀.le
    rcases le_total |y| 1 with h|h
    · apply (Real.rpow_le_one (abs_nonneg _) h (by linarith : 0 ≤ p-2+1)).trans
      linarith [Real.add_one_le_exp (r/2)]
    apply (Real.rpow_le_rpow_of_exponent_le h (show p-2+1 ≤ p by linarith)).trans
    change r ≤ _
    linarith [Real.add_one_le_exp (r/2)]
  have hDD : |DD p y| ≤ p^2*exp r := by
    rw [DD,abs_of_nonneg (by positivity : 0 ≤ p*(p-1)*|y|^(p-2))]
    refine mul_le_mul (by nlinarith : p*(p-1) ≤ p^2) ?_ (by positivity) (sq_nonneg _)
    rcases le_total |y| 1 with h|h
    · exact (Real.rpow_le_one (abs_nonneg _) h (by linarith)).trans (Real.one_le_exp hr)
    apply (Real.rpow_le_rpow_of_exponent_le h (show p-2 ≤ p by linarith)).trans
    change r ≤ _
    linarith [Real.add_one_le_exp r]
  have hb := (abs_sub ((D p y)^2) (DD p y)).trans
    (add_le_add (show |(D p y)^2| ≤ (p*(2*exp (r/2)))^2 by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hD 2) hDD)
  rw [e₂,norm_mul,Real.norm_eq_abs,e,Real.norm_of_nonneg (exp_pos _).le]
  apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
  change _ * exp (-r) ≤ _
  rw [mul_pow,mul_pow,show exp (r / 2)^2 = exp r by
    rw [sq,← exp_add,add_halves]]
  have hex : exp r * exp (-r) = 1 := by rw [← exp_add,add_neg_cancel,Real.exp_zero]
  exact le_of_eq (by linear_combination 5*p^2 * hex)

theorem h_prime (hp : 2 < p) (x : ℝ) :
    deriv (h p) x = ∫ y, e p y * e₁ p (x-y) := by
  rw [h_pair,(pair_deriv_raw (reciprocal hp) x).2.deriv]
  apply integral_congr_ae
  filter_upwards with y
  simp only [kernel₁,PairOverlap.kernel,energy,one_div_one_div,e₁,e,neg_add,Real.exp_add]
  ring

theorem h_second (hp : 2 < p) (x : ℝ) :
    HasDerivAt (deriv (h p)) (∫ y, e p y * e₂ p (x-y)) x ∧
    ‖deriv (deriv (h p)) x‖ ≤ (∫ y, ‖e p y‖)*(5*p^2) := by
  have he : Continuous (e p) := continuous_iff_continuousAt.mpr fun y => (e_deriv hp y).continuousAt
  have hm : Continuous (e₁ p) := continuous_iff_continuousAt.mpr fun y => (e₁_deriv hp y).continuousAt
  have hm₂ : Measurable (e₂ p) := by unfold e₂ DD D; fun_prop
  have hi : Integrable (fun y => e p y * e₁ p (x-y)) := by
    apply ((e_int hp).norm.mul_const p).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (e₁_bound hp _) (norm_nonneg _)
  have hb (x y : ℝ) : ‖e p y * e₂ p (x-y)‖ ≤ ‖e p y‖ * (5*p^2) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (e₂_bound hp _) (norm_nonneg _)
  have hd (y u : ℝ) : HasDerivAt (fun t => e p y * e₁ p (t-y)) (e p y * e₂ p (u-y)) u := by
    simpa using ((e₁_deriv hp (u-y)).comp u ((hasDerivAt_id' u).sub_const y)).const_mul (e p y)
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t y => e p y * e₁ p (t-y)) (F' := fun t y => e p y * e₂ p (t-y))
    (show (0:ℝ) < 1 by norm_num)
    (Eventually.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop)) hi
    (Measurable.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun y u _ => hb u y) ((e_int hp).norm.mul_const (5*p^2))
    (Eventually.of_forall fun y u _ => hd y u)
  have ht : HasDerivAt (deriv (h p)) (∫ y, e p y * e₂ p (x-y)) x := by
    rw [funext (h_prime hp)]
    exact hdom.2
  refine ⟨ht,?_⟩
  rw [ht.deriv,← integral_mul_const]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hdom.1.norm
    ((e_int hp).norm.mul_const (5*p^2)) (hb x))

theorem h_second_zero (hp : 2 < p) :
    deriv (deriv (h p)) 0 = -(2*J p)^2 * ∫ y, (deriv (Layers.f p 1) y)^2 := by
  have he : Continuous (e p) := continuous_iff_continuousAt.mpr fun y => (e_deriv hp y).continuousAt
  have hm : Continuous (e₁ p) := continuous_iff_continuousAt.mpr fun y => (e₁_deriv hp y).continuousAt
  have hm₂ : Measurable (e₂ p) := by unfold e₂ DD D; fun_prop
  have hv (y : ℝ) : HasDerivAt (fun y => e₁ p (0-y)) (-e₂ p (0-y)) y := by
    simpa [Function.comp_def] using (e₁_deriv hp (0-y)).comp y ((hasDerivAt_id' y).const_sub (0:ℝ))
  have hk : Integrable (fun y => e p y * -e₂ p (0-y)) := by
    apply ((e_int hp).norm.mul_const (5*p^2)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    filter_upwards with y
    rw [norm_mul,norm_neg]
    exact mul_le_mul_of_nonneg_left (e₂_bound hp _) (norm_nonneg _)
  have hi : Integrable (fun y => e₁ p y * e₁ p (0-y)) := by
    apply ((e₁_int hp).norm.mul_const p).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (e₁_bound hp _) (norm_nonneg _)
  have hc : Integrable (fun y => e p y * e₁ p (0-y)) := by
    apply ((e_int hp).norm.mul_const p).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (e₁_bound hp _) (norm_nonneg _)
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable (e_deriv hp) hv hk hi hc
  simp only [mul_neg,integral_neg,neg_inj] at hparts
  rw [(h_second hp 0).1.deriv,hparts,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [zero_sub,e₁_odd,e₁_scaled hp,(Layers.f_deriv hp 1 y).deriv]
  ring

theorem h_zero_f (hp : 2 < p) :
    h p 0 = (2*J p)^2 * ∫ y, (Layers.f p 1 y)^2 := by
  have hp₀ : 0 < p := by linarith
  have hj : 0 < J p := Real.Gamma_pos_of_pos (by positivity)
  rw [h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [zero_sub,abs_neg,Layers.f,Layers.c,div_one]
  field_simp

theorem h_first_zero (hp : 2 < p) : deriv (h p) 0 = 0 := by
  have hq := (reciprocal hp).1
  obtain ⟨ha,hb,_⟩ := lower hq (left_mem_Icc.mpr zero_le_one)
  have hz := (minus_incr hq).injOn ha (left_mem_Icc.mpr zero_le_one) (hb.trans (minus_zero _).symm)
  simp only [h_deriv_layers hp le_rfl,zero_div,hz,mul_zero,integral_zero,neg_zero]

theorem h_gamma (hp : 2 < p) :
    -(2*J p)^2 * (∫ x, (deriv (Layers.f p 1) x)^2) =
      -(2*p^2)*(∫ z, wt p 2 (2*p-2) z ∂posVol) := by
  have he (x : ℝ) : e₁ p x * e₁ p (0-x) = -p^2*wt p 2 (2*p-2) |x| := by
    have hu : x^2*(|x|^(p-2))^2 = |x|^(2*p-2) := by
      rw [← sq_abs x,← Real.rpow_two,← Real.rpow_two,
        ← Real.rpow_mul (abs_nonneg x),← Real.rpow_add' (abs_nonneg x)
          (by linarith : 2+(p-2)*2 ≠ 0),show (2+(p-2)*2) = 2*p-2 by ring]
    have hv : (exp (-|x|^p))^2 = exp (-2*|x|^p) := by
      rw [sq,← Real.exp_add]; congr 1; ring
    rw [zero_sub,e₁_odd,mul_neg,← sq,e₁,e,D,wt,mul_pow,neg_sq,mul_pow,mul_pow,hv,← hu]
    ring
  have hk (x : ℝ) : -(2*J p)^2 * (deriv (Layers.f p 1) x)^2 = -p^2*wt p 2 (2*p-2) |x| := by
    rw [← he x,zero_sub,e₁_odd,e₁_scaled hp,(Layers.f_deriv hp 1 x).deriv]
    ring
  rw [← integral_const_mul,
    show (fun x : ℝ => -(2*J p)^2 * (deriv (Layers.f p 1) x)^2) =
      (fun x : ℝ => -p^2 * wt p 2 (2*p-2) |x|) from funext hk,
    integral_const_mul,integral_comp_abs (f := wt p 2 (2*p-2)),posVol]
  ring

/-- Scale the numerator and denominator of the energy quotient together,
before evaluating either integral by the gamma formula. -/
theorem energy_scale (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    2*(sigma q)^2 * (-(2*J (1/q))^2 * (∫ y, (deriv (Layers.f (1/q) 1) y)^2)) / h (1/q) 0 =
    -(2*(sigma q)^2 * (∫ y, (deriv (Layers.f (1/q) 1) y)^2) /
       ∫ y, (Layers.f (1/q) 1 y)^2) := by
  have hp := q_domain hq
  have hp₀ : 0 < 1/q := by linarith
  have hj : 0 < J (1/q) := Real.Gamma_pos_of_pos (by positivity)
  rw [h_zero_f hp]
  rw [neg_mul,mul_neg,neg_div,mul_left_comm (2 * sigma q ^ 2),
    mul_div_mul_left _ _ (by positivity)]

theorem energy_identity (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    2*(sigma q)^2 * deriv (deriv (h (1/q))) 0 / h (1/q) 0 =
    -(2*(sigma q)^2 * (∫ y, (deriv (Layers.f (1/q) 1) y)^2) /
       ∫ y, (Layers.f (1/q) 1 y)^2) := by
  rw [h_second_zero (q_domain hq),energy_scale hq]

theorem gamma_evaluation (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    -(2*(sigma q)^2 * (∫ y, (deriv (Layers.f (1/q) 1) y)^2) /
       ∫ y, (Layers.f (1/q) 1 y)^2) = -lambdaZero q := by
  have hp := q_domain hq
  have hq₀ := hq.1
  have hp₀ : 0 < 1/q := by positivity
  have hg := Gamma_pos_of_pos hq₀
  have hg' := Gamma_pos_of_pos (show 0 < 3*q by positivity)
  have he : (2*(1/q)-2+1)/(1/q) = 2-q := by field_simp; ring
  have hpow : (2:ℝ)^(-(2-q)) = (2:ℝ)^(-(1-2*q))*(2:ℝ)^(1-q)/4 := by
    rw [← Real.rpow_add two_pos,eq_div_iff (by norm_num : (4:ℝ) ≠ 0),
      show (4:ℝ) = (2:ℝ)^(2:ℝ) by norm_num,← Real.rpow_add two_pos]
    congr 1
    ring
  rw [← energy_scale hq,h_gamma hp,wt_integral hp₀ two_pos (by linarith : -1 < 2*(1/q)-2),h_zero hp₀,
    sigma,Real.sq_sqrt (by positivity),b,J,one_div_one_div,neg_div,he,hpow,lambdaZero,
    show 1+q = q+1 by ring,Gamma_add_one hq₀.ne']
  field_simp
  norm_num

theorem lambda_density (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    lambdaZero q = 2*(sigma q)^2 * (∫ y, (deriv (Layers.f (1/q) 1) y)^2) /
      ∫ y, (Layers.f (1/q) 1 y)^2 := by
  exact neg_injective (gamma_evaluation hq).symm

theorem lambda_h (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    2*(sigma q)^2 * deriv (deriv (h (1/q))) 0 / h (1/q) 0 = -lambdaZero q := by
  rw [energy_identity hq,lambda_density hq]

end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.h_second_zero
#print axioms Lp.Overlap.Manuscript.lambda_density
