import KDLayer
import Mathlib.Analysis.Convolution

noncomputable section
open Set MeasureTheory Real Filter
namespace Lp.Triple
open Layers
variable {p α β γ : ℝ}

def three (p α β γ t : ℝ) := ∫ x, f p α (t-x) * two p β γ x
def velocity (p α β γ t : ℝ) :=
  ∫ a, two p β γ (t+a) - two p β γ (t-a) ∂Width.law p α

theorem two_int (hp : 2 < p) (hb : 0 < β) (hc : 0 < γ) :
    Integrable (two p β γ) :=
  ((f_int hp hb).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (f_int hp hc)).integral_prod_left

theorem three_raw (hp : 2 < p) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ) (t : ℝ) :
    Integrable (fun x => -d p α (t-x) * two p β γ x) ∧
    HasDerivAt (three p α β γ) (∫ x, -d p α (t-x) * two p β γ x) t := by
  have hf := f_cont hp α
  have hd := d_cont hp α
  have h₂ := two_cont hp hb hc
  have hi := two_int hp hb hc
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => f p α (t-x) * two p β γ x)
    (F' := fun t x => -d p α (t-x) * two p β γ x) one_pos
    (Eventually.of_forall fun t => by fun_prop) ?_ (by fun_prop)
    ?_ (hi.norm.const_mul (Layers.c p / α^2 * p)) ?_
  · apply (hi.norm.const_mul (Layers.c p / α)).mono' (by fun_prop)
    filter_upwards with x
    rw [norm_mul,Real.norm_of_nonneg (f_pos hp ha _).le]
    exact mul_le_mul_of_nonneg_right (f_le hp ha _) (norm_nonneg _)
  · refine Eventually.of_forall fun x r _ => ?_
    rw [norm_mul,norm_neg, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (d_bound hp _ _) (norm_nonneg _)
  · refine Eventually.of_forall fun x r _ => ?_
    simpa only [Function.comp_def,mul_one] using
      (((f_deriv hp α (r-x)).comp r ((hasDerivAt_id' r).sub_const x)).mul_const (two p β γ x))

theorem velocity_eq (hp : 2 < p) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ) (t : ℝ) :
    Integrable (fun a => two p β γ (t+a) - two p β γ (t-a)) (Width.law p α) ∧
    HasDerivAt (three p α β γ) (velocity p α β γ t) t := by
  obtain ⟨hi,hd⟩ := three_raw hp ha hb hc t
  let F x := -d p α x * two p β γ (t-x)
  have he : (fun x => -d p α (t-(t-x)) * two p β γ (t-x)) = F := by
    ext x
    simp [F]
  have hi' := hi.comp_sub_left t
  rw [he] at hi'
  have hl : Integrable (fun x => F (-x)) := hi'.comp_neg
  have hr := hl.integrableOn (s := Ioi 0)
  have hs := hi'.integrableOn (s := Ioi 0)
  have hf : (fun a => d p α a * (two p β γ (t+a) - two p β γ (t-a))) =
      fun a => F (-a) + F a := by
    ext a
    simp [F,d_odd,mul_add,sub_eq_add_neg]
  constructor
  · rw [width_int_iff hp ha,hf]
    exact hr.add hs
  · rw [← integral_sub_left_eq_self _ volume t,he] at hd
    rw [velocity,width_integral hp ha,hf,integral_add hr hs,
      integral_comp_neg_Ioi,neg_zero,intervalIntegral.integral_Iic_add_Ioi hi'.integrableOn hs]
    exact hd

end Lp.Triple
end
#print axioms Lp.Triple.velocity_eq
