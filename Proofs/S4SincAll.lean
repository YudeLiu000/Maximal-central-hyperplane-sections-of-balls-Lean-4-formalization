import SpaceRadii
import Restore3Geometry
import ExactVariance
import FourthParameter
import WidthLaw
import RadialBeta
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

noncomputable section
open MeasureTheory Set Filter Real Topology

namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q p a x v : ℝ}


private theorem std_eq (q : ℝ) :
    standard q = Layers.f (1/q) (1 / sigma q) := standard_scale q

private theorem multiply_trig {f B : ℝ → ℝ} (hf : Integrable f)
    (hc : Continuous B) (hb : ∀ x, |B x| ≤ 1) :
    Integrable (f * B) := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (B x)]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb x)

private theorem chi_deriv_sin (hq : q ∈ Ioo (0 : ℝ) (1/2)) (t : ℝ) :
    HasDerivAt (chi q) (-(∫ x, x * standard q x * sin (t*x))) t := by
  have hd := standard_density hq.1
  have hi : Integrable (fun x => |x| * standard q x) := by
    rw [std_eq]
    exact first_int (q_domain hq) (one_div_pos.mpr (sigma_positive hq.1))
  have hf : Integrable (fun x => cos (t*x) * standard q x) := by
    simp_rw [mul_comm _ (standard q _)]
    exact multiply_trig hd.integrable (B := fun x => cos (t*x)) (by fun_prop)
      (fun _ => Real.abs_cos_le_one _)
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => cos (t*x) * standard q x)
    (F' := fun t x => -(x * standard q x * sin (t*x))) (x₀ := t) zero_lt_one
    (Eventually.of_forall fun w =>
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id')).mul hd.cont).aestronglyMeasurable)
    hf ?_ ?_ hi ?_).2
  · exact (((continuous_id'.mul hd.cont).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id'))).neg).aestronglyMeasurable
  · filter_upwards with x
    intro w _
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hd.pos x)]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hd.pos x).le)
      (Real.abs_sin_le_one _)
  · filter_upwards with x
    intro w _
    convert (((Real.hasDerivAt_cos _).comp w ((hasDerivAt_id' w).mul_const x)).mul_const
      (standard q x)) using 1
    ring

def profile (q x : ℝ) := chi q (√x)

def intensity (q : ℝ) := (1 / sigma q)^2 / (2 * Layers.coeff (1/q))

theorem intensity_pos (hq : q ∈ Ioo (0 : ℝ) (1/2)) : 0 < intensity q := by
  have ha := sigma_positive hq.1
  have hc := coeff_pos (q_domain hq)
  unfold intensity
  positivity

theorem profile_cont (hq : 0 < q) : Continuous (profile q) :=
  (standard_density hq).transform_cont.comp Real.continuous_sqrt

theorem profile_zero (hq : 0 < q) : profile q 0 = 1 := by
  rw [profile, Real.sqrt_zero, chi, (standard_density hq).transform_zero]



/-- Normalized spherical area in dimension three, integrating out azimuth. -/
def direction3 (f : ℝ → ℝ) := (∫ θ in (0:ℝ)..π, f (cos θ)*sin θ) / 2

theorem direction3_uniform {f : ℝ → ℝ} (hf : Continuous f) :
    direction3 f = (∫ u in (-1:ℝ)..1, f u) / 2 := by
  have he := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=π)
    (f:=Real.cos) (f':=fun x => -sin x) (fun _ _ => Real.hasDerivAt_cos _)
    (by fun_prop) hf
  simp only [Function.comp_apply,mul_neg,intervalIntegral.integral_neg,cos_zero,cos_pi] at he
  rw [intervalIntegral.integral_symm (a:=(-1:ℝ)) (b:=1),neg_inj] at he
  rw [direction3,he]

def directionAvg (t : ℝ) := direction3 (fun u => cos (t*u))

def sinc₀ (t : ℝ) := if t = 0 then 1 else sin t / t

theorem direction_avg (t : ℝ) : directionAvg t = sinc₀ t := by
  rw [directionAvg,direction3_uniform (by fun_prop)]
  by_cases ht : t = 0
  · simp [sinc₀,ht,intervalIntegral.integral_const]
  rw [sinc₀,if_neg ht,intervalIntegral.integral_comp_mul_left Real.cos ht,
    integral_cos,mul_one,mul_neg_one,sin_neg,smul_eq_mul]
  field_simp
  ring

theorem direction_mul (t : ℝ) : t * directionAvg t = sin t := by
  have hd (x : ℝ) (_ : x ∈ uIcc (0:ℝ) π) :
      HasDerivAt (fun x => -sin (t*cos x)) (t*(cos (t*cos x)*sin x)) x := by
    apply ((Real.hasDerivAt_cos x).const_mul t).sin.neg.congr_deriv
    ring
  rw [directionAvg,direction3,←mul_div_assoc,←intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun x => t*(cos (t*cos x)*sin x))).intervalIntegrable _ _),
    cos_pi,cos_zero,mul_neg_one,sin_neg,mul_one]
  ring

theorem sinc₀_even (t : ℝ) : sinc₀ (-t) = sinc₀ t := by
  simp [sinc₀,sin_neg]

theorem sinc₀_mul (t : ℝ) : t * sinc₀ t = sin t := by
  by_cases ht : t = 0
  · simp [ht]
  rw [sinc₀,if_neg ht,mul_div_cancel₀ _ ht]

/-- Under the scaled radius law, the two signs each carry half of the radial
mass.  The absolute value of y has density 2 y d(p,v/σ,y) on the positive ray. -/
def radialSinc (q t v : ℝ) :=
  ∫ y, d (1/q) (1/sigma q*v) y * (y * sinc₀ (t*|y|))

def tiltedSinc (q t : ℝ) :=
  ∫ z, z^2 * sinc₀ (t*z) * standard q z

theorem radial_projection_sinc (q t v : ℝ) :
    t * radialSinc q t v = ∫ y, d (1/q) (1/sigma q*v) y * sin (t*y) := by
  rw [radialSinc,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have he : sinc₀ (t*|y|) = directionAvg (t*y) := by
    rw [direction_avg]
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy]
    rw [abs_of_nonpos hy,mul_neg,sinc₀_even]
  rw [he,←direction_mul (t*y)]
  ring

theorem tilted_sinc_sin (q t : ℝ) :
    t * tiltedSinc q t = ∫ y, y * standard q y * sin (t*y) := by
  rw [tiltedSinc,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← sinc₀_mul (t*y)]
  ring


theorem sinc₀_bound (t : ℝ) : |sinc₀ t| ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht,sinc₀]
  rw [sinc₀,if_neg ht,abs_div,div_le_one (abs_pos.mpr ht)]
  exact Real.abs_sin_le_abs


open Lp.Space

theorem sinc_meas : Measurable sinc₀ := by
  unfold sinc₀
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const (by fun_prop)

/-- At fixed radius, the first coordinate is the uniform angular coordinate
scaled by the radius. This calculation includes frequency zero. -/
theorem angle_interval {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (∫ x in Ioo (-r) r, cos (t*x)) = 2*r*sinc₀ (t*r) := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith),
    ← direction_avg,directionAvg,direction3_uniform (by fun_prop)]
  have h := intervalIntegral.integral_comp_mul_left (a:=(-1:ℝ)) (b:=1)
    (fun x => cos (t*x)) hr.ne'
  simp only [mul_neg_one,mul_one,smul_eq_mul] at h
  simp_rw [mul_assoc t]
  rw [h]
  field_simp

/-- The radial law of a scaled three-dimensional X, read from h_p. -/
theorem radial_density (hp : 2 < p) (ha : 0 < a) (T : ℝ → ℝ) :
    (∫ z, vector p a z * T ‖z‖) =
      2 * ∫ r in Ioi (0:ℝ), d p a r * r * T r := by
  unfold vector
  rw [polar_integral (fun r => shell p a (r^2) * T r),←integral_const_mul,
    ←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  dsimp only [shell,d,Curv.D]
  rw [Real.sqrt_sq hr'.le,abs_of_pos (div_pos hr' ha)]
  have hπ := Real.pi_pos
  field_simp
  ring

set_option maxHeartbeats 750000 in
/-- Integrating first over the directions of a three-dimensional vector and
then over its radius gives the cosine transform of its first marginal. -/
theorem radial_characteristic (hp : 2 < p) (ha : 0 < a) (t : ℝ) :
    (∫ x, cos (t*x) * Layers.f p a x) =
      ∫ z, vector p a z * sinc₀ (t*‖z‖) := by
  let W := vector p a
  let J (r : ℝ) := 2*π*(r*W (pt r 0))
  have hw := vector_valid hp ha
  have htail (x : ℝ) : (∫ r in Ioi |x|, J r) = Layers.f p a x := by
    unfold J W
    rw [integral_const_mul,←projection_radius hw.rad,(plane_mass hp ha x).2]
  have hJ : IntegrableOn J (Ioi 0) := by
    have h := htail 0
    rw [abs_zero] at h
    by_contra hn
    rw [integral_undef hn] at h
    exact (f_pos hp ha 0).ne h
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let H (r x : ℝ) := (Ioi |x|).indicator (fun u => cos (t*x) * J u) r
  have hm : Measurable (Function.uncurry H) := by
    change Measurable ({z : ℝ × ℝ | |z.2| < z.1}.indicator
      (fun z => cos (t*z.2) * J z.1))
    have hc : Continuous J := by
      have hcW : Continuous W := hw.cont
      have hc0 : Continuous (fun r => W (pt r 0)) :=
        hcW.comp (pt_cont.comp (continuous_id'.prodMk continuous_const))
      exact continuous_const.mul (continuous_id'.mul hc0)
    exact Measurable.indicator (by fun_prop) (measurableSet_lt (show Measurable (fun z : ℝ × ℝ => |z.2|) by fun_prop) measurable_fst)
  have hi : Integrable (Function.uncurry H) (μ.prod volume) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall (fun x =>
      (hJ.integrable.const_mul (cos (t*x))).indicator (measurableSet_Ioi (a := |x|))), ?_⟩
    apply (f_int hp ha).mono' hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    filter_upwards with x
    have hx : (∫ r, ‖H r x‖ ∂μ) = |cos (t*x)| * Layers.f p a x := by
      rw [← htail x,←integral_const_mul]
      have he : ∫ r, (Ioi |x|).indicator (fun u => |cos (t*x)| * J u) r ∂μ =
          ∫ r in Ioi |x|, |cos (t*x)| * J r := by
        unfold μ
        rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right (abs_nonneg x)]
      rw [← he]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hn : 0 ≤ J r := mul_nonneg (by positivity) (mul_nonneg (le_of_lt hr) (hw.nn _))
      unfold H
      by_cases h : r ∈ Ioi |x| <;> simp [h,abs_of_nonneg hn]
    change ‖∫ r, ‖H r x‖ ∂μ‖ ≤ _
    rw [hx,Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (f_pos hp ha x).le)]
    exact mul_le_of_le_one_left (f_pos hp ha x).le (abs_cos_le_one _)
  have he : (∫ x, cos (t*x) * Layers.f p a x) = ∫ x, ∫ r, H r x ∂μ := by
    apply integral_congr_ae
    filter_upwards with x
    unfold H μ
    rw [setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right (abs_nonneg x),
      integral_const_mul,htail]
  rw [he,←integral_integral_swap hi]
  unfold vector
  rw [polar_integral (fun r => shell p a (r^2)*sinc₀ (t*r)),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  have hh : H r = (Ioo (-r) r).indicator (fun x => cos (t*x)*J r) := by
    ext x
    simp [H,indicator,abs_lt]
  rw [hh,integral_indicator measurableSet_Ioo,integral_mul_const,angle_interval hr']
  dsimp only [J,W,vector]
  rw [axis_norm r hr'.le]
  ring

private theorem symm_radius (hp : 2 < p) (ha : 0 < a) (T : ℝ → ℝ) :
    (∫ y, d p a y * (y * T |y|)) = ∫ z, vector p a z * T ‖z‖ := by
  have he (y : ℝ) : d p a y * (y*T |y|) = d p a |y| * |y| * T |y| := by
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h,mul_assoc]
    rw [abs_of_nonpos h,d_odd]
    ring
  simp_rw [he]
  rw [integral_comp_abs (f := fun r => d p a r*r*T r),radial_density hp ha]

theorem radialSinc_spatial (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) (t : ℝ) :
    radialSinc q t v =
      ∫ z, vector (1/q) 1 z * sinc₀ (t*(‖z‖*v/sigma q)) := by
  let b := 1/sigma q*v
  have hb : 0 < b := mul_pos (one_div_pos.mpr (sigma_positive hq.1)) hv
  have hs := q_domain hq
  rw [radialSinc,symm_radius hs hb (fun r => sinc₀ (t*r))]
  have he (z : E 3) : vector (1/q) 1 z * sinc₀ (t*(‖z‖*v/sigma q)) =
      b^3 * (vector (1/q) b (b • z) * sinc₀ (t*‖b • z‖)) := by
    rw [← mul_assoc,vector_scale hs hb,norm_smul,Real.norm_of_nonneg hb.le,
      show b * ‖z‖ = ‖z‖*v/sigma q by unfold b; ring]
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
    (fun z => vector (1/q) b z * sinc₀ (t*‖z‖)) b (hR := hb.le),
    smul_eq_mul,show Module.finrank ℝ (E 3) = 3 by simp [E],
    mul_inv_cancel_left₀ (pow_ne_zero _ hb.ne')]

theorem profile_radius_identity (hq : q ∈ Ioo (0:ℝ) (1/2)) (_hx : 0 ≤ x) :
    (fun v => profile q (v^2*x)) =ᵐ[mix (1/q)] radialSinc q (√x) := by
  filter_upwards [mix_range (q_domain hq)] with v hv
  rw [profile,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hv.1.le,chi_expectation hq.1,
    radialSinc_spatial hq hv.1]
  convert radial_characteristic (q_domain hq) one_pos (v*√x / sigma q) using 1
  · congr 1
    ext y
    rw [div_mul_eq_mul_div,mul_div_assoc]
  · congr 1
    ext z
    rw [show v*√x / sigma q * ‖z‖ = √x*(‖z‖*v/sigma q) by ring]

private theorem radial_int (hp : 2 < p) (ha : 0 < a) (t : ℝ) :
    Integrable (fun y => d p a y * (y * sinc₀ (t*|y|))) := by
  have hi : Integrable (fun y => d p a y * y) := by
    have he := symm_radius hp ha (fun _ => 1)
    simp only [mul_one,vector_unit hp ha] at he
    by_contra hn
    rw [integral_undef hn] at he
    exact zero_ne_one he
  have hm : Measurable (fun y : ℝ => sinc₀ (t*|y|)) :=
    sinc_meas.comp (by fun_prop : Measurable (fun y : ℝ => t*|y|))
  simp_rw [←mul_assoc (d p a _) _ (sinc₀ _)]
  refine hi.norm.mono' (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul,Real.norm_eq_abs (sinc₀ _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (sinc₀_bound _)

open Lp.Mixing

/-- Normalization of the coordinate v=z^q of the beta variable. -/
theorem sinc_beta_expectation (hq : q ∈ Ioo (0:ℝ) (1/2)) {F : ℝ → ℝ} (hm : Measurable F) :
    2*intensity q * (∫ v, F v ∂mix (1/q)) =
      betaAvg (3*q) (1-2*q) (fun z => F (z^q)) := by
  have h₀ := hq.1
  have h₁ := Gamma_pos_of_pos (show 0 < 3*q by positivity)
  have h₂ := Gamma_pos_of_pos hq.1
  have h₃ := Gamma_pos_of_pos (show 0 < 1-2*q by linarith [hq.2])
  have hc : 2*intensity q = Gamma (3*q+(1-2*q)) / (Gamma (3*q)*Gamma (1-2*q)) := by
    rw [intensity,Layers.coeff,one_div_one_div,div_pow,sigma,Real.sq_sqrt
      (div_pos h₁ h₂).le,show 3*q+(1-2*q) = q+1 by ring,Gamma_add_one h₀.ne']
    field_simp
  rw [hc,betaAvg]
  congr 1
  rw [mix_integral _ hm,one_div_one_div,Curv.posVol]
  let f := fun z : ℝ => z⁻¹-1
  have hr : f '' Ioo (0:ℝ) 1 = Ioi 0 := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact sub_pos.mpr ((one_lt_inv₀ hz.1).mpr hz.2)
    intro w hw
    have h : 0 < w := hw
    exact ⟨(1+w)⁻¹, ⟨by positivity,(inv_lt_one_of_one_lt₀ (by linarith))⟩,
      by simp [f]⟩
  have hd : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivWithinAt f (-(z^2)⁻¹) (Ioo 0 1) z := by
    intro z hz
    simpa only [neg_div,one_div] using
      (((hasDerivAt_id' z).inv hz.1.ne').sub_const 1).hasDerivWithinAt (s := Ioo 0 1)
  have hi : InjOn f (Ioo (0:ℝ) 1) := by
    intro x _ y _ h
    simpa only [f,sub_left_inj,inv_inj] using h
  have he := integral_image_eq_integral_abs_deriv_smul (f' := fun z => -(z^2)⁻¹)
    measurableSet_Ioo hd hi (fun w => Layers.weight q w * F (shrink q w))
  rw [hr] at he
  apply he.trans
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro z hz
  have h₀ := hz.1
  have h₁ := sub_pos.mpr hz.2
  dsimp only [f,Layers.weight,shrink,Mixing.betaWeight]
  rw [smul_eq_mul,abs_neg,abs_of_pos (by positivity : 0 < (z^2)⁻¹),
    show 1+(z⁻¹-1)=z⁻¹ by ring,show z⁻¹-1=(1-z)/z by field_simp,
    div_rpow h₁.le h₀.le,inv_rpow h₀.le,inv_rpow h₀.le,
    show -2*q = -(2*q) by ring,rpow_neg h₀.le,rpow_neg h₀.le,rpow_neg h₀.le,inv_inv,inv_inv]
  have hp : z^(3*q-1) = z^(2*q)*z^(1+q)/z^2 := by
    rw [← rpow_two,← rpow_add h₀,← rpow_sub h₀]
    congr 1; ring
  rw [hp,show 1-2*q-1 = -(2*q) by ring,div_inv_eq_mul]
  ring

private theorem sinc_mix_finite (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    IsFiniteMeasure (mix (1/q)) := by
  have h := sinc_beta_expectation hq (F := fun _ => 1) measurable_const
  rw [betaAvg_one (by linarith [hq.1]) (by linarith [hq.2])] at h
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
  by_contra hn
  rw [integral_undef hn,mul_zero] at h
  exact zero_ne_one h


/-- Standardization of the size-biased formula from §3, for the even test sinc. -/
theorem tiltedSinc_radius (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    tiltedSinc q t =
      (1/q) / Gamma (3*q) * ∫ r in Ioi (0:ℝ),
        r^2 * exp (-(r^(1/q))) * sinc₀ (t*(r/sigma q)) := by
  have hσ := sigma_positive hq.1
  rw [tiltedSinc,←standard_law hq.1 (fun x => x^2 * sinc₀ (t*x))]
  have hx (x : ℝ) : (x/sigma q)^2 * sinc₀ (t*(x/sigma q)) * Layers.f (1/q) 1 x =
      Layers.c (1/q) / sigma q^2 *
        (|x|^2 * exp (-(|x|^(1/q))) * sinc₀ (t*(|x|/sigma q))) := by
    have he : sinc₀ (t*(|x|/sigma q)) = sinc₀ (t*(x/sigma q)) := by
      rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h]
      rw [abs_of_nonpos h,neg_div,mul_neg,sinc₀_even]
    rw [he,Layers.f,div_one,div_one,sq_abs]
    ring
  simp_rw [hx]
  rw [integral_const_mul,integral_comp_abs (f := fun r =>
    r^2 * exp (-(r^(1/q))) * sinc₀ (t*(r/sigma q)))]
  have hq' := hq.1
  have h₀ := Gamma_pos_of_pos hq'
  have h₁ := Gamma_pos_of_pos (show 0 < 3*q by positivity)
  rw [Layers.c,Overlap.J,one_div_one_div,add_comm 1 q,Gamma_add_one hq'.ne',sigma,
    Real.sq_sqrt (div_pos h₁ h₀).le]
  field_simp
  apply integral_congr_ae
  filter_upwards with r
  rw [mul_comm r t]

/-- Evaluate the three-dimensional beta–gamma law of §3 at the actual
function r ↦ sinc(t r / σ), and interchange the two independent variables. -/
theorem radial_beta_sinc (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    Integrable (radialSinc q t) (mix (1/q)) ∧
    (∀ᵐ v ∂mix (1/q), Integrable
        (fun y => d (1/q) (1/sigma q*v) y * (y*sinc₀ (t*|y|)))) ∧
    2*intensity q * (∫ v, radialSinc q t v ∂mix (1/q)) = tiltedSinc q t := by
  let T := fun r : ℝ => sinc₀ (t*(r/sigma q))
  have hm : Measurable T :=
    sinc_meas.comp (by fun_prop : Measurable (fun r : ℝ => t*(r/sigma q)))
  have ht (r : ℝ) : ‖T r‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact sinc₀_bound _
  have hq' := hq.1
  have hi : IntegrableOn (fun y => gammaWeight (3*q) y * T (y^q)) (Ioi 0) := by
    have h₀ := gamma_int (show 0 < 3*q by positivity)
    exact h₀.norm.mono' (h₀.aestronglyMeasurable.mul
      (hm.comp (Real.continuous_rpow_const hq'.le).measurable).aestronglyMeasurable)
      (Eventually.of_forall fun y => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (ht _))
  let ν := mix (1/q)
  letI : IsFiniteMeasure ν := sinc_mix_finite hq
  let W := vector (1/q) 1
  let U := fun (z : E 3) (v : ℝ) => W z * T (‖z‖*v)
  have hW := vector_valid (q_domain hq) one_pos
  have hcW : Continuous W := hW.cont
  have hi' : Integrable (Function.uncurry U) (volume.prod ν) := by
    have hU : Measurable (Function.uncurry U) :=
      (hcW.measurable.comp measurable_fst).mul
        (hm.comp (by fun_prop : Measurable (fun z : E 3 × ℝ => ‖z.1‖*z.2)))
    apply (hW.integ.norm.mul_prod (integrable_const (μ := ν) (1:ℝ))).mono' hU.aestronglyMeasurable
    filter_upwards with z
    change ‖W z.1 * T (‖z.1‖*z.2)‖ ≤ ‖W z.1‖ * 1
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ht _) (norm_nonneg _)
  have he : radialSinc q t =ᵐ[ν] (fun v => ∫ z, U z v) := by
    filter_upwards [mix_range (q_domain hq)] with v hv
    exact radialSinc_spatial hq hv.1 t
  refine ⟨hi'.integral_prod_right.congr he.symm,?_,?_⟩
  · filter_upwards [mix_range (q_domain hq)] with v hv
    exact radial_int (q_domain hq) (mul_pos (one_div_pos.mpr (sigma_positive hq.1)) hv.1) t
  rw [tiltedSinc_radius hq,← radius_beta hq T hi,integral_congr_ae he,
    ← integral_integral_swap hi',← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold U
  rw [integral_const_mul,mul_left_comm (2*intensity q)]
  exact congrArg (W z * ·) (sinc_beta_expectation hq (F:=fun v => T (‖z‖*v))
    (hm.comp (by fun_prop : Measurable (fun v : ℝ => ‖z‖*v))))

theorem mixed_chi (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hx : 0 < x) :
    Integrable (fun v => profile q (v^2*x)) (mix (1/q)) ∧
    HasDerivAt (profile q)
      (-(intensity q * ∫ v, profile q (v^2*x) ∂mix (1/q))) x := by
  have hp := profile_radius_identity hq hx.le
  obtain ⟨hi,-,hr⟩ := radial_beta_sinc hq (√x)
  refine ⟨hi.congr hp.symm,?_⟩
  have h := (chi_deriv_sin hq (√x)).comp x (Real.hasDerivAt_sqrt hx.ne')
  rw [← tilted_sinc_sin,← hr,← integral_congr_ae hp] at h
  convert h using 1
  have ht := sqrt_pos.mpr hx
  generalize (∫ v, profile q (v^2*x) ∂mix (1/q)) = z
  field_simp

end Lp.Arc.Fourier
end

