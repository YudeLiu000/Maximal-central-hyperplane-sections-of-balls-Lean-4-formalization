import PrelimDensity
import CurvKernel
import NormalSlice
import DiagonalDensity
import FourierTail
import ProfileRec
import Mathlib.Analysis.Fourier.Inversion

/-! # Absolute integrability for products of characteristic functions

A translation by a half-period gives the required decay without assuming
a derivative of the density. Two nonzero coefficients suffice. -/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Pointwise
namespace Lp.FourierTail

variable {q : ℝ}

theorem standard_neg (q x : ℝ) : standard q (-x) = standard q x := by
  simp [standard]

theorem standard_anti (hq : 0 < q) : AntitoneOn (standard q) (Ici 0) := by
  intro x hx y hy hxy
  have hσ := sigma_positive hq
  have hg := Real.Gamma_pos_of_pos (show 0 < q + 1 by positivity)
  unfold standard
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  rw [abs_of_nonneg (mul_nonneg hσ.le hx0), abs_of_nonneg (mul_nonneg hσ.le hy0)]
  exact Real.rpow_le_rpow (mul_nonneg hσ.le hx0)
    (mul_le_mul_of_nonneg_left hxy hσ.le) (by positivity)

theorem chi_neg (q t : ℝ) : chi q (-t) = chi q t := by
  simp [chi, transform]

theorem chi_abs (q t : ℝ) : chi q |t| = chi q t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, chi_neg]

theorem chi_le_one (hq : 0 < q) (t : ℝ) : |chi q t| ≤ 1 := by
  have hd := standard_density hq
  rcases lt_or_eq_of_le (abs_nonneg t) with ht | ht
  · rw [← chi_abs q t]
    exact (hd.strict ht).le
  · rw [abs_eq_zero.mp ht.symm, chi, hd.transform_zero, abs_one]

theorem chi_half (q t : ℝ) :
    chi q t = 2 * ∫ x in Ioi (0 : ℝ), Real.cos (t * x) * standard q x := by
  unfold chi transform
  rw [← integral_comp_abs]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  rcases le_total 0 x with hx | hx
  · simp [abs_of_nonneg hx]
  · simp [abs_of_nonpos hx, standard_neg]

private theorem translated {f : ℝ → ℝ} (hf : Integrable f) {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi (0 : ℝ), f x) =
      (∫ x in Ioc (0 : ℝ) a, f x) + ∫ x in Ioi (0 : ℝ), f (x + a) := by
  have hm := (measurePreserving_add_right volume a).setIntegral_preimage_emb
    (MeasurableEquiv.addRight a).measurableEmbedding f (Ioi a)
  have hp : (fun x : ℝ => x + a) ⁻¹' Ioi a = Ioi 0 := by
    ext x
    simp
  rw [hp] at hm
  have hd : Disjoint (Ioc (0 : ℝ) a) (Ioi a) :=
    disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 hy
  rw [hm, ← Ioc_union_Ioi_eq_Ioi ha.le, setIntegral_union hd measurableSet_Ioi
    hf.integrableOn hf.integrableOn]

theorem chi_decay (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    |chi q t| ≤ 2 * π * standard q 0 / t := by
  let a := π / t
  have ha : 0 < a := div_pos Real.pi_pos ht
  let f := fun x => Real.cos (t * x) * standard q x
  have hd := standard_density hq
  have hdom (x : ℝ) : |f x| ≤ standard q x := by
    unfold f
    rw [abs_mul, abs_of_pos (hd.pos x)]
    exact mul_le_of_le_one_left (hd.pos x).le (Real.abs_cos_le_one _)
  have hf : Integrable f := by
    have hc : Continuous f :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hd.cont
    refine hd.integrable.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact hdom x
  have hshort : |∫ x in Ioc (0 : ℝ) a, f x| ≤ ∫ x in Ioc (0 : ℝ) a, standard q x :=
    abs_integral_le_integral_abs.trans (setIntegral_mono_on hf.abs.integrableOn
      hd.integrable.integrableOn measurableSet_Ioc (fun x _ => hdom x))
  have hlong : |∫ x in Ioi (0 : ℝ), f x + f (x + a)| ≤
      ∫ x in Ioi (0 : ℝ), standard q x - standard q (x + a) := by
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
      (hf.add (hf.comp_add_right a)).abs.integrableOn
      (hd.integrable.sub (hd.integrable.comp_add_right a)).integrableOn
      measurableSet_Ioi ?_)
    intro x hx
    have hx0 : 0 < x := hx
    have hdiff := sub_nonneg.mpr (standard_anti hq (show x ∈ Ici 0 from hx0.le)
      (show x + a ∈ Ici 0 from (add_pos hx0 ha).le) (by linarith : x ≤ x + a))
    change |f x + f (x + a)| ≤ standard q x - standard q (x + a)
    unfold f
    rw [mul_add, show t * a = π by unfold a; field_simp, Real.cos_add_pi,
      neg_mul, ← sub_eq_add_neg, ← mul_sub, abs_mul, abs_of_nonneg hdiff]
    exact mul_le_of_le_one_left hdiff (Real.abs_cos_le_one _)
  rw [integral_add hf.integrableOn (hf.comp_add_right a).integrableOn,
    integral_sub hd.integrable.integrableOn
      (hd.integrable.comp_add_right a).integrableOn] at hlong
  have he : chi q t = (∫ x in Ioc (0 : ℝ) a, f x) +
      ((∫ x in Ioi (0 : ℝ), f x) + ∫ x in Ioi (0 : ℝ), f (x + a)) := by
    rw [chi_half]
    change 2 * (∫ x in Ioi (0 : ℝ), f x) = _
    linarith only [translated hf ha]
  have hb : (∫ x in Ioc (0 : ℝ) a, standard q x) ≤ a * standard q 0 := by
    have hc : (∫ _x in Ioc (0 : ℝ) a, standard q 0) = a * standard q 0 := by
      rw [← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_const,
        smul_eq_mul, sub_zero]
    rw [← hc]
    exact setIntegral_mono_on hd.integrable.integrableOn (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioc (fun x hx => standard_anti hq left_mem_Ici (mem_Ici.mpr hx.1.le) hx.1.le)
  rw [he, show 2 * π * standard q 0 / t = 2 * (a * standard q 0) by unfold a; ring]
  exact (abs_add_le _ _).trans ((add_le_add hshort hlong).trans
    (by linarith only [hb, translated hd.integrable ha]))

theorem chi_square_integrable (hq : 0 < q) :
    Integrable (fun x : ℝ => chi q x ^ 2) := by
  have hc : Continuous (chi q) := (standard_density hq).transform_cont
  have h1 : IntegrableOn (fun x : ℝ => chi q x ^ 2) (Ioi 1) := by
    have hb := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
    apply Integrable.mono' (hb.const_mul ((2 * π * standard q 0) ^ 2))
      (hc.pow 2).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) (chi_decay hq ht0) 2).trans_eq ?_
    rw [Real.rpow_neg ht0.le, Real.rpow_two, div_pow, div_eq_mul_inv]
  have hpos : IntegrableOn (fun x : ℝ => chi q x ^ 2) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact ((hc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self).union h1
  have hneg := hpos.comp_neg
  simp only [neg_Ioi, neg_zero, chi_neg] at hneg
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_Iic_iff_integrableOn_Iio).mpr hneg).union hpos

variable {m : ℕ}

def productChi (q : ℝ) (a : E m) (t : ℝ) := ∏ i, chi q (a i * t)

theorem productChi_neg (q : ℝ) (a : E m) (t : ℝ) :
    productChi q a (-t) = productChi q a t := by
  simp [productChi, chi_neg]

end Lp.FourierTail

end

/-! # The Fourier transform of the density along a unit normal -/

noncomputable section
open MeasureTheory Set Filter Real
open scoped RealInnerProductSpace FourierTransform
namespace Lp.FourierTail

open Lp.Density

variable {m n : ℕ} {q : ℝ}

def joint (q : ℝ) (x : E m) := ∏ i, standard q (x i)

theorem joint_cont (hq : 0 < q) : Continuous (joint (m := m) q) := by
  unfold joint
  exact continuous_finset_prod _ (fun i _ =>
    (standard_density hq).cont.comp (EuclideanSpace.proj i).continuous)

theorem joint_int (hq : 0 < q) : Integrable (joint (m := m) q) := by
  have hm : (∫ x : E m, joint q x) = 1 := by
    have hvol := EuclideanSpace.volume_preserving_measurableEquiv (Fin m)
    have h := integral_fintype_prod_volume_eq_pow (ι := Fin m) (standard q)
    rw [← hvol.integral_comp', (standard_density hq).mass, one_pow] at h
    exact h
  by_contra hn
  exact one_ne_zero (hm.symm.trans (integral_undef hn))

variable {a : E (n+1)} (e : E n ≃ₗᵢ[ℝ] plane a)

def marginal (q : ℝ) (s : ℝ) := ∫ x, joint q (shift e s x)

theorem marginal_int (ha : ‖a‖ = 1) (hq : 0 < q) :
    Integrable (marginal e q) :=
  (integrable_shift e ha (joint_int hq)).integral_prod_left

theorem marginal_cont (ha : ‖a‖ = 1) (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    Continuous (marginal e q) := by
  let c := sigma q / (2 * Gamma (q + 1))
  have hσ := sigma_positive hq.1
  have hdom := ((gaussian_int n).comp_smul hσ.ne').const_mul
    (‖c ^ (n+1)‖ * Real.exp (((n+1 : ℕ) : ℝ) / 2))
  unfold marginal
  refine continuous_of_dominated (fun s => ?_)
    (fun s => Eventually.of_forall fun x => ?_) hdom (Eventually.of_forall fun x => ?_)
  · exact ((joint_cont hq.1).comp ((embed e).continuous.add continuous_const)).aestronglyMeasurable
  · let L := (LinearIsometry.id : E (n+1) →ₗᵢ[ℝ] E (n+1))
    have he : joint q (shift e s x) = c ^ (n+1) * K L q (sigma q • shift e s x) := by
      unfold joint standard
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        K, A, ← Finset.sum_neg_distrib, Real.exp_sum]
      rfl
    rw [he, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((K_bound L hq _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)) (norm_nonneg _)
    rw [norm_smul, norm_smul, mul_pow, mul_pow, norm_shift_sq e ha]
    nlinarith [mul_nonneg (sq_nonneg ‖sigma q‖) (sq_nonneg s)]
  · exact (joint_cont hq.1).comp (continuous_const.add (continuous_id.smul continuous_const))

theorem normalized_marginal (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    normalized a q = √(2 * π) * marginal e q 0 := by
  simpa only [marginal, shift_zero, joint, standard] using normalized_product e hq

private def wave (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private theorem wave_norm (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem wave_cont : Continuous wave := by unfold wave; fun_prop

private theorem int_wave {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V] {μ : Measure V} {f u : V → ℝ}
    (hf : Integrable f μ) (hu : Continuous u) :
    Integrable (fun x => wave (u x) * (f x : ℂ)) μ := by
  have hr : Integrable (fun x => (f x : ℂ)) μ := hf.ofReal
  refine hr.norm.mono' (((wave_cont.comp hu).aestronglyMeasurable).mul
    hr.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, wave_norm, one_mul]

private theorem line_wave (hq : 0 < q) (t : ℝ) :
    (∫ x, wave (t * x) * (standard q x : ℂ)) = (chi q t : ℂ) := by
  let f := fun x => wave (t * x) * (standard q x : ℂ)
  have hf : Integrable f := int_wave (standard_density hq).integrable
    (continuous_const.mul continuous_id)
  have hsame : (∫ x, f (-x)) = ∫ x, f x := integral_neg_eq_self f volume
  have hsum : (∫ x, f x) + (∫ x, f x) = (chi q t : ℂ) + (chi q t : ℂ) := by
    conv_lhs => rhs; rw [← hsame]
    rw [← integral_add hf hf.comp_neg]
    have hc : Integrable (fun x => Real.cos (t * x) * standard q x) := by
      have hg := standard_density hq
      have hcont : Continuous (fun x => Real.cos (t * x) * standard q x) :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hg.cont
      refine hg.integrable.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hg.pos x)]
      exact mul_le_of_le_one_left (hg.pos x).le (Real.abs_cos_le_one _)
    unfold chi transform
    rw [← Complex.ofReal_add, ← integral_add hc hc, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [f, wave]
    have he : standard q (-x) = standard q x := by simp [standard]
    rw [he, ← add_mul, ← add_mul]
    conv_rhs => rw [Complex.ofReal_mul]
    congr 1
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_neg, Real.cos_neg, Real.sin_neg, add_neg_cancel]
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by simpa only [two_mul] using hsum)

private theorem wave_sum (F : Fin m → ℝ) :
    wave (∑ i, F i) = ∏ i, wave (F i) := by
  unfold wave
  rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

private theorem joint_wave (hq : 0 < q) (b : E m) (t : ℝ) :
    (∫ z, wave (t * ⟪b, z⟫) * (joint q z : ℂ)) = ↑(∏ i, chi q (b i * t)) := by
  let F (i : Fin m) (x : ℝ) := wave (b i * t * x) * (standard q x : ℂ)
  calc
    _ = ∫ z : E m, ∏ i, F i (z i) := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      have he : t * ⟪b, z⟫ = ∑ i, b i * t * z i := by
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        change t * (z i * b i) = b i * t * z i
        ring
      dsimp only [F, joint]
      rw [he, wave_sum, Complex.ofReal_prod, Finset.prod_mul_distrib]
    _ = ∏ i, ∫ x, F i x := by
      have hvol := EuclideanSpace.volume_preserving_measurableEquiv (Fin m)
      have h := integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ) F
      rw [← hvol.integral_comp'] at h
      exact h
    _ = _ := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun i _ => line_wave hq _

theorem marginal_fourier (ha : ‖a‖ = 1) (hq : 0 < q) (t : ℝ) :
    𝓕 (fun s => (marginal e q s : ℂ)) t = ↑(∏ i, chi q (a i * (-2 * π * t))) := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul, ← joint_wave hq]
  have hi : Integrable (fun z => wave (-2 * π * t * ⟪a, z⟫) * (joint q z : ℂ)) :=
    int_wave (joint_int hq) (continuous_const.mul (continuous_const.inner continuous_id))
  rw [integral_shift e ha hi]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [smul_eq_mul, inner_shift e ha, integral_const_mul, integral_complex_ofReal]
  rw [show -2 * π * t * s = -2 * π * s * t by ring]
  rfl

end Lp.FourierTail

end



/-! Section 2. Twice integrating by parts gives absolute integrability of χ. -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.FourierTail
open Lp.Curv
open Lp.Density (normalized frame)
variable {q : ℝ}
def rate (q : ℝ) := (sigma q)^(1/q)
def g1 (q x : ℝ) := -(rate q * D (1/q) x) * standard q x
def g2 (q x : ℝ) :=
  (rate q ^ 2 * (D (1/q) x)^2 - rate q * DD (1/q) x) * standard q x

theorem dg1 (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    HasDerivAt (standard q) (g1 q x) x := by
  have hp : 2 < 1/q := by rw [lt_div_iff₀ hq.1]; linarith [hq.2]
  have he : standard q = fun y => sigma q / (2*Gamma (q+1)) *
      exp (-(rate q * |y|^(1/q))) := by
    ext y
    rw [standard, abs_mul, abs_of_pos (sigma_positive hq.1),Real.mul_rpow
      (sigma_positive hq.1).le (abs_nonneg _),rate]
  rw [g1,he]
  convert ((((pow_deriv hp x).const_mul (rate q)).neg.exp).const_mul
    (sigma q / (2*Gamma (q+1)))) using 1
  simp only [Pi.neg_apply]
  ring

theorem dg2 (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    HasDerivAt (g1 q) (g2 q x) x := by
  have hp : 2 < 1/q := by rw [lt_div_iff₀ hq.1]; linarith [hq.2]
  convert (((D_deriv hp x).const_mul (rate q)).neg.mul (dg1 hq x)) using 1
  simp only [g1,g2,Pi.neg_apply]
  ring

theorem abs_mom_int (hq : 0 < q) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x => |x|^s * standard q x) := by
  by_contra hn
  have h := standard_moment hq (show -1 < s by linarith)
  rw [integral_undef hn] at h
  have h₁ := Gamma_pos_of_pos (show 0 < (s+1)*q by positivity)
  have h₂ := Gamma_pos_of_pos hq
  have h₃ := sigma_positive hq
  exact (show 0 < Gamma ((s+1)*q) / (Gamma q * sigma q ^ s) by positivity).ne h

theorem int_g1 (hq : q ∈ Ioo (0:ℝ) (1/2)) : Integrable (g1 q) := by
  have hp : 2 < 1/q := by rw [lt_div_iff₀ hq.1]; linarith [hq.2]
  have hc : Continuous (g1 q) := continuous_iff_continuousAt.mpr fun x =>
    (dg2 hq x).continuousAt
  refine ((abs_mom_int hq.1 (show 0 ≤ 1+(1/q-2) by linarith)).const_mul
    (|rate q| * |1/q|)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs,g1,D,abs_mul,abs_neg,abs_of_pos ((standard_density hq.1).pos x)]
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) (1/q-2)),
    Real.rpow_add_of_nonneg (abs_nonneg x) zero_le_one (by linarith : 0 ≤ 1/q-2),
    Real.rpow_one]
  exact le_of_eq (by ring)

theorem int_g2 (hq : q ∈ Ioo (0:ℝ) (1/2)) : Integrable (g2 q) := by
  have hp : 2 < 1/q := by rw [lt_div_iff₀ hq.1]; linarith [hq.2]
  have h : 0 ≤ 1/q-2 := by linarith
  have hl := (abs_mom_int hq.1 (show 0 ≤ 2 + (1/q-2)*2 by linarith)).const_mul
    (rate q ^ 2 * (1/q)^2)
  have hr := (abs_mom_int hq.1 h).const_mul (rate q * (1/q) * (1/q-1))
  refine (hl.sub hr).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply,g2,D,DD]
  rw [Real.rpow_add_of_nonneg (abs_nonneg x) zero_le_two (by positivity : 0 ≤ (1/q-2)*2),
    Real.rpow_mul (abs_nonneg x), Real.rpow_two, Real.rpow_two, sq_abs]
  ring

theorem second_derivative_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Integrable (deriv (deriv (standard q))) := by
  rw [show deriv (standard q) = g1 q from funext fun x => (dg1 hq x).deriv,
    show deriv (g1 q) = g2 q from funext fun x => (dg2 hq x).deriv]
  exact int_g2 hq

private theorem int_trig {f g : ℝ → ℝ} (hf : Integrable f)
    (hg : Continuous g) (h : ∀ x, |g x| ≤ 1) : Integrable (f * g) := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((Real.norm_eq_abs _).le.trans (h _))

theorem chi_second_formula (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    chi q t * t^2 = -(∫ x, g2 q x * cos (t*x)) := by
  let c := fun x : ℝ => cos (t*x)
  let s := fun x : ℝ => sin (t*x)
  have hc (x : ℝ) : HasDerivAt c (s x * (-t)) x := by
    convert ((hasDerivAt_id' x).const_mul t).cos using 1
    unfold s
    ring
  have hs (x : ℝ) : HasDerivAt s (c x * t) x := by
    simpa only [c,mul_one] using ((hasDerivAt_id' x).const_mul t).sin
  have ic {f : ℝ → ℝ} (h : Integrable f) : Integrable (f * c) :=
    int_trig h (by unfold c; fun_prop) (fun _ => abs_cos_le_one _)
  have is' {f : ℝ → ℝ} (h : Integrable f) : Integrable (f * s) :=
    int_trig h (by unfold s; fun_prop) (fun _ => abs_sin_le_one _)
  have ig := (standard_density hq.1).integrable
  have h1 := integral_mul_deriv_eq_deriv_mul_of_integrable (dg1 hq) hs
    (by simpa only [Pi.mul_apply,mul_assoc,Pi.mul_def] using (ic ig).mul_const t)
    (is' (int_g1 hq)) (is' ig)
  have hi := second_derivative_integrable hq
  rw [show deriv (standard q) = g1 q from funext fun x => (dg1 hq x).deriv,
    show deriv (g1 q) = g2 q from funext fun x => (dg2 hq x).deriv] at hi
  have h2 := integral_mul_deriv_eq_deriv_mul_of_integrable (dg2 hq) hc
    (by simpa only [Pi.mul_apply,mul_assoc,Pi.mul_def] using (is' (int_g1 hq)).mul_const (-t))
    (ic hi) (ic (int_g1 hq))
  simp_rw [← mul_assoc,integral_mul_const] at h1 h2
  have he : chi q t = ∫ x, standard q x * c x := by
    simp only [chi,transform,c,mul_comm (standard q _) (cos _)]
  rw [he]
  change _ = -(∫ x, g2 q x * c x)
  linear_combination t * h1 + h2

theorem chi_second_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    |chi q t| * t^2 ≤ ∫ x, |g2 q x| := by
  rw [← abs_of_nonneg (sq_nonneg t),← abs_mul,chi_second_formula hq,abs_neg,
    ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (int_g2 hq).abs (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem chi_L1 (hq : q ∈ Ioo (0:ℝ) (1/2)) : Integrable (chi q) := by
  have hc : Continuous (chi q) := (standard_density hq.1).transform_cont
  have h1 : IntegrableOn (chi q) (Ioi 1) := by
    have hb := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
    apply Integrable.mono' (hb.const_mul (∫ x, |g2 q x|)) hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs,Real.rpow_neg ht0.le, Real.rpow_two,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity : 0 < t^2)).mpr (chi_second_bound hq t)
  have hpos : IntegrableOn (chi q) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union h1
  have hneg := hpos.comp_neg
  simp only [neg_Ioi, neg_zero, chi_neg] at hneg
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_Iic_iff_integrableOn_Iio).mpr hneg).union hpos

variable {n : ℕ} {a : E (n+1)}

theorem productChi_L1 (ha : ‖a‖ = 1) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Integrable (productChi q a) := by
  have hn : ∃ i, a i ≠ 0 := by
    by_contra! h
    have h0 : a = 0 := by ext i; exact h i
    simp [h0] at ha
  obtain ⟨i,hi⟩ := hn
  have hc : Continuous (chi q) := (standard_density hq.1).transform_cont
  have hpc : Continuous (productChi q a) :=
    continuous_finset_prod _ (fun k _ => hc.comp (continuous_const.mul continuous_id))
  refine ((chi_L1 hq).comp_smul hi).norm.mono' hpc.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  change ‖productChi q a t‖ ≤ ‖chi q (a i*t)‖
  unfold productChi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod,
    ← Finset.mul_prod_erase _ (fun k => |chi q (a k * t)|) (Finset.mem_univ i)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one
    (fun _ _ => abs_nonneg _) (fun _ _ => chi_le_one hq.1 _))

open scoped FourierTransform
variable (e : E n ≃ₗᵢ[ℝ] plane a)

theorem marginal_zero_all (ha : ‖a‖ = 1) (hq : q ∈ Ioo (0 : ℝ) (1/2))
    :
    marginal e q 0 = (2 * π)⁻¹ * ∫ t, productChi q a t := by
  let f := fun s => (marginal e q s : ℂ)
  have hf : Integrable f := (marginal_int e ha hq.1).ofReal
  have hc : Continuous f := Complex.continuous_ofReal.comp (marginal_cont e ha hq)
  have he : 𝓕 f = fun t => (productChi q a (-2 * π * t) : ℂ) :=
    funext (marginal_fourier e ha hq.1)
  have hg : Integrable (𝓕 f) := by
    rw [he]
    exact ((productChi_L1 ha hq).comp_smul
      (by positivity : (-2 * π : ℝ) ≠ 0)).ofReal
  have hinv := hf.fourier_inversion hg (hc.continuousAt (x := 0))
  have hv : (∫ t, (productChi q a (-2 * π * t) : ℂ)) = (marginal e q 0 : ℂ) := by
    simpa only [Real.fourierIntegralInv_eq', he, inner_zero_right, mul_zero,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, f] using hinv
  rw [integral_complex_ofReal, Measure.integral_comp_mul_left (productChi q a),
    smul_eq_mul, abs_inv, neg_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * π)] at hv
  exact Complex.ofReal_injective hv.symm

theorem productChi_half (q : ℝ) (a : E (n+1)) :
    (∫ t, productChi q a t) = 2 * ∫ t in Ioi (0 : ℝ), productChi q a t := by
  rw [← integral_comp_abs]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  rcases le_total 0 t with ht | ht
  · simp [abs_of_nonneg ht]
  · simp [abs_of_nonpos ht, productChi_neg]

section
open Lp.Density
/-- The first equality on line 269, including the scaling of the density. -/
theorem density_scaled (ha : ‖a‖ = 1) (hq : q ∈ Ioo (0:ℝ) (1/2))
    {i : Fin (n+1)} (hi : a i ≠ 0) :
    normalized a q = √(2 * π) * sigma q * Layers.phi (1/q) a i 0 := by
  have hp := q_domain hq
  have hr : 0 < √(2 / π) := by positivity
  have hc : √(2 * π) * √(2 / π) = 2 := by
    rw [← Real.sqrt_mul (by positivity), show 2 * π * (2 / π) = 2^2 by
      field_simp, Real.sqrt_sq (by norm_num)]
  have hq₀ := hq.1
  have hΓ := Real.Gamma_pos_of_pos (by positivity : 0 < 1+q)
  have hσ := Diagonal.sigma_pos hq₀
  rw [← (Layers.density_identity hp ha hi).1,Introduction.normalization hp,
    normalized,G,Overlap.J,one_div_one_div,show √(2 * π) = 2 / √(2 / π) from
      (eq_div_iff hr.ne').mpr hc]
  field_simp

theorem marginal_scaled (ha : ‖a‖ = 1) (hq : q ∈ Ioo (0:ℝ) (1/2))
    {i : Fin (n+1)} (hi : a i ≠ 0) :
    marginal e q 0 = sigma q * Layers.phi (1/q) a i 0 := by
  have hd := (Layers.prelim_density (q_domain hq) ha hi).2.2.1
  rw [Overlap.J,one_div_one_div,← Z_section e hq.1,add_comm (1:ℝ) q] at hd
  let c := sigma q / (2 * Gamma (q+1))
  have hq₀ := hq.1
  have hΓ := Real.Gamma_pos_of_pos (by positivity : 0 < q+1)
  have hσ := Diagonal.sigma_pos hq₀
  have hk (x : E n) : joint q (embed e x) = c^(n+1) * Lp.Density.K (embed e) q (sigma q • x) := by
    rw [joint]
    simp only [standard]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Lp.Density.K,Lp.Density.A,map_smul,← Finset.sum_neg_distrib,Real.exp_sum]
    rfl
  simp only [marginal,shift_zero,hk]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume _ (sigma q) (hR := hσ.le),
    smul_eq_mul,show Module.finrank ℝ (E n) = n by simp [E]]
  change c^(n+1) * (_ * Z (embed e) q) = _
  rw [← hd]
  unfold c
  rw [div_pow,pow_succ (sigma q)]
  field_simp

theorem normalized_by_density (ha : ‖a‖ = 1) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    normalized a q = √(2 * π) * marginal e q 0 := by
  have hn : ∃ i, a i ≠ 0 := by
    by_contra! h
    have h0 : a = 0 := by ext i; exact h i
    simp [h0] at ha
  obtain ⟨i,hi⟩ := hn
  rw [density_scaled ha hq hi,marginal_scaled e ha hq hi,mul_assoc]
end

include e in
theorem real_inversion_all (ha : ‖a‖ = 1) (hq : q ∈ Ioo (0 : ℝ) (1/2))
    :
    normalized a q = √(2 / π) *
      ∫ t in Ioi (0 : ℝ), ∏ k, chi q (a k * t) := by
  have hs : √(2 * π) = √(2 / π) * π := by
    rw [show 2 * π = 2 / π * π ^ 2 by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq Real.pi_pos.le]
  rw [normalized_by_density e ha hq, marginal_zero_all e ha hq,
    productChi_half, hs]
  unfold productChi
  field_simp

theorem inversion_unit (ha : ‖a‖ = 1) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    normalized a q = √(2 / π) *
      ∫ t in Ioi (0 : ℝ), ∏ k, chi q (a k * t) :=
  real_inversion_all (frame _ (norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero))) ha hq

end Lp.FourierTail
end
#print axioms Lp.FourierTail.second_derivative_integrable
#print axioms Lp.FourierTail.chi_second_bound
#print axioms Lp.FourierTail.chi_L1
#print axioms Lp.FourierTail.inversion_unit

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.FourierTail
open Lp.Density

/-- g^{*(n+1)} is profile n, by Density.profile_zero and Density.profile_succ. -/
theorem diagonal_marginal (hq : q ∈ Ioo (0 : ℝ) (1/2)) (n : ℕ) :
    marginal (chartFrame n) q 0 = √((n:ℝ)+1) * Density.profile n q 0 := by
  have hi : Integrable (fun x => joint q (embed (chartFrame n) x)) := by
    simp only [joint,← Diagonal.standard_eq hq]
    exact prodG_int (embed (chartFrame n)) hq
  simp only [marginal,shift_zero]
  rw [(chart_integral (f := joint q) hi).2,Density.profile,test]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change joint q (chart x) = _
  simp [joint,Fin.prod_univ_succ,chart,Diagonal.standard_eq hq,mul_comm]

theorem W_convolution (hq : q ∈ Ioo (0 : ℝ) (1/2)) (n : ℕ) :
    W (n+1) q = √(2*π*((n:ℝ)+1)) * Density.profile n q 0 := by
  change normalized (diag (n+1) (n+1)) q = _
  have ha : ‖diag (n+1) (n+1)‖ = 1 := by
    cases n with
    | zero =>
      have hh : ‖diag 1 1‖ ^ 2 = 1 := by
        rw [Lp.norm_sq]
        simp [diag]
      nlinarith [norm_nonneg (diag 1 1)]
    | succ n => simpa only [arc_one] using arc_unit (show 2 ≤ n+2 by omega) zero_le_one
  rw [normalized_by_density (chartFrame n) ha hq,diagonal_marginal hq,
    Real.sqrt_mul (by positivity : 0 ≤ 2*π),mul_assoc]

theorem convolution_inversion (hq : q ∈ Ioo (0 : ℝ) (1/2)) (n : ℕ)
    (ha : ‖diag (n+1) (n+1)‖ = 1) :
    √(2*π*((n:ℝ)+1)) * Density.profile n q 0 = √(2 / π) *
      ∫ t in Ioi (0 : ℝ), ∏ i, chi q (diag (n+1) (n+1) i * t) := by
  have hs : √(2 * π) = √(2 / π) * π := by
    rw [show 2 * π = 2 / π * π ^ 2 by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq Real.pi_pos.le]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*π),mul_assoc,← diagonal_marginal hq,
    marginal_zero_all (chartFrame n) ha hq,productChi_half,hs]
  unfold productChi
  field_simp
theorem diagonal_inversion (hq : q ∈ Ioo (0 : ℝ) (1/2)) (m : ℕ) (hm : 2 ≤ m) :
    W m q = coeff m * ∫ t in Ioi (0 : ℝ), chi q t ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let b := diag (k+2) (k+2)
  let r := √((k+2 : ℕ) : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hb : ‖b‖ = 1 := by
    simpa only [arc_one] using arc_unit (show 2 ≤ k+2 by omega) zero_le_one
  have hbk (i : Fin (k+2)) : b i = 1 / r := if_pos i.isLt
  have h := (W_convolution hq (k+1)).trans (convolution_inversion hq (k+1) hb)
  change W (k+2) q = √(2 / π) * ∫ t in Ioi (0 : ℝ), ∏ i, chi q (b i * t) at h
  simp only [hbk, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [h, integral_comp_mul_left_Ioi (fun t => chi q t ^ (k+2)) 0
    (one_div_pos.mpr hr), mul_zero, smul_eq_mul, one_div, inv_inv, ← mul_assoc]
  have he : √(2 / π) * r = coeff (k+2) := by
    unfold r coeff
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [he]

theorem fourier_input (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    ∃ P : ℕ → ℝ, Tendsto P atTop (𝓝 1) ∧ ∀ m : ℕ, 4 ≤ m →
      |W m q - P m| ≤ √((m : ℝ) / 4) * (2 / 9) ^ (m - 4) * (W 4 q - P 4) :=
  of_inversion hq (diagonal_inversion hq)

theorem W_limit (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    Tendsto (fun m => W m q) atTop (𝓝 1) :=
  limit_of_inversion hq (diagonal_inversion hq)

end Lp.FourierTail

end

#print axioms Lp.FourierTail.diagonal_inversion
#print axioms Lp.FourierTail.fourier_input
#print axioms Lp.FourierTail.W_limit
