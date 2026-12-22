import ExactPower
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # Section 6. The Fourier tail and the limit of the truncated main integral

The input at a fixed q consists of the real inversion formula, a continuous
characteristic function with the variance-one expansion, a strict bound away
from 1 on the punctured first lobe, and the numerical tail bound.  No Gaussian
bound or asymptotic for the main integral is assumed. -/

noncomputable section
open MeasureTheory Set Filter Real Topology

namespace Lp.FourierTail

def coeff (n : ℕ) := √(2 * (n : ℝ) / π)

def main (χ : ℝ → ℝ) (ρ : ℝ) (n : ℕ) :=
  coeff n * ∫ t in Ioc (0 : ℝ) ρ, χ t ^ n

/-- Pointwise assumptions on the kernel, common to the limit and error terms. -/
structure Kernel (χ : ℝ → ℝ) (ρ : ℝ) : Prop where
  radius : 0 < ρ
  cont : Continuous χ
  origin : χ 0 = 1
  quadratic : Tendsto (fun t => (χ t - 1) / t ^ 2) (𝓝[>] 0) (𝓝 (-1 / 2))
  lobe : ∀ t ∈ Ioc (0 : ℝ) ρ, |χ t| < 1
  tail : ∀ t ∈ Ioi ρ, |χ t| ≤ 2 / 9

/-- Real Fourier inversion. The fourth moment integral is absolutely convergent. -/
structure Data (q : ℝ) (χ : ℝ → ℝ) (ρ : ℝ) : Prop extends Kernel χ ρ where
  fourth : IntegrableOn (fun t => χ t ^ 4) (Ioi ρ)
  inversion : ∀ n : ℕ, 4 ≤ n → W n q = coeff n * ∫ t in Ioi (0 : ℝ), χ t ^ n

variable {q ρ : ℝ} {χ : ℝ → ℝ}

theorem Kernel.tendsto_one (h : Kernel χ ρ) : Tendsto χ (𝓝[>] 0) (𝓝 1) := by
  simpa only [h.origin] using
    (h.cont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

theorem Kernel.log_quadratic (h : Kernel χ ρ) :
    Tendsto (fun t => Real.log (χ t) / t ^ 2) (𝓝[>] 0) (𝓝 (-1 / 2)) := by
  have hpos := h.tendsto_one.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hl := h.quadratic.div h.tendsto_one one_ne_zero
  rw [div_one] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h.quadratic ?_ ?_
  · filter_upwards [hpos] with t ht
    change 0 < χ t at ht
    have he : (χ t - 1) / t ^ 2 / χ t = (1 - (χ t)⁻¹) / t ^ 2 := by
      rw [div_right_comm, sub_div, div_self ht.ne', one_div]
    change (χ t - 1) / t ^ 2 / χ t ≤ _
    rw [he]
    exact div_le_div_of_nonneg_right (Real.one_sub_inv_le_log_of_pos ht) (sq_nonneg _)
  · filter_upwards [hpos] with t ht
    exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos ht) (sq_nonneg _)

/-- The expansion at zero and compactness supply a uniform Gaussian majorant. -/
theorem Kernel.envelope (h : Kernel χ ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ioc (0 : ℝ) ρ, |χ t| ≤ Real.exp (-c * t ^ 2) := by
  have hpos := h.tendsto_one.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, |χ t| ≤ 1 - 1 / 4 * t ^ 2 := by
    filter_upwards [hpos, h.quadratic.eventually
      (Iio_mem_nhds (by norm_num : (-1 / 2 : ℝ) < -1 / 4)),
      self_mem_nhdsWithin] with t ht hq ht'
    change 0 < t at ht'
    change (χ t - 1) / t ^ 2 < -1 / 4 at hq
    rw [abs_of_pos ht]
    linarith [(div_lt_iff₀ (sq_pos_of_pos ht')).mp hq]
  obtain ⟨b, hb, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  let a := min b ρ
  have ha : 0 < a := lt_min hb h.radius
  have haρ : a ≤ ρ := min_le_right _ _
  obtain ⟨u, hu, hub⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr haρ)
    h.cont.abs.continuousOn
  have hu1 := h.lobe u ⟨ha.trans_le hu.1, hu.2⟩
  let c := min (1 / 4) ((1 - |χ u|) / ρ ^ 2)
  have hc : 0 < c := lt_min (by norm_num) (div_pos (sub_pos.mpr hu1) (sq_pos_of_pos h.radius))
  refine ⟨c, hc, fun t ht => ?_⟩
  refine le_trans (b := 1 - c * t ^ 2) ?_ (by linarith [Real.add_one_le_exp (-c * t ^ 2)])
  by_cases hta : t < a
  · have hst : |χ t| ≤ 1 - 1 / 4 * t ^ 2 :=
      hsmall ⟨ht.1, hta.trans_le (min_le_left _ _)⟩
    exact hst.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (show c ≤ 1 / 4 from min_le_left _ _) (sq_nonneg _)) _)
  · have hut : |χ t| ≤ |χ u| := hub ⟨le_of_not_gt hta, ht.2⟩
    have hcρ := (le_div_iff₀ (sq_pos_of_pos h.radius)).mp
      (show c ≤ (1 - |χ u|) / ρ ^ 2 from min_le_right _ _)
    have htρ := pow_le_pow_left₀ ht.1.le ht.2 2
    linarith [mul_le_mul_of_nonneg_left htρ hc.le]

private def shrink (n : ℕ) := √(2 / (n : ℝ))

private theorem shrink_pos {n : ℕ} (hn : 0 < n) : 0 < shrink n := by
  unfold shrink
  positivity

private theorem shrink_sq {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (n : ℝ) * (shrink n * x) ^ 2 = 2 * x ^ 2 := by
  unfold shrink
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

private theorem shrink_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => shrink n * x) atTop (𝓝[>] 0) := by
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hs : Tendsto shrink atTop (𝓝 0) := by
    unfold shrink
    simpa [div_eq_mul_inv] using (hn.const_mul 2).sqrt
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hs.mul_const x, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact mul_pos (shrink_pos hn) hx

private def cut (χ : ℝ → ℝ) (ρ : ℝ) (n : ℕ) :=
  (Ioc (0 : ℝ) ρ).indicator (fun t => χ t ^ n)

private def term (χ : ℝ → ℝ) (ρ : ℝ) (n : ℕ) (x : ℝ) :=
  cut χ ρ n (shrink n * x)

private theorem Kernel.pointwise (h : Kernel χ ρ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => term χ ρ n x) atTop (𝓝 (Real.exp (-1 * x ^ 2))) := by
  have ht := shrink_tendsto hx
  have he := Real.continuous_exp.continuousAt.tendsto.comp
    ((h.log_quadratic.comp ht).const_mul (2 * x ^ 2))
  rw [show 2 * x ^ 2 * (-1 / 2) = -1 * x ^ 2 by ring] at he
  refine he.congr' ?_
  have hlt := (tendsto_nhdsWithin_iff.mp ht).1.eventually (Iio_mem_nhds h.radius)
  have hpos := (h.tendsto_one.comp ht).eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlt, hpos] with n hn hr hp
  have ht0 := mul_pos (shrink_pos hn) hx
  have hmem : shrink n * x ∈ Ioc (0 : ℝ) ρ := ⟨ht0, le_of_lt hr⟩
  change Real.exp (2 * x ^ 2 * (Real.log (χ (shrink n * x)) / (shrink n * x) ^ 2)) =
    term χ ρ n x
  unfold term cut
  have heq : 2 * x ^ 2 * (Real.log (χ (shrink n * x)) / (shrink n * x) ^ 2) =
      (n : ℝ) * Real.log (χ (shrink n * x)) := by
    rw [← shrink_sq hn x]
    field_simp [(shrink_pos hn).ne']
  change 0 < χ (shrink n * x) at hp
  rw [Set.indicator_of_mem hmem, heq, Real.exp_nat_mul, Real.exp_log hp]

private theorem term_le {c : ℝ}
    (hc : ∀ t ∈ Ioc (0 : ℝ) ρ, |χ t| ≤ Real.exp (-c * t ^ 2))
    {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ‖term χ ρ n x‖ ≤ Real.exp (-(2 * c) * x ^ 2) := by
  unfold term cut
  rw [Real.norm_eq_abs]
  by_cases ht : shrink n * x ∈ Ioc (0 : ℝ) ρ
  · rw [Set.indicator_of_mem ht, abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hc _ ht) n).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    linear_combination -c * (shrink_sq hn x)
  · rw [Set.indicator_of_notMem ht, abs_zero]
    exact (Real.exp_pos _).le

private theorem Kernel.scaled_limit (h : Kernel χ ρ) :
    Tendsto (fun n => ∫ x in Ioi (0 : ℝ), term χ ρ n x) atTop (𝓝 (√π / 2)) := by
  obtain ⟨c, hc, henv⟩ := h.envelope
  have hgauss :
      (∫ x in Ioi (0 : ℝ), Real.exp (-1 * x ^ 2)) = √π / 2 := by
    simpa only [div_one] using integral_gaussian_Ioi (1 : ℝ)
  rw [← hgauss]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => Real.exp (-(2 * c) * x ^ 2)) ?_ ?_
    (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * c)).integrableOn ?_
  · apply Eventually.of_forall
    intro n
    exact (((h.cont.pow n).measurable.indicator measurableSet_Ioc).comp
      (measurable_const.mul measurable_id)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact Eventually.of_forall (term_le henv hn)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact h.pointwise hx

private theorem coeff_shrink (n : ℕ) :
    coeff n = 2 / √π * (shrink n)⁻¹ := by
  unfold coeff shrink
  rw [← Real.sqrt_inv, inv_div, Real.sqrt_div (by positivity) π,
    show 2 * (n : ℝ) = 2 ^ 2 * (n / 2 : ℝ) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

private theorem main_scaled (χ : ℝ → ℝ) (ρ : ℝ) {n : ℕ} (hn : 0 < n) :
    main χ ρ n = 2 / √π * ∫ x in Ioi (0 : ℝ), term χ ρ n x := by
  unfold main term
  rw [integral_comp_mul_left_Ioi _ _ (shrink_pos hn), mul_zero, smul_eq_mul,
    coeff_shrink n, mul_assoc]
  unfold cut
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr
    (show Ioc (0 : ℝ) ρ ⊆ Ioi 0 from fun _ h => h.1)]

/-- Laplace's method for the truncated, normalized Fourier integral. -/
theorem Kernel.main_tendsto (h : Kernel χ ρ) : Tendsto (main χ ρ) atTop (𝓝 1) := by
  have ht := h.scaled_limit.const_mul (2 / √π)
  have hπ : √π ≠ 0 := by positivity
  rw [show 2 / √π * (√π / 2) = 1 by field_simp] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (main_scaled χ ρ hn).symm

private theorem coeff_four (n : ℕ) :
    coeff n = √((n : ℝ) / 4) * coeff 4 := by
  unfold coeff
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  push_cast
  ring

theorem Kernel.tail_bound (h : Kernel χ ρ) {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : t ∈ Ioi ρ) :
    |χ t ^ n| ≤ (2 / 9) ^ (n - 4) * χ t ^ 4 := by
  have h4 : |χ t| ^ 4 = χ t ^ 4 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, sq_abs, pow_mul]
  rw [abs_pow]
  calc
    _ = |χ t| ^ ((n - 4) + 4) := by rw [Nat.sub_add_cancel hn]
    _ = |χ t| ^ (n - 4) * χ t ^ 4 := by rw [pow_add, h4]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h.tail t ht) _)
      (by positivity)

theorem Data.tail_integrable (h : Data q χ ρ) {n : ℕ} (hn : 4 ≤ n) :
    IntegrableOn (fun t => χ t ^ n) (Ioi ρ) := by
  apply Integrable.mono' (h.fourth.const_mul ((2 / 9 : ℝ) ^ (n - 4)))
    (h.cont.pow n).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs]
  exact h.tail_bound hn ht

theorem Data.difference (h : Data q χ ρ) {n : ℕ} (hn : 4 ≤ n) :
    W n q - main χ ρ n = coeff n * ∫ t in Ioi ρ, χ t ^ n := by
  have hi : IntegrableOn (fun t => χ t ^ n) (Ioc (0 : ℝ) ρ) :=
    (h.cont.pow n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hd : Disjoint (Ioc (0 : ℝ) ρ) (Ioi ρ) :=
    disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 hy
  unfold main
  rw [h.inversion n hn, ← Ioc_union_Ioi_eq_Ioi h.radius.le,
    setIntegral_union hd measurableSet_Ioi hi (h.tail_integrable hn)]
  ring

/-- Equation (tailcomparison), including the fourth-order remainder as a factor. -/
theorem Data.error (h : Data q χ ρ) (n : ℕ) (hn : 4 ≤ n) :
    |W n q - main χ ρ n| ≤
      √((n : ℝ) / 4) * (2 / 9) ^ (n - 4) * (W 4 q - main χ ρ 4) := by
  have hi := h.tail_integrable hn
  have h4 : IntegrableOn (fun t => (2 / 9) ^ (n - 4) * χ t ^ 4) (Ioi ρ) :=
    h.fourth.const_mul _
  have hb : |∫ t in Ioi ρ, χ t ^ n| ≤
      (2 / 9) ^ (n - 4) * ∫ t in Ioi ρ, χ t ^ 4 := by
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on hi.abs h4
      measurableSet_Ioi ?_)
    exact fun _ ht => h.tail_bound hn ht
  have hc : 0 ≤ coeff n := Real.sqrt_nonneg _
  rw [h.difference hn, h.difference (le_refl 4), abs_mul, abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left hb hc).trans_eq (by rw [coeff_four n]; ring)

/-- The fixed-q hypothesis required by the remaining finite-dimensional comparison. -/
theorem Data.fourier (h : Data q χ ρ) :
    ∃ P : ℕ → ℝ, Tendsto P atTop (𝓝 1) ∧ ∀ n : ℕ, 4 ≤ n →
      |W n q - P n| ≤ √((n : ℝ) / 4) * (2 / 9) ^ (n - 4) * (W 4 q - P 4) :=
  ⟨main χ ρ, h.main_tendsto, h.error⟩

theorem Data.limit (h : Data q χ ρ) :
    Tendsto (fun n => W n q) atTop (𝓝 1) :=
  fourier_tail_limit h.main_tendsto h.error

theorem square_integrable (hq : q ∈ Ioo (0 : ℝ) (1 / 2))
    (hi : W 2 q = coeff 2 * ∫ t in Ioi (0 : ℝ), χ t ^ 2) :
    IntegrableOn (fun t => χ t ^ 2) (Ioi (0 : ℝ)) := by
  by_contra hn
  rw [integral_undef hn, mul_zero] at hi
  exact (W_two_positive hq).ne' hi

/-- Inversion at order two suffices for integrability of all higher powers.
The positivity of W₂ is a geometric theorem already proved for this normalization. -/
theorem Kernel.of_inversion (h : Kernel χ ρ) (hq : q ∈ Ioo (0 : ℝ) (1 / 2))
    (hi : ∀ n : ℕ, 2 ≤ n → W n q = coeff n * ∫ t in Ioi (0 : ℝ), χ t ^ n) :
    Data q χ ρ := by
  refine ⟨h, ?_, fun n hn => hi n (by omega)⟩
  have h2 := square_integrable (χ := χ) hq (hi 2 le_rfl)
  have h2ρ : IntegrableOn (fun t => χ t ^ 2) (Ioi ρ) :=
    h2.mono_set (Ioi_subset_Ioi h.radius.le)
  apply Integrable.mono' h2ρ (h.cont.pow 4).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_pow, ← sq_abs (χ t)]
  exact pow_le_pow_of_le_one (abs_nonneg _) ((h.tail t ht).trans (by norm_num)) (by decide)

/-! ## Obtaining the local hypotheses from the density

For any strictly positive, continuous density of second moment one we prove
the strict contraction of its cosine transform and its expansion at zero. -/

def transform (g : ℝ → ℝ) (t : ℝ) := ∫ x, Real.cos (t * x) * g x

structure Density (g : ℝ → ℝ) : Prop where
  cont : Continuous g
  pos : ∀ x, 0 < g x
  mass : (∫ x, g x) = 1
  second : (∫ x, x ^ 2 * g x) = 1

variable {g : ℝ → ℝ}

theorem Density.integrable (h : Density g) : Integrable g := by
  by_contra hi
  exact one_ne_zero (h.mass.symm.trans (integral_undef hi))

theorem Density.second_integrable (h : Density g) : Integrable (fun x => x ^ 2 * g x) := by
  by_contra hi
  exact one_ne_zero (h.second.symm.trans (integral_undef hi))

private theorem Density.cos_bound (h : Density g) (t x : ℝ) :
    |Real.cos (t * x) * g x| ≤ g x := by
  rw [abs_mul, abs_of_pos (h.pos x)]
  exact mul_le_of_le_one_left (h.pos x).le (Real.abs_cos_le_one _)

private theorem Density.cos_cont (h : Density g) (t : ℝ) :
    Continuous (fun x => Real.cos (t * x) * g x) :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul h.cont

private theorem Density.cos_int (h : Density g) (t : ℝ) :
    Integrable (fun x => Real.cos (t * x) * g x) :=
  h.integrable.mono' (h.cos_cont t).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h.cos_bound t x)

theorem Density.transform_cont (h : Density g) : Continuous (transform g) := by
  unfold transform
  refine continuous_of_dominated (fun t => (h.cos_cont t).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun x => ?_) h.integrable
    (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs]
    exact h.cos_bound t x
  · exact (Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul continuous_const

theorem Density.transform_zero (h : Density g) : transform g 0 = 1 := by
  simpa [transform] using h.mass

theorem Density.strict (h : Density g) {t : ℝ} (ht : 0 < t) :
    |transform g t| < 1 := by
  have hf : 0 < ∫ x, g x - |Real.cos (t * x) * g x| := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := π / 2 / t)
      (h.cont.sub (h.cos_cont t).abs) (h.integrable.sub (h.cos_int t).abs)
      (fun x => sub_nonneg.mpr (h.cos_bound t x)) ?_
    change g (π / 2 / t) - |Real.cos (t * (π / 2 / t)) * g (π / 2 / t)| ≠ 0
    rw [show t * (π / 2 / t) = π / 2 by field_simp, Real.cos_pi_div_two,
      zero_mul, abs_zero, sub_zero]
    exact (h.pos _).ne'
  rw [integral_sub h.integrable (h.cos_int t).abs, h.mass] at hf
  exact abs_integral_le_integral_abs.trans_lt (sub_pos.mp hf)

private def fluct (g : ℝ → ℝ) (t x : ℝ) :=
  (-1 / 2) * (x ^ 2 * g x) * Real.sinc (t * x / 2) ^ 2

private theorem fluct_eq (g : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    fluct g t x = (Real.cos (t * x) * g x - g x) / t ^ 2 := by
  have hs (a : ℝ) : Real.sinc a * a = Real.sin a := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [Real.sinc_of_ne_zero ha, div_mul_cancel₀ _ ha]
  have hc : Real.cos (t * x) = 1 - 2 * Real.sin (t * x / 2) ^ 2 := by
    have he := Real.cos_two_mul' (t * x / 2)
    rw [show 2 * (t * x / 2) = t * x by ring] at he
    linarith [Real.sin_sq_add_cos_sq (t * x / 2)]
  unfold fluct
  rw [hc, ← hs]
  field_simp
  ring

theorem Density.quadratic (h : Density g) :
    Tendsto (fun t => (transform g t - 1) / t ^ 2) (𝓝[>] 0) (𝓝 (-1 / 2)) := by
  have hcont : Continuous (fun t => ∫ x, fluct g t x) := by
    refine continuous_of_dominated (fun t => ?_)
      (fun t => Eventually.of_forall fun x => ?_) h.second_integrable
      (Eventually.of_forall fun x => ?_)
    · have hc : Continuous (fluct g t) := by
        unfold fluct
        exact (continuous_const.mul ((continuous_id.pow 2).mul h.cont)).mul
          ((Real.continuous_sinc.comp ((continuous_const.mul continuous_id).div_const 2)).pow 2)
      exact hc.aestronglyMeasurable
    · have hx := h.pos x
      have hx' : 0 ≤ x ^ 2 * g x := by positivity
      unfold fluct
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hx', abs_pow]
      have hs : |Real.sinc (t * x / 2)| ^ 2 ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
      exact (mul_le_of_le_one_right (by positivity) hs).trans
        (mul_le_of_le_one_left hx' (by norm_num))
    · unfold fluct
      exact continuous_const.mul
        ((Real.continuous_sinc.comp ((continuous_id.mul continuous_const).div_const 2)).pow 2)
  have hz : (∫ x, fluct g 0 x) = -1 / 2 := by
    simp only [fluct, zero_mul, zero_div, Real.sinc_zero, one_pow, mul_one]
    rw [integral_const_mul, h.second, mul_one]
  have hlim := (hcont.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [hz] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  unfold transform
  rw [show fluct g t = fun x => (Real.cos (t * x) * g x - g x) / t ^ 2 from
    funext (fluct_eq g ht), integral_div, integral_sub (h.cos_int t) h.integrable, h.mass]

theorem Density.kernel (h : Density g) (hr : 0 < ρ)
    (ht : ∀ t ∈ Ioi ρ, |transform g t| ≤ 2 / 9) : Kernel (transform g) ρ :=
  ⟨hr, h.transform_cont, h.transform_zero, h.quadratic, fun _ hu => h.strict hu.1, ht⟩

theorem Density.data (h : Density g) (hq : q ∈ Ioo (0 : ℝ) (1 / 2)) (hr : 0 < ρ)
    (ht : ∀ t ∈ Ioi ρ, |transform g t| ≤ 2 / 9)
    (hi : ∀ n : ℕ, 2 ≤ n → W n q =
      coeff n * ∫ t in Ioi (0 : ℝ), transform g t ^ n) :
    Data q (transform g) ρ :=
  (h.kernel hr ht).of_inversion hq hi

/-! ## The density and characteristic function in the manuscript -/

/-- The density of the variance-one variable Z = X / σ. -/
def standard (q x : ℝ) :=
  sigma q / (2 * Real.Gamma (q + 1)) * Real.exp (-|sigma q * x| ^ (1 / q))

def chi (q : ℝ) := transform (standard q)

theorem sigma_positive (hq : 0 < q) : 0 < sigma q := by
  have h1 := Real.Gamma_pos_of_pos hq
  have h3 := Real.Gamma_pos_of_pos (show 0 < 3 * q by positivity)
  unfold sigma
  positivity

/-- Gamma quotient for every absolute moment of the standardized density. -/
theorem standard_moment (hq : 0 < q) {s : ℝ} (hs : -1 < s) :
    (∫ x : ℝ, |x| ^ s * standard q x) =
      Real.Gamma ((s + 1) * q) / (Real.Gamma q * sigma q ^ s) := by
  have hσ := sigma_positive hq
  have hσs := Real.rpow_pos_of_pos hσ s
  have hg := Real.Gamma_pos_of_pos hq
  let f := fun x : ℝ => |x| ^ s * Real.exp (-|x| ^ (1 / q))
  have hf : (∫ x, f x) = 2 * (q * Real.Gamma ((s + 1) * q)) := by
    exact Lp.Mixing.raw_moment hq hs
  calc
    _ = (sigma q / (2 * Real.Gamma (q + 1)) / sigma q ^ s) *
        ∫ x, f (sigma q * x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [standard, f]
      have hh : (sigma q * |x|) ^ s = sigma q ^ s * |x| ^ s :=
        Real.mul_rpow hσ.le (abs_nonneg x)
      rw [abs_mul, abs_of_pos hσ, hh]
      have hg' := Real.Gamma_pos_of_pos (show 0 < q + 1 by positivity)
      field_simp
    _ = _ := by
      rw [Measure.integral_comp_mul_left, hf, abs_of_pos (inv_pos.mpr hσ),
        smul_eq_mul, Real.Gamma_add_one hq.ne']
      field_simp

/-- Variance before standardization, line 263. -/
theorem variance_formula (hq : 0 < q) :
    sigma q ^ 2 = (∫ x, Layers.f (1/q) 1 x * x^2) ∧
      (∫ x, Layers.f (1/q) 1 x * x^2) = Gamma (3*q)/Gamma q := by
  have hm := Mixing.density_moment hq (by norm_num : (-1:ℝ) < 2)
  simp only [Real.rpow_two, sq_abs, show (2:ℝ)+1=3 by norm_num] at hm
  refine ⟨?_,hm⟩
  rw [hm,sigma,Real.sq_sqrt (div_nonneg (Gamma_pos_of_pos (by positivity)).le
    (Gamma_pos_of_pos hq).le)]

theorem standard_density (hq : 0 < q) : Density (standard q) := by
  have hσ := sigma_positive hq
  have hg := Real.Gamma_pos_of_pos hq
  have h3 := Real.Gamma_pos_of_pos (show 0 < 3 * q by positivity)
  have hg' := Real.Gamma_pos_of_pos (show 0 < q + 1 by positivity)
  constructor
  · unfold standard
    exact continuous_const.mul (Real.continuous_exp.comp
      (((continuous_const.mul continuous_id).abs.rpow_const
        (fun _ => Or.inr (one_div_pos.mpr hq).le)).neg))
  · intro x
    unfold standard
    positivity
  · simpa [hg.ne'] using standard_moment hq (by norm_num : (-1 : ℝ) < 0)
  · have hm := standard_moment hq (by norm_num : (-1 : ℝ) < 2)
    simp only [Real.rpow_two, sq_abs, show (2 : ℝ) + 1 = 3 by norm_num] at hm
    obtain ⟨hX,hΓ⟩ := variance_formula hq
    rw [hm,hX,hΓ]
    field_simp

/-- The only remaining inputs here are the real inversion identity and
the existence of a positive cutoff beyond which the Fourier bound holds. -/
theorem standard_data (hq : q ∈ Ioo (0 : ℝ) (1 / 2)) (hr : 0 < ρ)
    (ht : ∀ t ∈ Ioi ρ, |chi q t| ≤ 2 / 9)
    (hi : ∀ n : ℕ, 2 ≤ n → W n q =
      coeff n * ∫ t in Ioi (0 : ℝ), chi q t ^ n) :
    Data q (chi q) ρ :=
  (standard_density hq.1).data hq hr ht hi

theorem fourier (hq : q ∈ Ioo (0 : ℝ) (1 / 2))
    (hi : ∀ n : ℕ, 2 ≤ n → W n q =
      coeff n * ∫ t in Ioi (0 : ℝ), chi q t ^ n)
    (ht : ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ Ioi ρ, |chi q t| ≤ 2 / 9) :
    ∃ P : ℕ → ℝ, Tendsto P atTop (𝓝 1) ∧ ∀ n : ℕ, 4 ≤ n →
      |W n q - P n| ≤ √((n : ℝ) / 4) * (2 / 9) ^ (n - 4) * (W 4 q - P 4) := by
  obtain ⟨ρ, hr, ht⟩ := ht
  exact (standard_data hq hr ht hi).fourier

/-! ## A cutoff without needing its exact value

For the convergence proof it suffices to find *some* positive cutoff at
which the tail bound holds.  We can deduce one directly from order-two
inversion: a Lipschitz function with finite square integral must be small
on the entire tail. This does not locate the first zero. -/

private theorem cos_lipschitz (a b : ℝ) :
    |Real.cos a - Real.cos b| ≤ |a - b| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 2)
    (Real.abs_sin_le_one _)) Real.abs_sin_le_abs (abs_nonneg _) (by norm_num)).trans_eq ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

theorem Density.lipschitz (h : Density g) (s t : ℝ) :
    |transform g s - transform g t| ≤ |s - t| * 2 := by
  unfold transform
  rw [← integral_sub (h.cos_int s) (h.cos_int t)]
  have hi := (h.integrable.add h.second_integrable).const_mul |s - t|
  refine abs_integral_le_integral_abs.trans
    ((integral_mono ((h.cos_int s).sub (h.cos_int t)).abs hi ?_).trans_eq ?_)
  · intro x
    change |Real.cos (s * x) * g x - Real.cos (t * x) * g x| ≤
      |s - t| * (g x + x ^ 2 * g x)
    rw [← sub_mul, abs_mul, abs_of_pos (h.pos x)]
    have hb : |x| ≤ 1 + x ^ 2 := by
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    refine (mul_le_mul_of_nonneg_right (cos_lipschitz _ _) (h.pos x).le).trans ?_
    rw [← sub_mul, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hb (h.pos x).le
  · change (∫ x, |s - t| * (g x + x ^ 2 * g x)) = _
    rw [integral_const_mul, integral_add h.integrable h.second_integrable, h.mass, h.second]
    norm_num

theorem Density.cutoff (h : Density g)
    (h2 : IntegrableOn (fun t => transform g t ^ 2) (Ioi (0 : ℝ))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ Ioi ρ, |transform g t| ≤ 2 / 9 := by
  let S := ∫ t in Ioi (0 : ℝ), transform g t ^ 2
  have htend := intervalIntegral_tendsto_integral_Ioi 0 h2 tendsto_id
  have hlo : S - 1 / 4000 < S := by linarith
  have hhi : S < S + 1 / 4000 := by linarith
  obtain ⟨a, ha⟩ := eventually_atTop.1 (htend.eventually (Ioo_mem_nhds hlo hhi))
  refine ⟨max 1 a, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht => ?_⟩
  have hat : a ≤ t := (le_max_right 1 a).trans (le_of_lt ht)
  let u := t + 1 / 18
  have htu : t ≤ u := by unfold u; linarith
  have hnear₁ : S - 1 / 4000 < ∫ x in (0 : ℝ)..t, transform g x ^ 2 := (ha t hat).1
  have hnear₂ : (∫ x in (0 : ℝ)..u, transform g x ^ 2) < S + 1 / 4000 :=
    (ha u (hat.trans htu)).2
  have hc := h.transform_cont.pow 2
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (0 : ℝ) t) (hc.intervalIntegrable t u)
  by_contra! hbig
  have hlow : (∫ _x in t..u, (1 / 81 : ℝ)) ≤ ∫ x in t..u, transform g x ^ 2 := by
    refine intervalIntegral.integral_mono_on htu intervalIntegrable_const
      (hc.intervalIntegrable _ _) (fun x hx => ?_)
    have hl := h.lipschitz t x
    rw [abs_of_nonpos (sub_nonpos.mpr hx.1)] at hl
    have hxt : x ≤ t + 1 / 18 := hx.2
    have hu : 1 / 9 ≤ |transform g x| := by
      linarith [abs_sub_abs_le_abs_sub (transform g t) (transform g x)]
    nlinarith [sq_abs (transform g x)]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  rw [show u - t = 1 / 18 by unfold u; ring] at hlow
  linarith only [hnear₁, hnear₂, hlow, hadd]

/-- For convergence, no tail estimate need be added to the real inversion formula. -/
theorem of_inversion (hq : q ∈ Ioo (0 : ℝ) (1 / 2))
    (hi : ∀ n : ℕ, 2 ≤ n → W n q =
      coeff n * ∫ t in Ioi (0 : ℝ), chi q t ^ n) :
    ∃ P : ℕ → ℝ, Tendsto P atTop (𝓝 1) ∧ ∀ n : ℕ, 4 ≤ n →
      |W n q - P n| ≤ √((n : ℝ) / 4) * (2 / 9) ^ (n - 4) * (W 4 q - P 4) :=
  fourier hq hi ((standard_density hq.1).cutoff
    (square_integrable (χ := chi q) hq (hi 2 le_rfl)))

theorem limit_of_inversion (hq : q ∈ Ioo (0 : ℝ) (1 / 2))
    (hi : ∀ n : ℕ, 2 ≤ n → W n q =
      coeff n * ∫ t in Ioi (0 : ℝ), chi q t ^ n) :
    Tendsto (fun n => W n q) atTop (𝓝 1) := by
  obtain ⟨P, hp, herr⟩ := of_inversion hq hi
  exact fourier_tail_limit hp herr

end Lp.FourierTail

end

