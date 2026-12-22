import BoundaryLaw

/-! # Pairing the Fourier tail

In an interval of radius d about ρ+d we match equal masses on opposite
sides. The unmatched part is supported where the Laplace integrand is
already small. The reverse Chebyshev integral inequality bounds the matched part. -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail

variable {q θ u d r B : ℝ}

/-- Reverse Chebyshev integral inequality on [0,d]. Integrate
(W(x)-W(y))(F(x)-F(y)) ≤ 0 first in y and then in x. -/
theorem reverse_chebyshev_integral {W F : ℝ → ℝ} (hd : 0 < d)
    (hw : Continuous W) (hf : Continuous F)
    (hm : MonotoneOn W (Icc 0 d)) (ha : AntitoneOn F (Icc 0 d)) :
    d * (∫ t in (0:ℝ)..d, W t * F t) ≤
      (∫ t in (0:ℝ)..d, W t) * (∫ t in (0:ℝ)..d, F t) := by
  have wi := hw.intervalIntegrable 0 d (μ := volume)
  have fi := hf.intervalIntegrable 0 d (μ := volume)
  have pi := (hw.mul hf).intervalIntegrable 0 d (μ := volume)
  have hxy (x : ℝ) (hx : x ∈ Icc 0 d) (y : ℝ) (hy : y ∈ Icc 0 d) :
      W x * F x + W y * F y ≤ W x * F y + W y * F x := by
    rcases le_total x y with h|h
    · linarith only [mul_nonneg (sub_nonneg.mpr (hm hx hy h)) (sub_nonneg.mpr (ha hx hy h))]
    linarith only [mul_nonneg (sub_nonneg.mpr (hm hy hx h)) (sub_nonneg.mpr (ha hy hx h))]
  have hinner (x : ℝ) (hx : x ∈ Icc 0 d) :
      d * (W x * F x) + (∫ y in (0:ℝ)..d, W y * F y) ≤
        W x * (∫ y in (0:ℝ)..d, F y) + (∫ y in (0:ℝ)..d, W y) * F x := by
    have hh := intervalIntegral.integral_mono_on hd.le
      ((intervalIntegrable_const (c := W x * F x)).add pi)
      ((fi.const_mul (W x)).add (wi.mul_const (F x))) (hxy x hx)
    rw [intervalIntegral.integral_add intervalIntegrable_const pi,
      intervalIntegral.integral_add (fi.const_mul _) (wi.mul_const _),
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const] at hh
    exact hh
  have hh := intervalIntegral.integral_mono_on hd.le
    ((pi.const_mul d).add (intervalIntegrable_const (c := (∫ y in (0:ℝ)..d, W y * F y))))
    ((wi.mul_const (∫ y in (0:ℝ)..d, F y)).add (fi.const_mul (∫ y in (0:ℝ)..d, W y))) hinner
  rw [intervalIntegral.integral_add (pi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_add (wi.mul_const _) (fi.const_mul _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul] at hh
  linarith only [hh]

private def flux (u d t : ℝ) := Real.cosh (u/d*t) - Real.sinh u/u

private theorem flux_cont (u d : ℝ) : Continuous (flux u d) := by unfold flux; fun_prop

private theorem flux_average (hu : 0 < u) (hd : 0 < d) :
    (∫ t in (0:ℝ)..d, flux u d t) = 0 := by
  have hdv (t : ℝ) (_ : t ∈ uIcc 0 d) :
      HasDerivAt (fun t => d/u * Real.sinh (u/d*t) - t * (Real.sinh u/u))
        (flux u d t) t := by
    convert ((((Real.hasDerivAt_sinh (u/d*t)).comp t
      ((hasDerivAt_id' t).const_mul (u/d))).const_mul (d/u)).sub
      ((hasDerivAt_id' t).mul_const (Real.sinh u/u))) using 1
    unfold flux
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdv
    ((flux_cont u d).intervalIntegrable _ _), div_mul_cancel₀ _ hd.ne', mul_zero,
    Real.sinh_zero]
  ring

/-- On the left half of the pairing interval the weight increases and
the hyperbolic cosine decreases. -/
private theorem flux_bound (hu : 0 < u) (hd : 0 < d) {W : ℝ → ℝ}
    (hw : Continuous W) (hw' : MonotoneOn W (Icc 0 d)) :
    (∫ t in (0:ℝ)..d, W t * flux u d (d-t)) ≤ 0 := by
  let F := fun t => Real.cosh (u/d*(d-t))
  have hf : Continuous F := by unfold F; fun_prop
  have ha : AntitoneOn F (Icc 0 d) := by
    intro x hx y hy hxy
    have hp := div_pos hu hd
    unfold F
    rw [Real.cosh_le_cosh,abs_of_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hy.2)),
      abs_of_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hx.2))]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hxy d) hp.le
  have hflux (t : ℝ) : flux u d (d-t) = F t - Real.sinh u/u := rfl
  have he : (∫ t in (0:ℝ)..d, flux u d (d-t)) = 0 := by
    rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,flux_average hu hd]
  simp_rw [hflux] at he
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,sub_eq_zero] at he
  have hh := reverse_chebyshev_integral hd hw hf hw' ha
  rw [he,mul_left_comm _ d] at hh
  simp_rw [hflux,mul_sub]
  rw [intervalIntegral.integral_sub ((hw.mul hf).intervalIntegrable _ _)
    ((hw.intervalIntegrable _ _).mul_const _),intervalIntegral.integral_mul_const,sub_nonpos]
  exact le_of_mul_le_mul_left hh hd

def centerBound (θ : ℝ) := 1/3 + 2*k θ
def tailGap (q θ : ℝ) := centerBound θ - delta (rho q ^ 2 / 2)
def energy (q t : ℝ) := chi q t ^ 2

private theorem energy_cont (hq : 0 < q) : Continuous (energy q) :=
  (standard_density hq).transform_cont.pow 2

private def residual (q θ u t : ℝ) :=
  energy q t * (exp (-u * Y (rho q) t) - mgfBound θ u)

private theorem residual_cont (hq : 0 < q) (θ u : ℝ) : Continuous (residual q θ u) := by
  have hc := energy_cont hq
  unfold residual Y
  fun_prop

private theorem center_mgf (hu : 0 < u) (θ : ℝ) :
    exp (-u * centerBound θ) ≤ mgfBound θ u := by
  have hv : 1 ≤ Real.sinh u/u := by
    rw [le_div_iff₀ hu, one_mul]
    exact Real.self_le_sinh_iff.mpr hu.le
  rw [mgfBound, show -u * centerBound θ = -(centerBound θ * u) by ring]
  exact le_mul_of_one_le_right (Real.exp_pos _).le hv


/-- Uniform mean of the even exponential factor on the paired interval. -/
theorem paired_cosh_average (hu : 0 < u) (hr : 0 < r) (hd : 0 < d) :
    (∫ t in (0:ℝ)..d, Real.cosh (u*r*t)) = d*(Real.sinh (u*r*d)/(u*r*d)) := by
  have he := flux_average (mul_pos (mul_pos hu hr) hd) hd
  unfold flux at he
  rw [mul_div_cancel_right₀ _ hd.ne',intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun t => Real.cosh (u*r*t))).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,sub_zero,
    sub_eq_zero] at he
  exact he

theorem paired_sinh_bound (hu : 0 < u) (hd : 0 < d) (hr : 0 < r) (hrd : r*d ≤ 1) :
    Real.sinh (u*r*d)/(u*r*d) ≤ Real.sinh u/u := by
  apply le_of_mul_le_mul_left _ hd
  rw [←paired_cosh_average hu hr hd]
  have he := paired_cosh_average hu (inv_pos.mpr hd) hd
  rw [mul_assoc u d⁻¹ d,inv_mul_cancel₀ hd.ne',mul_one] at he
  rw [← he]
  refine intervalIntegral.integral_mono_on hd.le
    ((by fun_prop : Continuous (fun t => Real.cosh (u*r*t))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t => Real.cosh (u*d⁻¹*t))).intervalIntegrable _ _) ?_
  intro t ht
  have ht₀ := ht.1
  rw [Real.cosh_le_cosh,abs_of_nonneg (by positivity : 0 ≤ u*r*t),
    abs_of_nonneg (by positivity : 0 ≤ u*d⁻¹*t)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hu.le) ht₀
  rwa [←one_div,le_div_iff₀ hd]

private theorem pair_exponential {x y : ℝ} (hu : 0 < u) (hd : 0 < d) (hr : 0 < r)
    (hrd : r*d ≤ 1) {t : ℝ} (_ht : 0 ≤ t)
    (hx : centerBound θ - r*t ≤ x) (hy : centerBound θ + r*t ≤ y) :
    (exp (-u*x) - mgfBound θ u) + (exp (-u*y) - mgfBound θ u) ≤
      2 * exp (-u * centerBound θ) * flux (u*r*d) d t := by
  let B := centerBound θ
  have h₁ : exp (-u*x) ≤ exp (-u*B) * exp (u*r*t) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    unfold B
    linarith only [mul_le_mul_of_nonneg_left hx hu.le]
  have h₂ : exp (-u*y) ≤ exp (-u*B) * exp (-(u*r*t)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    unfold B
    linarith only [mul_le_mul_of_nonneg_left hy hu.le]
  have he := paired_sinh_bound hu hd hr hrd
  have hm : mgfBound θ u = exp (-u*B) * (Real.sinh u / u) := by
    rw [mgfBound, show -u*B = -((1/3+2*k θ)*u) by unfold B centerBound; ring]
  rw [hm, flux,mul_div_cancel_right₀ _ hd.ne',Real.cosh_eq]
  change _ ≤ 2 * exp (-u*B) * _
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left he (Real.exp_pos (-u*B)).le]

/-- Only the positive-gap case requires pairing. -/
structure PairWindow (q θ d : ℝ) : Prop where
  width : 0 < d
  gap : rho q * d = tailGap q θ
  narrow : rho q * d ≤ 1
  cap : centerBound θ + rho q*d ≤ 3
  left : AntitoneOn (fun t => energy q (rho q + d - t)) (Icc 0 d)
  mirror : ∀ t ∈ Icc 0 d, energy q (rho q + d - t) ≤ energy q (rho q + d + t)

/-- In manuscript coordinates r=ρd, y_H=ρ²/2, and ξ=ρ+2dt. -/
def tailFreq (q d t : ℝ) := rho q + 2*d*t
def tailQ (q d t : ℝ) := (tailFreq q d t)^2 / 2
def tailWeight (q θ t : ℝ) :=
  LobeFamily.H q ((√(rho q^2/2) + tailGap q θ*t/√(rho q^2/2))^2)^2

theorem PairWindow.Q_formula (h : PairWindow q θ d) (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    tailQ q d t = (√(rho q^2/2) + tailGap q θ*t/√(rho q^2/2))^2 := by
  have hr := (first_zero hq).1
  have hs := sqrt_pos.mpr (show 0 < rho q^2/2 by positivity)
  rw [← h.gap,tailQ,tailFreq,add_sq (√_),div_pow,sq_sqrt (by positivity)]
  field_simp
  ring

theorem PairWindow.weight_formula (h : PairWindow q θ d) (hq : q ∈ Ioo (0:ℝ) (1/2))
    {t : ℝ} (ht : 0 ≤ t) : tailWeight q θ t = energy q (tailFreq q d t) := by
  have hr := (first_zero hq).1
  have hd := h.width
  have hp : 0 < tailFreq q d t := by unfold tailFreq;positivity
  rw [tailWeight,← h.Q_formula hq t,LobeFamily.H,tailQ,mul_div_cancel₀ _ two_ne_zero,
    profile,sqrt_sq hp.le,energy]

theorem PairWindow.substitution (h : PairWindow q θ d) (F : ℝ → ℝ) :
    (∫ ξ in Ioi (rho q), F ξ) = 2*d * (∫ t in Ioi (0:ℝ), F (tailFreq q d t)) ∧
    (IntegrableOn F (Ioi (rho q)) → IntegrableOn (fun t => F (tailFreq q d t)) (Ioi 0)) := by
  have hp := mul_pos two_pos h.width
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt (tailFreq q d) (2*d) (Ioi 0) x := by
    intro x _
    simpa only [mul_one] using
      ((((hasDerivAt_id' x).const_mul (2*d)).const_add (rho q)).hasDerivWithinAt (s:=Ioi 0))
  have hi : InjOn (tailFreq q d) (Ioi (0:ℝ)) := fun _ _ _ _ he =>
    mul_left_cancel₀ hp.ne' (add_left_cancel he)
  have he : tailFreq q d '' Ioi (0:ℝ) = Ioi (rho q) := by
    apply Subset.antisymm
    · rintro t ⟨x,hx,rfl⟩
      exact mem_Ioi.mpr (lt_add_of_pos_right _ (mul_pos hp hx))
    exact fun z hz => ⟨(z-rho q)/(2*d),mem_Ioi.mpr (div_pos (sub_pos.mpr hz) hp),
      by rw [tailFreq,mul_div_cancel₀ _ hp.ne',add_sub_cancel]⟩
  have h₁ := integral_image_eq_integral_abs_deriv_smul (f' := fun _ => 2*d)
    measurableSet_Ioi hd hi F
  constructor
  · simpa only [he,abs_of_pos hp,smul_eq_mul,integral_const_mul] using h₁
  intro hint
  rw [← he,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hi] at hint
  simpa only [abs_of_pos hp,smul_eq_mul,mul_div_cancel_left₀ _ hp.ne'] using
    hint.integrable.div_const (2*d)

theorem PairWindow.t_density (h : PairWindow q θ d) (hq : q ∈ Ioo (0:ℝ) (1/2)) (F : ℝ → ℝ) :
    (∫ ξ in Ioi (rho q), energy q ξ * F ξ) =
      2*d * ∫ t in Ioi (0:ℝ), tailWeight q θ t * F (tailFreq q d t) := by
  rw [(h.substitution _).1]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [h.weight_formula hq (le_of_lt ht)]

theorem PairWindow.t_law (h : PairWindow q θ d) (hq : q ∈ Ioo (0:ℝ) (1/2)) (F : ℝ → ℝ) :
    expectation q (rho q) F =
      (∫ t in Ioi (0:ℝ), tailWeight q θ t * F (tailFreq q d t)) /
      (∫ t in Ioi (0:ℝ), tailWeight q θ t) := by
  have hn := h.t_density hq (fun _ => 1)
  simp only [mul_one] at hn
  change (∫ t in Ioi (rho q), energy q t * F t)/(∫ t in Ioi (rho q), energy q t) = _
  rw [h.t_density hq,hn,mul_div_mul_left _ _ (mul_pos two_pos h.width).ne']

theorem PairWindow.ordered (h : PairWindow q θ d) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    MonotoneOn (tailWeight q θ) (Icc 0 (1/2)) ∧
    ∀ t ∈ Icc (0:ℝ) (1/2), tailWeight q θ t ≤ tailWeight q θ (1-t) := by
  have hd := h.width
  have hτ {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) : d-2*d*t ∈ Icc 0 d := by
    constructor <;> nlinarith [ht.1,ht.2]
  have he {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
      tailWeight q θ t = energy q (rho q+d-(d-2*d*t)) := by
    rw [h.weight_formula hq ht.1,tailFreq]
    congr 1
    ring
  constructor
  · intro t ht z hz htz
    rw [he ht,he hz]
    exact h.left (hτ hz) (hτ ht) (by nlinarith)
  intro t ht
  rw [he ht,h.weight_formula hq (show 0 ≤ 1-t by linarith [ht.2]),tailFreq,
    show rho q + 2*d*(1-t) = rho q + d + (d-2*d*t) by ring]
  exact h.mirror _ (hτ ht)

private theorem PairWindow.lower (h : PairWindow q θ d) {t : ℝ} (ht : t ≤ d)
    (hr : 0 < rho q) : centerBound θ + rho q*t ≤ Y (rho q) (rho q + d + t) := by
  have hg := h.gap
  unfold tailGap delta at hg
  apply le_min
  · linarith only [hg, sq_nonneg (d+t)]
  · linarith only [h.cap, mul_le_mul_of_nonneg_left ht hr.le]

private theorem PairWindow.pair (h : PairWindow q θ d) (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hu : 0 < u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    residual q θ u (tailFreq q d t) + residual q θ u (tailFreq q d (1-t)) ≤
      2 * exp (-u * centerBound θ) *
        (energy q (tailFreq q d t) * flux (u*rho q*d) (1/2) (1/2-t)) := by
  let τ := d-2*d*t
  have hd := h.width
  have hτ : τ ∈ Icc 0 d := by
    unfold τ
    constructor <;> nlinarith [ht.1,ht.2]
  have hr := (first_zero hq).1
  have hy := h.lower hτ.2 hr
  have hx := h.lower (show -τ ≤ d by linarith [hτ.1]) hr
  rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at hx
  have he := pair_exponential hu hd hr h.narrow hτ.1 hx hy
  have hm : exp (-u * Y (rho q) (rho q+d+τ)) - mgfBound θ u ≤ 0 := by
    apply sub_nonpos.mpr
    refine le_trans ?_ (center_mgf hu θ)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left ((le_add_of_nonneg_right
      (mul_nonneg hr.le hτ.1)).trans hy) (neg_nonpos.mpr hu.le)
  have ho := (h.ordered hq).2 t ht
  rw [h.weight_formula hq ht.1,h.weight_formula hq (show 0 ≤ 1-t by linarith [ht.2])] at ho
  have hl : tailFreq q d t = rho q+d-τ := by unfold tailFreq τ; ring
  have hr' : tailFreq q d (1-t) = rho q+d+τ := by unfold tailFreq τ; ring
  have hh : flux (u*rho q*d) d τ = flux (u*rho q*d) (1/2) (1/2-t) := by
    unfold flux τ
    congr 2
    field_simp
  rw [hl,hr'] at ho
  rw [hl,hr',← hh]
  unfold residual
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right ho hm)) ?_
  rw [← mul_add, mul_left_comm (2 * _)]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

private theorem weighted_exp_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (hu : 0 < u) :
    IntegrableOn (fun t => energy q t * exp (-u * Y (rho q) t)) (Ioi (rho q)) := by
  have hc := energy_cont hq.1
  apply ((chi_square_integrable hq.1).mul_const (exp u)).integrableOn.mono'
    (Continuous.aestronglyMeasurable (by unfold Y; fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : rho q < t := ht
  have hy : -1 ≤ Y (rho q) t := by
    apply le_min
    · nlinarith [(first_zero hq).1, sq_nonneg (rho q)]
    · norm_num
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg
    (show 0 ≤ energy q t from sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith [mul_le_mul_of_nonneg_left hy hu.le])) (sq_nonneg _)

private theorem residual_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (hu : 0 < u) (θ : ℝ) :
    IntegrableOn (residual q θ u) (Ioi (rho q)) := by
  have h := (weighted_exp_int hq hu).sub
    ((chi_square_integrable hq.1).mul_const (mgfBound θ u)).integrableOn
  apply h.congr
  filter_upwards with t
  rw [residual, mul_sub]
  rfl

private theorem residual_nonpos (hu : 0 < u) {t : ℝ}
    (ht : centerBound θ ≤ Y (rho q) t) : residual q θ u t ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
  exact sub_nonpos.mpr ((Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hu.le))).trans (center_mgf hu θ))

private theorem PairWindow.integral (h : PairWindow q θ d) (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hu : 0 < u) : (∫ t in Ioi (0:ℝ), residual q θ u (tailFreq q d t)) ≤ 0 := by
  let M := rho q + d
  let W := fun t => energy q (tailFreq q d t)
  let G := fun t => residual q θ u (tailFreq q d t)
  have hd := h.width
  have hs : (0:ℝ) < 1/2 := by norm_num
  change (∫ t in Ioi (0:ℝ), G t) ≤ 0
  have hfq : Continuous (tailFreq q d) := by unfold tailFreq;fun_prop
  have hw : Continuous W := (energy_cont hq.1).comp hfq
  have hg : Continuous G := (residual_cont hq.1 _ _).comp hfq
  have h₂ : Continuous (fun t => G (1-t)) := hg.comp (continuous_const.sub continuous_id')
  have hr₀ := (first_zero hq).1
  have h₃ := hw.mul ((flux_cont (u*rho q*d) (1/2)).comp
    (continuous_const.sub continuous_id' : Continuous (fun t : ℝ => 1/2-t)))
  have hw' : MonotoneOn W (Icc 0 (1/2)) := by
    intro x hx y hy hxy
    have hm := (h.ordered hq).1 hx hy hxy
    rwa [h.weight_formula hq hx.1,h.weight_formula hq hy.1] at hm
  have h₄ := flux_bound (mul_pos (mul_pos hu hr₀) h.width) hs hw hw'
  have hf := intervalIntegral.integral_mono_on (μ := volume) hs.le
    ((hg.add h₂).intervalIntegrable _ _)
    ((h₃.intervalIntegrable _ _).const_mul (2*exp (-u * centerBound θ)))
    (fun _ ht => h.pair hq hu ht)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hg.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left G,sub_zero,show (1:ℝ)-1/2=1/2 by norm_num,
    intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _),intervalIntegral.integral_of_le zero_le_one] at hf
  have h₅ : (∫ t in Ioi (1:ℝ), G t) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply residual_nonpos hu
    have ht' : 1 < t := ht
    have hm₀ : 0 < M := by unfold M; linarith
    have htm : M < tailFreq q d t := by unfold M tailFreq;nlinarith
    have hl := h.lower hd.le hr₀
    rw [mul_zero, add_zero, add_zero] at hl
    refine hl.trans (min_le_min ?_ le_rfl)
    change M ^ 2 / 2 - _ + _ ≤ tailFreq q d t ^ 2 / 2 - _ + _
    nlinarith
  have hi : IntegrableOn G (Ioi 0) := (h.substitution _).2 (residual_int hq hu θ)
  have hi₁ := hi.mono_set (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun _ ht => ht.1)
  have hi₂ := hi.mono_set (Ioi_subset_Ioi zero_le_one)
  have hdis : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 hy
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union hdis measurableSet_Ioi hi₁ hi₂]
  exact add_nonpos (hf.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h₄)) h₅

theorem centerBound_le (hθ : 0 < θ) : centerBound θ ≤ 7/3 := by
  have hk : k θ ≤ 1 := by
    rw [k, div_le_iff₀ (by positivity : 0 < 1+2*θ)]
    linarith
  unfold centerBound
  linarith

theorem mgf_of_window (hq : q ∈ Ioo (0:ℝ) (1/2)) (hθ : 0 < θ)
    (hw : 0 < tailGap q θ → ∃ d, PairWindow q θ d) (hu : 0 < u) :
    expectation q (rho q) (fun t => exp (-u * Y (rho q) t)) ≤ mgfBound θ u := by
  have hden := tail_pos 0 hq (rho q)
  rw [tail_zero 0 hq.1] at hden
  have hmean : expectation q (rho q)
      (fun t => exp (-u * Y (rho q) t) - mgfBound θ u) ≤ 0 := by
    rcases le_or_gt (tailGap q θ) 0 with h | h
    · apply div_nonpos_of_nonpos_of_nonneg _ hden.le
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : rho q < t := ht
      apply residual_nonpos hu
      apply le_min
      · unfold tailGap delta at h
        nlinarith [(first_zero hq).1]
      · linarith [centerBound_le hθ]
    obtain ⟨d,hd⟩ := hw h
    rw [hd.t_law hq]
    apply div_nonpos_of_nonpos_of_nonneg _ (integral_nonneg (fun _ => sq_nonneg _))
    refine le_trans (le_of_eq ?_) (hd.integral hq hu)
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only [residual]
    rw [hd.weight_formula hq (le_of_lt ht)]
  have he : (∫ t in Ioi (rho q), residual q θ u t) ≤ 0 := by
    have h := (div_le_iff₀ hden).mp hmean
    rw [zero_mul] at h
    exact h
  apply (div_le_iff₀ hden).mpr
  unfold residual at he
  simp_rw [mul_sub] at he
  have hi : IntegrableOn (fun t => energy q t * mgfBound θ u) (Ioi (rho q)) :=
    ((chi_square_integrable hq.1).mul_const (mgfBound θ u)).integrableOn
  rw [integral_sub (weighted_exp_int hq hu) hi,
    integral_mul_const] at he
  rw [mul_comm (mgfBound θ u)]
  exact sub_nonpos.mp he

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.mgf_of_window



