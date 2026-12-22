import Restore4Endpoint
import Restore4Core

/-! §4.1. The exact L² derivative bound for the layer norm and for its
normalized scalar product, including the right endpoint formulas at zero. -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Arc.Fourier.ClosedLayer
open LobeFamily Lp.Layers Lp.FourierTail

variable {q u y v t : ℝ}

theorem phi_zero (hq : q ∈ Ioo (0:ℝ) (1/2)) : φ q 0 = 1 := by
  rw [φ,phiLobe,speed_zero hq,div_self (by positivity)]

theorem phi_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) : 0 < φ q t :=
  div_pos (phiLobe_pos hq _) (by positivity)

theorem phi_le (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 ≤ t) : φ q t ≤ 1 := by
  rw [← phi_zero hq,φ,φ]
  exact div_le_div_of_nonneg_right ((phiLobe_anti hq).antitoneOn
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht) (by positivity)

theorem phi_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) : Continuous (φ q) :=
  (phiLobe_cont hq).div_const _

def slopePhi (q t : ℝ) := -(curvature q t * φ q t / 2)

theorem phi_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    HasDerivAt (φ q) (slopePhi q t) t := by
  apply ((phiLobe_deriv hq ht).div_const (√2)).congr_deriv
  unfold slopePhi φ
  ring

theorem phi_right (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivWithinAt (φ q) (-(theta q/2)) (Ici 0) 0 := by
  have hc := curvature_cont hq
  have hp := phi_cont hq
  have hd := within_right (g := slopePhi q) hp (by unfold slopePhi;fun_prop)
    (fun _ ht => phi_deriv hq ht) (show (0:ℝ) ≤ 0 from le_rfl)
  rwa [slopePhi,curvature_zero hq,phi_zero hq,mul_one] at hd

theorem slopePhi_abs (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 ≤ t) :
    |slopePhi q t| ≤ 1/2 := by
  have hp := phi_pos hq t
  have hc := curvature_pos hq t
  rw [slopePhi,abs_neg,abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left hp.le (curvature_range hq t).2).trans (phi_le hq ht)) zero_le_two

/-- Domination on the closed half-line, with a right derivative at zero. -/
theorem layer_deriv {μ : Measure ℝ} {F G : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hy : 0 ≤ y) (hint : ∀ t, 0 ≤ t → Integrable (F t) μ)
    (hb : Integrable b μ)
    (hd : ∀ᵐ r ∂μ, ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun u => F u r) (G t r) (Ici 0) t ∧ ‖G t r‖ ≤ b r) :
    HasDerivWithinAt (fun t => ∫ r, F t r ∂μ) (∫ r, G y r ∂μ) (Ici 0) y := by
  let K (t r : ℝ) := (F t r - F y r)/(t-y)
  have ht : Tendsto (fun t => ∫ r, K t r ∂μ) (𝓝[Ici 0 \ {y}] y) (𝓝 (∫ r, G y r ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hb ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (((hint _ ht.1).sub (hint _ hy)).div_const _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [hd] with r hr
      have hm (a c : ℝ) (ha : 0 ≤ a) (hac : a < c) :
          ‖(F c r - F a r)/(c-a)‖ ≤ b r := by
        obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun z => F z r) (fun z => G z r)
          hac (fun _ hz => (hr _ (ha.trans hz.1)).1.continuousWithinAt.mono (fun _ hw => ha.trans hw.1))
          (fun _ hz => (hr _ (ha.trans hz.1.le)).1.hasDerivAt (Ici_mem_nhds (ha.trans_lt hz.1)))
        rw [← he]
        exact (hr _ (ha.trans hu.1.le)).2
      rcases lt_or_gt_of_ne (show t ≠ y from ht.2) with h|h
      · unfold K
        rw [← neg_sub (F y r),← neg_sub y,neg_div_neg_eq]
        exact hm t y ht.1 h
      exact hm y t hy h
    filter_upwards [hd] with r hr
    have hd' := (hr y hy).1
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd'
    apply hd'.congr'
    filter_upwards with t
    rw [slope_def_field]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field]
  simp only [K,integral_div,integral_sub (hint _ ht.1) (hint _ hy)]

theorem N_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) (hu : 0 < u) :
    0 < N q y u := div_pos (closed_pos hq hy hu) (by positivity)

def L (u : ℝ) := u^((3:ℝ)/2) / √12

theorem L_pos (hu : 0 < u) : 0 < L u := by unfold L; positivity

theorem L_square (hu : 0 < u) :
    (∫ r in Ioo (0:ℝ) u, (r/2)^2) = L u ^ 2 := by
  simp_rw [div_pow,integral_div]
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hu.le,
    integral_pow,L,div_pow,sq_sqrt (by norm_num),← Real.rpow_mul_natCast hu.le]
  norm_num
  ring

private theorem compact_int {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) :
    IntegrableOn f (Ioo 0 u) := hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem scalar_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (hu : 0 < u) :
    (∫ r in Ioo (0:ℝ) u, r/2 * φ q (v*r)) ≤ L u * N q v u := by
  have hc := phi_cont hq
  have hi := (compact_int (show Continuous (fun r => (r/2)^2) by fun_prop) u).integrable.const_mul
    ((N q v u)^2)
  have hj := (compact_int (show Continuous (fun r => (φ q (v*r))^2) by fun_prop) u).integrable.const_mul
    ((L u)^2)
  have hk := (compact_int (show Continuous (fun r => r/2 * φ q (v*r)) by fun_prop) u).integrable.const_mul
    (2*L u * N q v u)
  have he := integral_mono hk (hi.add hj) (fun r => by
    simp only [Pi.add_apply]
    linarith only [sq_nonneg (N q v u * (r/2) - L u * φ q (v*r))])
  simp only [Pi.add_apply] at he
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,integral_const_mul,
    L_square hu,N_norm hq hv hu] at he
  apply le_of_mul_le_mul_left _ (mul_pos (L_pos hu) (N_pos hq hv hu))
  linarith only [he]

def M (q v u y : ℝ) :=
  (∫ r in Ioo (0:ℝ) u, φ q (y*r) * φ q (v*r)) / N q v u

def rate (q v y r : ℝ) := slopePhi q (y*r) * r * φ q (v*r)

def slopeM (q v u y : ℝ) := (∫ r in Ioo (0:ℝ) u, rate q v y r) / N q v u

private theorem rate_abs (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) (hr : 0 < t) :
    ‖rate q v y t‖ ≤ t/2 * φ q (v*t) := by
  rw [rate,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hr,abs_of_pos (phi_pos hq _)]
  apply mul_le_mul_of_nonneg_right _ (phi_pos hq _).le
  linarith [mul_le_mul_of_nonneg_right (slopePhi_abs hq (mul_nonneg hy hr.le)) hr.le]

theorem slopeM_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (hu : 0 < u)
    (hy : 0 ≤ y) : |slopeM q v u y| ≤ L u := by
  have hc := phi_cont hq
  have hk := curvature_cont hq
  rw [slopeM,abs_div,abs_of_pos (N_pos hq hv hu),div_le_iff₀ (N_pos hq hv hu)]
  refine abs_integral_le_integral_abs.trans (le_trans ?_ (scalar_bound hq hv hu))
  refine setIntegral_mono_on (compact_int (by unfold rate slopePhi;fun_prop) _)
    (compact_int (by fun_prop) _) measurableSet_Ioo ?_
  intro r hr
  exact (Real.norm_eq_abs _).symm.le.trans (rate_abs hq hy hr.1)

theorem M_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (v u : ℝ) (hy : 0 < y) :
    HasDerivAt (M q v u) (slopeM q v u y) y := by
  have hc := phi_cont hq
  have hk := curvature_cont hq
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (Ioi_mem_nhds hy)
  have hi (y : ℝ) := compact_int (show Continuous (fun r => φ q (y*r) * φ q (v*r)) by fun_prop) u
  refine HasDerivAt.div_const ?_ (N q v u)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y r => φ q (y*r) * φ q (v*r)) (F' := rate q v)
    hε (Eventually.of_forall fun s => (hi s).integrable.aestronglyMeasurable)
    (hi y).integrable (show Continuous (rate q v y) by unfold rate slopePhi;fun_prop).aestronglyMeasurable ?_
    (compact_int (show Continuous (fun r => r/2 * φ q (v*r)) by fun_prop) u).integrable ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact fun t ht => rate_abs hq (show 0 < t from he ht).le hr.1
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  intro t ht
  have hd := (phi_deriv hq (mul_pos (show 0 < t from he ht) hr.1)).comp t
    ((hasDerivAt_id' t).mul_const r)
  simpa only [rate,one_mul] using hd.mul_const (φ q (v*r))

theorem phi_bound_global (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) : φ q t ≤ 2 := by
  rw [φ,div_le_iff₀ (by positivity)]
  exact (phiLobe_bound hq _).trans (le_mul_of_one_le_right zero_le_two
    (by rw [Real.one_le_sqrt]; norm_num))

theorem M_right (hq : q ∈ Ioo (0:ℝ) (1/2)) (u v : ℝ) (hy : 0 ≤ y) :
    HasDerivWithinAt (M q v u) (slopeM q v u y) (Ici 0) y := by
  have hc := phi_cont hq
  have hk := curvature_cont hq
  have h₁ : Continuous (M q v u) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply ContinuousAt.div_const
    refine continuousAt_of_dominated (F := fun y r => φ q (y*r) * φ q (v*r))
      (Eventually.of_forall fun s => (show Continuous (fun r => φ q (s*r)*φ q (v*r)) by
        fun_prop).aestronglyMeasurable) ?_
      (compact_int (show Continuous (fun r => 2 * φ q (v*r)) by fun_prop) u).integrable ?_
    · filter_upwards with s
      filter_upwards with r
      rw [Real.norm_of_nonneg (mul_nonneg (phi_pos hq _).le (phi_pos hq _).le)]
      exact mul_le_mul_of_nonneg_right (phi_bound_global hq _) (phi_pos hq _).le
    filter_upwards with r
    fun_prop
  have h₂ : Continuous (slopeM q v u) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply ContinuousAt.div_const
    refine continuousAt_of_dominated (F := rate q v)
      (Eventually.of_forall fun s => (show Continuous (rate q v s) by
        unfold rate slopePhi;fun_prop).aestronglyMeasurable) ?_
      (compact_int (show Continuous (fun r => r * φ q (v*r)) by fun_prop) u).integrable ?_
    · filter_upwards with s
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hs : 0 < curvature q (s*r)*φ q (s*r)/2 :=
        half_pos (mul_pos (curvature_pos hq _) (phi_pos hq _))
      have hl : curvature q (s*r)*φ q (s*r)/2 ≤ 1 := by
        rw [div_le_one two_pos]
        exact (mul_le_of_le_one_left (phi_pos hq _).le (curvature_range hq _).2).trans
          (phi_bound_global hq _)
      rw [rate,slopePhi,Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_pos hs,
        abs_of_pos hr.1,abs_of_pos (phi_pos hq _)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hr.1.le hl) (phi_pos hq _).le
    filter_upwards with r
    unfold rate slopePhi
    fun_prop
  exact within_right h₁ h₂ (fun _ ht => M_deriv hq v u ht) hy

theorem M_eq (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (hu : 0 < u) :
    M q v u v = N q v u := by
  rw [M]
  simp_rw [← sq]
  rw [N_norm hq hv hu,sq, mul_div_cancel_right₀ _ (N_pos hq hv hu).ne']

theorem M_le (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (hy : 0 ≤ y) (hu : 0 < u) :
    M q v u y ≤ N q y u := by
  rw [M,div_le_iff₀ (N_pos hq hv hu)]
  simp_rw [φ,N,div_mul_div_comm,integral_div]
  exact div_le_div_of_nonneg_right (closed_cross hq hy hv hu) (by positivity)

theorem N_differentiation (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) (hu : 0 < u) :
    HasDerivWithinAt (fun t => N q t u) (slopeM q y u y) (Ici 0) y := by
  have hc := phi_cont hq
  let f (t r : ℝ) := φ q (t*r)^2
  let g (t r : ℝ) := 2 * rate q t t r
  have hd : HasDerivWithinAt (fun t => ∫ r in Ioo (0:ℝ) u, f t r)
      (∫ r in Ioo (0:ℝ) u, g y r) (Ici 0) y := by
    refine layer_deriv (F := f) (G := g) hy
      (fun _ _ => (compact_int (by unfold f;fun_prop) u).integrable)
      (compact_int (show Continuous (fun r : ℝ => r) from continuous_id') u).integrable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    intro t ht
    constructor
    · have hD : HasDerivWithinAt (φ q) (slopePhi q (t*r)) (Ici 0) (t*r) := by
        rcases ht.eq_or_lt with h|h
        · rw [← h,zero_mul,slopePhi,curvature_zero hq,phi_zero hq,mul_one]
          exact phi_right hq
        exact (phi_deriv hq (mul_pos h hr.1)).hasDerivWithinAt
      have h' := hD.comp t (h := fun s => s*r)
        ((hasDerivAt_id' t).mul_const r).hasDerivWithinAt (fun _ hs => mul_nonneg hs hr.1.le)
      apply (h'.pow 2).congr_deriv
      simp only [g,rate,Function.comp_apply]
      ring
    unfold g
    rw [norm_mul,Real.norm_of_nonneg zero_le_two]
    have hb := (rate_abs (v:=t) hq ht hr.1).trans
      (mul_le_of_le_one_right (half_pos hr.1).le (phi_le hq (mul_nonneg ht hr.1.le)))
    linarith
  have he (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      N q t u = √(∫ r in Ioo (0:ℝ) u, f t r) := by
    rw [show (∫ r in Ioo (0:ℝ) u, f t r) = (N q t u)^2 from N_norm hq ht hu,
      Real.sqrt_sq (N_pos hq ht hu).le]
  have hh : 0 < ∫ r in Ioo (0:ℝ) u, f y r := by
    exact sqrt_pos.mp ((N_pos hq hy hu).trans_eq (he y hy))
  apply HasDerivWithinAt.congr _ he (he y hy)
  apply (hd.sqrt hh.ne').congr_deriv
  rw [← he y hy]
  simp only [g,integral_const_mul,slopeM]
  field_simp

theorem N_right (hq : q ∈ Ioo (0:ℝ) (1/2)) (hu : 0 < u) :
    HasDerivWithinAt (fun y => N q y u) (-theta q/4 * u^((3:ℝ)/2)) (Ici 0) 0 := by
  apply (N_differentiation hq le_rfl hu).congr_deriv
  simp only [slopeM,rate,slopePhi,zero_mul,curvature_zero hq,phi_zero hq,mul_one,N_zero]
  rw [integral_const_mul,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hu.le,
    integral_id,div_eq_iff (sqrt_pos.mpr hu).ne',mul_assoc (-theta q/4),
    Real.sqrt_eq_rpow,← Real.rpow_add hu,show (3:ℝ)/2+1/2=2 by norm_num,Real.rpow_two]
  ring

theorem N_diff (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (hu : 0 < u) :
    DifferentiableAt ℝ (fun t => N q t u) y := by
  have hi := ((invLobe_deriv hq (mul_pos hy hu)).comp y
    (h := fun t => t*u) ((hasDerivAt_id' y).mul_const u)).differentiableAt
  have hd : DifferentiableAt ℝ (fun t => √(invLobe q (t*u)/t)/√2) y := by
    have h₀ := (invLobe_inside hq (mul_pos hy hu)).1
    exact ((hi.div differentiableAt_id hy.ne').sqrt (div_pos h₀ hy).ne').div_const _
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy] with t ht
  rw [N,closedLens,if_neg (show 0 < t from ht).ne',lens]

theorem N_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (hu : 0 < u) :
    HasDerivAt (fun t => N q t u) (slopeM q y u y) y := by
  exact (N_differentiation hq hy.le hu).hasDerivAt (Ici_mem_nhds hy)

theorem N_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) (hu : 0 < u) :
    |derivWithin (fun t => N q t u) (Ici 0) y| ≤ u^((3:ℝ)/2) / √12 := by
  rcases hy.eq_or_lt with he|he
  · subst y
    rw [(N_right hq hu).derivWithin (uniqueDiffOn_Ici _ _ (mem_Ici.mpr le_rfl)),abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hu.le _),abs_div,abs_neg,abs_of_pos (theta_range hq).1,
      abs_of_pos (by norm_num : (0:ℝ)<4)]
    rw [div_eq_inv_mul (u^((3:ℝ)/2))]
    have h₀ : theta q / 4 ≤ (√12)⁻¹ := by
      rw [← one_div,div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 12),(theta_range hq).2,
        mul_le_mul_of_nonneg_right (theta_range hq).2.le (sqrt_nonneg (12:ℝ))]
    exact mul_le_mul_of_nonneg_right h₀ (by positivity)
  rw [(N_deriv hq he hu).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ he.le)]
  exact slopeM_bound hq he.le hu he.le

theorem exp_L (hu : 0 < u) : exp (-u)*L u ≤ Mixing.gammaWeight (5/2) u := by
  rw [Mixing.gammaWeight,L,show (5:ℝ)/2-1 = 3/2 by norm_num]
  exact mul_le_mul_of_nonneg_left (div_le_self (by positivity)
    (Real.one_le_sqrt.mpr (by norm_num))) (exp_pos _).le

theorem I_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) :
    HasDerivWithinAt (comparisonExt q)
      (∫ u in Ioi (0:ℝ), exp (-u) * derivWithin (fun t => N q t u) (Ici 0) y)
      (Ici 0) y := by
  have he (t : ℝ) (ht : t ∈ Ici (0:ℝ)) := N_layer hq (show 0 ≤ t from ht)
  apply HasDerivWithinAt.congr _ he (he y hy)
  refine layer_deriv (F := fun t u => exp (-u) * N q t u)
    (G := fun t u => exp (-u) * derivWithin (fun z => N q z u) (Ici 0) t)
    hy ?_ (Mixing.gamma_int (by norm_num : (0:ℝ) < 5/2)).integrable ?_
  · intro t ht
    simpa only [N,← mul_div_assoc] using (closed_int hq ht).integrable.div_const (√2)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  intro t ht
  refine ⟨((N_differentiation hq ht hu).differentiableWithinAt.hasDerivWithinAt.const_mul _),?_⟩
  rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (N_bound hq ht hu) (exp_pos _).le).trans (exp_L hu)

theorem M_inner (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (hu : 0 < u) (y : ℝ) :
    exp (-u)*M q v u y = inner q v y u / √2 := by
  have h := closed_pos hq hv hu
  simp_rw [M,inner,N,φ,div_mul_div_comm,integral_div]
  have hs : 0 < √(2:ℝ) := by positivity
  field_simp
  simp_rw [mul_comm _ v]

theorem supportI_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (hy : 0 ≤ y) :
    HasDerivWithinAt (supportI q v)
      (∫ u in Ioi (0:ℝ), exp (-u)*slopeM q v u y) (Ici 0) y := by
  have he (t : ℝ) (_ : t ∈ Ici (0:ℝ)) :
      supportI q v t = ∫ u in Ioi (0:ℝ), exp (-u)*M q v u t := by
    rw [supportI,← integral_div]
    exact (setIntegral_congr_fun measurableSet_Ioi (fun _ hu => M_inner hq hv hu t)).symm
  apply HasDerivWithinAt.congr _ he (he y hy)
  refine layer_deriv (F := fun t u => exp (-u)*M q v u t)
    (G := fun t u => exp (-u)*slopeM q v u t)
    hy ?_ (Mixing.gamma_int (by norm_num : (0:ℝ) < 5/2)).integrable ?_
  · intro t ht
    apply ((inner_int hq ht hv).integrable.div_const (√2)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using (M_inner hq hv hu t).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  intro t ht
  refine ⟨(M_right hq u v ht).const_mul _,?_⟩
  rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (slopeM_bound hq hv hu ht) (exp_pos _).le).trans (exp_L hu)

end Lp.Arc.Fourier.ClosedLayer
end

#print axioms Lp.Arc.Fourier.ClosedLayer.N_right
#print axioms Lp.Arc.Fourier.ClosedLayer.slopeM_bound
#print axioms Lp.Arc.Fourier.ClosedLayer.M_deriv

#print axioms Lp.Arc.Fourier.ClosedLayer.M_right
#print axioms Lp.Arc.Fourier.ClosedLayer.N_bound