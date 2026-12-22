import FourierInversion
import ArcEstimates

/-! # The split Fourier integral along the arc (§4)

Here m = n - 2 counts the smaller entries. Both pieces carry the
normalization √U. The split holds for every positive cutoff, and analyticity
implies strict positivity of the squared tail at every such cutoff. -/

noncomputable section
open MeasureTheory Set Filter Real Topology

namespace Lp.Arc.Fourier
open Lp.FourierTail

variable {m : ℕ} {q s ρ : ℝ}

def U (m : ℕ) (s : ℝ) := 1 + (m : ℝ) * s / 2

def C (m : ℕ) (q : ℝ) := √π / (2 * scale (m+2) (1/q))

def F (m : ℕ) (q s t : ℝ) := chi q t ^ 2 * chi q (√s * t) ^ m

def P (m : ℕ) (q ρ s : ℝ) := √(U m s) * ∫ t in Ioc (0 : ℝ) ρ, F m q s t

def R (m : ℕ) (q ρ s : ℝ) := √(U m s) * ∫ t in Ioi ρ, F m q s t

theorem C_pos (m : ℕ) (hq : q ∈ Ioo (0 : ℝ) (1/2)) : 0 < C m q :=
  div_pos (by positivity) (mul_pos two_pos (scale_pos _ (q_domain hq)))

theorem F_bound (m : ℕ) (hq : 0 < q) (s t : ℝ) :
    |F m q s t| ≤ chi q t ^ 2 := by
  unfold F
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (abs_nonneg _) (chi_le_one hq _))

theorem F_integrable (m : ℕ) (hq : 0 < q) (s : ℝ) : Integrable (F m q s) := by
  have hc : Continuous (chi q) := (standard_density hq).transform_cont
  have hf : Continuous (F m q s) :=
    (hc.pow 2).mul ((hc.comp (continuous_const.mul continuous_id)).pow m)
  refine (chi_square_integrable hq).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact F_bound m hq s t

theorem arc_product (m : ℕ) (q s t : ℝ) :
    (∏ i, chi q (arc (m+2) s i * t)) =
      F m q s ((√(den (m+2) s))⁻¹ * t) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have hz (j : Fin m) : ¬j.val + 1 + 1 < 2 := by omega
  simp [arc, F, den, div_eq_mul_inv, mul_assoc, sq, hz]

theorem inversion (m : ℕ) (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hs : 0 ≤ s) :
    C m q * sectionVol (1/q) (arc (m+2) s) =
      √(U m s) * ∫ t in Ioi (0 : ℝ), F m q s t := by
  have ha := arc_unit (show 2 ≤ m+2 by omega) hs
  have hd : 0 < √(den (m+2) s) := Real.sqrt_pos.mpr (den_pos (by omega) hs)
  have hi := inversion_unit ha hq
  simp_rw [arc_product] at hi
  rw [integral_comp_mul_left_Ioi _ _ (inv_pos.mpr hd),
    mul_zero, smul_eq_mul, inv_inv] at hi
  have hr : √π * √(2 / π) * √(den (m+2) s) = 2 * √(U m s) := by
    rw [← Real.sqrt_mul Real.pi_pos.le, ← Real.sqrt_mul (by positivity),
      show π * (2 / π) * den (m+2) s = 2 ^ 2 * U m s by
        unfold den U
        push_cast
        field_simp
        ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  calc
    _ = √π / 2 * Lp.Density.normalized (arc (m+2) s) q := by
      unfold C Lp.Density.normalized
      ring
    _ = _ := by rw [hi, ← mul_assoc, ← mul_assoc, div_mul_eq_mul_div,
      div_mul_eq_mul_div, hr]; ring

theorem split (m : ℕ) (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hρ : 0 < ρ)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    C m q * sectionVol (1/q) (arc (m+2) s) = P m q ρ s + R m q ρ s := by
  have hi := F_integrable m hq.1 s
  have hd : Disjoint (Ioc (0 : ℝ) ρ) (Ioi ρ) :=
    disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 hy
  rw [inversion m hq hs.1, ← Ioc_union_Ioi_eq_Ioi hρ.le,
    setIntegral_union hd measurableSet_Ioi hi.integrableOn hi.integrableOn, mul_add]
  rfl

theorem tail_zero (m : ℕ) (hq : 0 < q) (ρ : ℝ) :
    R m q ρ 0 = ∫ t in Ioi ρ, chi q t ^ 2 := by
  have hc : chi q 0 = 1 := (standard_density hq).transform_zero
  simp [R, U, F, hc]

/-! ## Real analyticity of the characteristic function -/

private def c (q : ℝ) := sigma q / (2 * Gamma (q + 1))

private theorem c_pos (hq : 0 < q) : 0 < c q :=
  div_pos (sigma_positive hq) (mul_pos two_pos (Real.Gamma_pos_of_pos (by positivity)))

private def gauss (q M x : ℝ) :=
  c q * exp (1 + (M / sigma q) ^ 2 / 2) * exp (-(sigma q ^ 2 / 2) * x ^ 2)

private theorem gauss_int (hq : 0 < q) (M : ℝ) : Integrable (gauss q M) := by
  have hs := sigma_positive hq
  exact (integrable_exp_neg_mul_sq (by positivity : 0 < sigma q ^ 2 / 2)).const_mul _

private theorem bound (hq : q ∈ Ioo (0 : ℝ) (1/2)) (M x : ℝ) :
    Real.exp (M * |x|) * standard q x ≤ gauss q M x := by
  have hs := sigma_positive hq.1
  have h₁ : sigma q ^ 2 * x ^ 2 ≤ 1 + |sigma q * x| ^ (1/q) := by
    rw [← mul_pow, ← sq_abs]
    rcases le_total 1 |sigma q * x| with h | h
    · have he := Real.rpow_le_rpow_of_exponent_le h (q_domain hq).le
      rw [Real.rpow_two] at he
      linarith
    · exact (pow_le_one₀ (abs_nonneg _) h).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  have h₂ : 2 * M * |x| ≤ (M / sigma q) ^ 2 + sigma q ^ 2 * x ^ 2 := by
    have h := sq_nonneg (M / sigma q - sigma q * |x|)
    rw [sub_sq, mul_pow, sq_abs,
      show 2 * (M / sigma q) * (sigma q * |x|) = 2 * M * |x| by field_simp] at h
    linarith
  change exp _ * (c q * exp _) ≤ _
  unfold gauss
  rw [mul_left_comm, mul_assoc (c q), ← Real.exp_add, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (c_pos hq.1).le

private def wave (q : ℝ) (z : ℂ) (x : ℝ) :=
  Complex.exp (z * ((x : ℂ) * Complex.I)) * (standard q x : ℂ)

private def wave' (q : ℝ) (z : ℂ) (x : ℝ) := wave q z x * ((x : ℂ) * Complex.I)

private theorem wave_bound (hq : q ∈ Ioo (0 : ℝ) (1/2)) (z : ℂ) (x : ℝ) :
    ‖wave q z x‖ ≤ exp (‖z‖ * |x|) * standard q x := by
  have hx := (standard_density hq.1).pos x
  unfold wave
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hx.le
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    using Complex.re_le_norm (z * ((x : ℂ) * Complex.I))

private theorem wave'_bound (hq : q ∈ Ioo (0 : ℝ) (1/2)) {z w : ℂ}
    (hw : w ∈ Metric.ball z 1) (x : ℝ) :
    ‖wave' q w x‖ ≤ gauss q (‖z‖ + 2) x := by
  have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
    have h := norm_sub_norm_le w z
    rw [Metric.mem_ball, dist_eq_norm] at hw
    linarith
  unfold wave'
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  refine (mul_le_mul (wave_bound hq w x)
    (show |x| ≤ exp |x| by linarith [Real.add_one_le_exp |x|]) (abs_nonneg _)
    (mul_nonneg (Real.exp_pos _).le ((standard_density hq.1).pos x).le)).trans ?_
  rw [mul_right_comm, ← Real.exp_add]
  refine le_trans ?_ (bound hq (‖z‖ + 2) x)
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    ((standard_density hq.1).pos x).le
  nlinarith [mul_le_mul_of_nonneg_right hw' (abs_nonneg x)]

private theorem wave_cont (hq : 0 < q) (z : ℂ) : Continuous (wave q z) := by
  unfold wave
  have hc := (standard_density hq).cont
  fun_prop

/-- Every absolute exponential moment is finite for p > 2. -/
theorem exponential_moment (hq : q ∈ Ioo (0:ℝ) (1/2)) (M : ℝ) :
    Integrable (fun x => exp (M*|x|)*standard q x) := by
  have hc := (standard_density hq.1).cont
  refine (gauss_int hq.1 M).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le ((standard_density hq.1).pos x).le)]
  exact bound hq M x

private theorem wave_int (hq : q ∈ Ioo (0 : ℝ) (1/2)) (z : ℂ) : Integrable (wave q z) :=
  (exponential_moment hq ‖z‖).mono' (wave_cont hq.1 z).aestronglyMeasurable
    (Eventually.of_forall fun x => wave_bound hq z x)

private def extension (q : ℝ) (z : ℂ) := ∫ x, wave q z x

private theorem extension_analytic (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    AnalyticOnNhd ℂ (extension q) univ := by
  apply (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
  intro z _
  have hcont : Continuous (wave' q z) := by
    unfold wave'
    have hc := wave_cont hq.1 z
    fun_prop
  have hd (x : ℝ) (w : ℂ) : HasDerivAt (fun z => wave q z x) (wave' q w x) w := by
    unfold wave' wave
    convert (((hasDerivAt_id' w).mul_const ((x : ℂ) * Complex.I)).cexp.mul_const
      (standard q x : ℂ)) using 1
    ring
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := wave q) (F' := wave' q) (x₀ := z) zero_lt_one
    (Eventually.of_forall fun w => (wave_cont hq.1 w).aestronglyMeasurable)
    (wave_int hq z) hcont.aestronglyMeasurable
    (Eventually.of_forall fun x w hw => wave'_bound hq hw x)
    (gauss_int hq.1 (‖z‖ + 2)) (Eventually.of_forall fun x w _ => hd x w)
  exact hh.2.differentiableAt.differentiableWithinAt

/-- The even entire extension of χ. -/
def complexChi (q : ℝ) (z : ℂ) := (extension q z + extension q (-z))/2

theorem complexChi_even (q : ℝ) (z : ℂ) : complexChi q (-z) = complexChi q z := by
  rw [complexChi,complexChi,neg_neg,add_comm]

theorem complexChi_analytic (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    AnalyticOnNhd ℂ (complexChi q) univ := by
  apply (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
  rw [differentiableOn_univ]
  have hd : Differentiable ℂ (extension q) :=
    fun z => (extension_analytic hq z (mem_univ _)).differentiableAt
  unfold complexChi
  fun_prop

theorem complexChi_real (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    complexChi q t = (chi q t : ℂ) := by
  change (extension q t + extension q (-t))/2 =
    ((∫ x, cos (t*x)*standard q x) : ℝ)
  rw [extension,extension,←integral_add (wave_int hq _) (wave_int hq _),←integral_div,
    ←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  rw [wave,wave,Complex.ofReal_mul,Complex.ofReal_cos,Complex.ofReal_mul]
  simp only [Complex.cos,mul_assoc,neg_mul]
  ring

theorem chi_analytic (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    AnalyticOnNhd ℝ (chi q) univ := by
  have he : chi q = Complex.reCLM ∘ extension q ∘ Complex.ofRealCLM := by
    funext t
    change (∫ x, Real.cos (t * x) * standard q x) = RCLike.re (∫ x, wave q t x)
    rw [← integral_re (wave_int hq t)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change _ = (Complex.exp ((t : ℂ) * ((x : ℂ) * Complex.I)) * (standard q x : ℂ)).re
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, mul_zero, sub_zero]
  rw [he]
  intro t _
  have h : AnalyticAt ℝ (extension q) (Complex.ofRealCLM t) :=
    (extension_analytic hq _ (mem_univ _)).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (h.comp (Complex.ofRealCLM.analyticAt t))

theorem tail_pos (m : ℕ) (hq : q ∈ Ioo (0 : ℝ) (1/2)) (ρ : ℝ) :
    0 < R m q ρ 0 := by
  rw [tail_zero m hq.1]
  have hn : 0 ≤ᶠ[ae (volume.restrict (Ioi ρ))] (fun t => chi q t ^ 2) :=
    Eventually.of_forall fun t => sq_nonneg _
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) (fun hz => ?_)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hn
    (chi_square_integrable hq.1).integrableOn).mp hz.symm
  have hc : Continuous (chi q) := (standard_density hq.1).transform_cont
  have he := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi
    (hc.pow 2).continuousOn continuous_const.continuousOn
  have he' : chi q =ᶠ[𝓝 (ρ + 1)] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds (show ρ < ρ + 1 by linarith)] with x hx
    exact sq_eq_zero_iff.mp (he hx)
  have hall := (chi_analytic hq).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (mem_univ _) he'
  have h0 : chi q 0 = 1 := (standard_density hq.1).transform_zero
  exact one_ne_zero (h0.symm.trans (hall (mem_univ _)))

/-! ## The normalized tail and the endpoint error -/

def expectation (q ρ : ℝ) (f : ℝ → ℝ) :=
  (∫ t in Ioi ρ, chi q t ^ 2 * f t) / (∫ t in Ioi ρ, chi q t ^ 2)

theorem expectation_one (hq : q ∈ Ioo (0 : ℝ) (1/2)) (ρ : ℝ) :
    expectation q ρ (fun _ => 1) = 1 := by
  have h := tail_pos 0 hq ρ
  rw [tail_zero 0 hq.1] at h
  simp only [expectation, mul_one, div_self h.ne']

theorem ratio (m : ℕ) (hq : 0 < q) (s ρ : ℝ) :
    R m q ρ s / R m q ρ 0 = √(U m s) *
      expectation q ρ (fun t => chi q (√s * t) ^ m) := by
  rw [tail_zero m hq]
  unfold R expectation F
  rw [mul_div_assoc]

theorem endpoint_nonneg (h : Even m) (q ρ : ℝ) : 0 ≤ R m q ρ 1 := by
  refine mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg (fun t => ?_))
  exact mul_nonneg (sq_nonneg _) (h.pow_nonneg _)

theorem endpoint_bound (m : ℕ) (hq : q ∈ Ioo (0 : ℝ) (1/2)) {b : ℝ}
    (hb : ∀ t ∈ Ioi ρ, |chi q t| ≤ b) :
    |R m q ρ 1 / R m q ρ 0| ≤ √(U m 1) * b ^ m := by
  have hi := F_integrable m hq.1 1
  have hR := tail_pos m hq ρ
  rw [abs_div, abs_of_pos hR, div_le_iff₀ hR, tail_zero m hq.1, R, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (setIntegral_mono_on hi.abs.integrableOn
    ((chi_square_integrable hq.1).const_mul (b ^ m)).integrableOn measurableSet_Ioi ?_)
  intro t ht
  change |F m q 1 t| ≤ b ^ m * chi q t ^ 2
  rw [F, Real.sqrt_one, one_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hb t ht) _) (sq_nonneg _)

/-- Exact inverse of the common interpolation weight in §4. -/
def k (θ : ℝ) := 1 / (1 + 2 * θ)

def invWeight (m : ℕ) (θ s : ℝ) :=
  1 + (1 + k θ * (m : ℝ)) * (2 + ((m : ℝ) - 2) * s / 2) * s / (1 - s) ^ 2

theorem weight_inv_quotient (hm : 0 < m) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2/5))
    (hs : s ∈ Ioo (0 : ℝ) 1) : 1 / weight m θ s = 
      (fourth m 0 - fourth m 1)/(fourth m s - fourth m 1) *
      (coord m θ 0 / coord m θ s) := by
  have hm' : 0 < (m : ℝ) := by positivity
  have hs0 := hs.1
  have h0 := hθ.1
  have hγ : 0 < 1 - 2 * θ := by linarith [hθ.2]
  have hden (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      0 < 1 - (1 - 2 * θ) * fourth m u := by
    have hb := (fourth_strictAnti hm').antitoneOn
      (left_mem_Icc.mpr zero_le_one) hu hu.1
    have hhalf : fourth m u ≤ 1/2 := by norm_num [fourth] at hb ⊢; exact hb
    linarith [mul_le_mul_of_nonneg_left hhalf hγ.le]
  have he (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      coord m θ u - coord m θ 1 = (1 - 2 * θ) * (fourth m u - fourth m 1) /
        ((1 - (1 - 2 * θ) * fourth m u) * (1 - (1 - 2 * θ) * fourth m 1)) := by
    have hu' := hden u hu
    have h1' := hden 1 (right_mem_Icc.mpr zero_le_one)
    unfold coord
    field_simp
    ring
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have h₀ : 0 < coord m θ s - coord m θ 1 :=
    sub_pos.mpr (coord_strictAnti hm' hθ hs' (right_mem_Icc.mpr zero_le_one) hs.2)
  rw [weight, one_div, inv_div, div_eq_iff h₀.ne', he 0 (left_mem_Icc.mpr zero_le_one),
    he s hs']
  have hd₀ := hden 0 (left_mem_Icc.mpr zero_le_one)
  have hd₁ := hden 1 (right_mem_Icc.mpr zero_le_one)
  have hd := hden s hs'
  have hfour : 0 < fourth m s - fourth m 1 :=
    sub_pos.mpr (fourth_strictAnti hm' hs' (right_mem_Icc.mpr zero_le_one) hs.2)
  unfold coord
  field_simp

set_option maxHeartbeats 900000 in
theorem weight_inv (hm : 0 < m) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2/5))
    (hs : s ∈ Ioo (0 : ℝ) 1) : 1 / weight m θ s = invWeight m θ s := by
  have hm' : 0 < (m : ℝ) := by positivity
  have hs0 := hs.1
  have h0 := hθ.1
  have hγ : 0 < 1 - 2 * θ := by linarith [hθ.2]
  have hden (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      0 < 1 - (1 - 2 * θ) * fourth m u := by
    have hb := (fourth_strictAnti hm').antitoneOn
      (left_mem_Icc.mpr zero_le_one) hu hu.1
    have hhalf : fourth m u ≤ 1/2 := by norm_num [fourth] at hb ⊢; exact hb
    linarith [mul_le_mul_of_nonneg_left hhalf hγ.le]
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have hfour : 0 < fourth m s - fourth m 1 :=
    sub_pos.mpr (fourth_strictAnti hm' hs' (right_mem_Icc.mpr zero_le_one) hs.2)
  rw [weight_inv_quotient hm hθ hs]
  have hd₀ := hden 0 (left_mem_Icc.mpr zero_le_one)
  rw [coord,coord,one_div,one_div,inv_div_inv,div_mul_div_comm,
    div_eq_iff (mul_pos hfour hd₀).ne']
  unfold fourth invWeight k
  have hsm := sub_pos.mpr hs.2
  field_simp
  ring

end Lp.Arc.Fourier

end

