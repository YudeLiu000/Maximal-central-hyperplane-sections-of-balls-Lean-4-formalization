import Conditioning
import DiagonalDensity
import Exact3Radius
noncomputable section
open MeasureTheory Filter Real Set Topology
namespace Lp.Space
open Layers
variable {p a b c₀ : ℝ} {ν : Measure (E 3)} [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} {v : Fin m → ℝ}

def physical (p : ℝ) (ν : Measure (E 3)) (v : Fin m → ℝ) (a b : ℝ) :=
  sumDensity p ν v a b 0

omit [IsProbabilityMeasure μ] in
theorem displaced_tail (ha : 0 < a) {G : E 3 → ℝ} (hG : Valid G)
    (hm : marginal G = offset μ (f p b)) :
    F p μ a b = 2*π * ∫ x, f p 1 x * (∫ r in Ioi |a*x|, r * G (pt r 0)) := by
  rw [F_rescale _ ha,← hm,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [projection_radius hG.rad]
  ring
theorem displaced_partial (hp : 2 < p) (ha : 0 < a) (hb : 0 < b)
    {G : E 3 → ℝ} (hG : Valid G) (hm : marginal G = offset μ (f p b)) :
    F p μ a b = 2*π * ∫ x, f p 1 x *
      (∫ r in Ioi |a*x|, r * G (pt r 0)) ∧
    partialF p μ a b = -(2*π*a) *
      ∫ x, x^2 * f p 1 x * kernel G ((a*x)^2) := by
  refine ⟨displaced_tail ha hG hm,?_⟩
  have hd (x : ℝ) : -offset μ (d p b) x = x * (-2*π*kernel G (x^2)) := by
    have h := marginal_diff hG x
    rw [hm] at h
    exact (offset_deriv μ hp hb x).unique h
  rw [partialF,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [show offset μ (d p b) (a*x) = -((a*x) * (-2*π*kernel G ((a*x)^2))) by
    rw [← hd,neg_neg]]
  ring

theorem secondMoment_integrable (hp : 2 < p) : Integrable (fun x => x^2 * f p 1 x) := by
  have hq := Overlap.reciprocal hp
  have ha : 0 < 3*(1/p) := by linarith [hq.1]
  have hb : 0 < 1-2*(1/p) := by linarith [hq.2]
  have h := square_test hq (fun _ => 1) (fun _ => rfl)
  have hi := (Mixing.gamma_int ha).mul_const (1:ℝ)
  rw [← radius_beta hq (fun _ => 1) hi] at h
  simp only [one_div_one_div,Mixing.betaAvg_one ha hb,mul_one,vector_unit hp one_pos] at h
  by_contra he
  rw [integral_undef he] at h
  exact (sq_pos_of_pos (Real.sqrt_pos.mpr (div_pos (Gamma_pos_of_pos ha)
    (Gamma_pos_of_pos hq.1)))).ne h

omit [IsProbabilityMeasure μ] in
theorem derivative_by_radius (hp : 2 < p) (ha : 0 < a)
    {G : E 3 → ℝ} {C : ℝ} (hG : Valid G) (hcap : ∀ z, ‖G z‖ ≤ C)
    (hm : marginal G = offset μ (f p b)) :
    HasDerivAt (fun t => F p μ (√t) b)
      (-π * ∫ x, x^2 * f p 1 x * kernel G ((a*x)^2)) (a^2) := by
  let H := fun r x : ℝ => f p 1 x * primitive G (r*x^2)
  let D := fun r x : ℝ => -π * (x^2 * f p 1 x * kernel G (r*x^2))
  have hc : Continuous (primitive G) := continuous_iff_continuousAt.mpr
    (fun r => (prim_diff hG.cont r).continuousAt)
  have hf := f_cont hp 1
  have hk := kernel_cont hG.cont
  have hm' (r : ℝ) : AEStronglyMeasurable (H r) volume := by unfold H;fun_prop
  have hd' : AEStronglyMeasurable (D (a^2)) volume := by unfold D;fun_prop
  have hi : Integrable (H (a^2)) := by
    obtain ⟨B,hB⟩ := hG.nice.bound
    refine ((f_one_int hp).norm.mul_const B).mono' (hm' _) ?_
    filter_upwards with x
    unfold H
    rw [norm_mul,← mul_pow,← marginal_primitive hG]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hd : ∀ᵐ x : ℝ, ∀ r ∈ Metric.ball (a^2) 1,
      HasDerivAt (fun t => H t x) (D r x) r := by
    refine Eventually.of_forall fun x r _ => ?_
    convert ((prim_diff hG.cont (r*x^2)).comp r
      ((hasDerivAt_id' r).mul_const (x^2))).const_mul (f p 1 x) using 1
    unfold D
    ring
  have hbound : ∀ᵐ x : ℝ, ∀ r ∈ Metric.ball (a^2) 1, ‖D r x‖ ≤ π * (‖x^2 * f p 1 x‖ * C) := by
    refine Eventually.of_forall fun x r _ => ?_
    unfold D
    rw [norm_mul,norm_neg,Real.norm_of_nonneg pi_pos.le,norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcap _) (norm_nonneg _)) pi_pos.le
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := H) (F' := D)
    zero_lt_one (Eventually.of_forall hm') hi hd' hbound
    (((secondMoment_integrable hp).norm.mul_const C).const_mul π) hd
  have he : (∫ x, D (a^2) x) = -π * ∫ x, x^2 * f p 1 x * kernel G ((a*x)^2) := by
    simp only [D,mul_pow,integral_const_mul]
  rw [← he]
  apply h.2.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (sq_pos_of_pos ha)] with r hr
  rw [displaced_tail (Real.sqrt_pos.mpr hr) hG hm,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold H
  rw [mul_left_comm,← projection_radius hG.rad,marginal_primitive hG,mul_pow, Real.sq_sqrt hr.le]

theorem physical_partial (hp : 2 < p) (hν : RadialRemainder ν)
    (hv : ∀ i, 0 < v i) (ha : 0 < a) (hb : 0 < b)
    (hm : marginal (etaDensity p ν v b) = offset μ (f p b)) :
    Integrable (fun u => physical p ν v (a*u) b) (radialLaw (1/p)) ∧
    partialF p μ a b = -(2*π*a) * ((sigma (1/p))^2 *
      ∫ u, physical p ν v (a*u) b ∂radialLaw (1/p)) := by
  have hq := Overlap.reciprocal hp
  have hG := (eta_valid hν.rotational hp hb hv).1
  have h := radius_average hq ha hG (eta_bound hp hb hv)
  rw [one_div_one_div] at h
  have he : (fun u => physical p ν v (a*u) b) =ᵐ[radialLaw (1/p)]
      (fun u => convolve (vector p (a*u)) (etaDensity p ν v b) 0) := by
    filter_upwards [Arc.Fourier.LobeFamily.law_range hq] with u hu
    exact pair_as_eta hν.rotational hp (mul_pos ha hu.1) hb hv
  exact ⟨h.1.congr he.symm,by rw [(displaced_partial hp ha hb hG hm).2,h.2,integral_congr_ae he]⟩

/-- Partial differentiation in the squared first coefficient. -/
theorem radius_derivative (hp : 2 < p) (hν : RadialRemainder ν)
    (hv : ∀ i, 0 < v i) (ha : 0 < a) (hb : 0 < b)
    (hm : marginal (etaDensity p ν v b) = offset μ (f p b)) :
    HasDerivAt (fun t => F p μ (√t) b)
      (-(π*(sigma (1/p))^2) * ∫ u, physical p ν v (a*u) b ∂radialLaw (1/p)) (a^2) := by
  have hG := (eta_valid hν.rotational hp hb hv).1
  have he := (physical_partial hp hν hv ha hb hm).2
  rw [(displaced_partial hp ha hb hG hm).2] at he
  have hne : 0 < 2 * π * a := by positivity
  have hr := mul_left_cancel₀ (neg_ne_zero.mpr hne.ne') he
  apply (derivative_by_radius hp ha hG (eta_bound hp hb hv) hm).congr_deriv
  rw [hr]
  ring

theorem eta_deriv (hp : 2 < p) (hν : RadialRemainder ν)
    (hv : ∀ i, 0 < v i) (ha : 0 < a) (hb : 0 < b)
    (hm : marginal (etaDensity p ν v b) = offset μ (f p b)) :
    HasDerivAt (fun u => F p μ u b) (partialF p μ a b) a := by
  have h := (radius_derivative hp hν hv ha hb hm).comp (h := fun x : ℝ => x^2) a
    ((hasDerivAt_id' a).pow 2)
  rw [(physical_partial hp hν hv ha hb hm).2]
  have hh : HasDerivAt (fun r => F p μ (√(r^2)) b) (-(2*π*a) * ((sigma (1/p))^2 *
      ∫ u, physical p ν v (a*u) b ∂radialLaw (1/p))) a := by
    apply h.congr_deriv
    norm_num
    ring
  apply hh.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ha] with r hr
  rw [Real.sqrt_sq hr.le]

theorem eta_chord (hp : 2 < p) (hν : RadialRemainder ν)
    (hv : ∀ i, 0 < v i) (hm : ∀ b, 0 < b → marginal (etaDensity p ν v b) = offset μ (f p b))
    (ha : 0 < a) (hb : 0 < b) {u : ℝ} (hu : 0 < u) :
    ∃ z ∈ uIcc a u, F p μ u b - F p μ a b = partialF p μ z b * (u-a) := by
  have h (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
      ∃ z ∈ Icc x y, F p μ y b - F p μ x b = partialF p μ z b * (y-x) := by
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun r => F p μ r b)
      (fun r => partialF p μ r b) hxy
      (fun r hr => (eta_deriv hp hν hv (hx.trans_le hr.1) hb (hm _ hb)).continuousAt.continuousWithinAt)
      (fun r hr => eta_deriv hp hν hv (hx.trans hr.1) hb (hm _ hb))
    exact ⟨z, Ioo_subset_Icc_self hz, ((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he).symm⟩
  rcases lt_trichotomy a u with hlt|rfl|hlt
  · rw [uIcc_of_le hlt.le]
    exact h a u ha hlt
  · exact ⟨a,left_mem_uIcc,by ring⟩
  rw [uIcc_of_ge hlt.le]
  obtain ⟨z,hz,he⟩ := h u a hu hlt
  exact ⟨z,hz,by linarith⟩


theorem balanced_physical (hp : 2 < p) (hν : RadialRemainder ν)
    (hv : ∀ i, 0 < v i ∧ v i ≤ c₀)
    (hm : ∀ b, 0 < b → marginal (etaDensity p ν v b) = offset μ (f p b))
    (A B δ : ℝ) (hα : 0 < A-δ) (hβ : 0 < B+δ) :
    IntegrableOn (PairKernel.gain (physical p ν v) (√(A-δ)) (√(B+δ))) (Ioo 0 1)
      (radialLaw (1/p)) ∧
    HasDerivAt (fun r => F p μ (√(A-r)) (√(B+r)))
      ((π*(sigma (1/p))^2) * ∫ u in Ioo (0:ℝ) 1,
        PairKernel.gain (physical p ν v) (√(A-δ)) (√(B+δ)) u ∂radialLaw (1/p)) δ := by
  have ha := Real.sqrt_pos.mpr hα
  have hb := Real.sqrt_pos.mpr hβ
  have hq := Overlap.reciprocal hp
  have hv₀ := fun i => (hv i).1
  obtain ⟨hi,hei⟩ := physical_partial hp hν hv₀ ha hb (hm _ hb)
  obtain ⟨hj,hej⟩ := physical_partial hp hν hv₀ hb ha (hm _ ha)
  have hpr : PairKernel.StrictProfile (physical p ν v) c₀ := fixed_profile hp hν hv
  have he : PairKernel.gain (physical p ν v) (√(A-δ)) (√(B+δ)) =ᵐ[radialLaw (1/p)]
      (fun u => physical p ν v (√(A-δ)*u) (√(B+δ)) -
         physical p ν v (√(B+δ)*u) (√(A-δ))) := by
    filter_upwards [Arc.Fourier.LobeFamily.law_range hq] with u hu
    unfold PairKernel.gain
    rw [hpr.swap _ _ ha (mul_pos hb hu.1)]
  constructor
  · exact ((hi.sub hj).congr he.symm).integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem (Arc.Fourier.LobeFamily.law_range hq),
    integral_congr_ae he, integral_sub hi hj]
  have h := path_deriv (G := F p μ) (H := partialF p μ) (F_swap μ hp) (fun {_ _} ha hb => eta_deriv hp hν hv₀ ha hb (hm _ hb))
    (fun a {_} hb => partial_cont μ hp a hb) (fun {_ _} ha hb {_} hu => eta_chord hp hν hv₀ hm ha hb hu)
    (((hasDerivAt_id' δ).const_sub A).sqrt hα.ne')
    (((hasDerivAt_id' δ).const_add B).sqrt hβ.ne') ha hb
  convert h using 1
  dsimp only
  rw [hei,hej]
  field_simp
  ring

theorem normalized_scale {n : ℕ} (hp : 2 < p) (a : E (n+1)) :
    TwoClasses.A p a / (2*Overlap.J p) = Layers.factor p n * sectionVol p a := 
  Layers.density_scale hp a

/-- At any point with positive coefficients, identify both representations of the
normalised section. The second equality is differentiated in derivative_by_radius. -/
theorem path_density_chain {n : ℕ} (hp : 2 < p) (hν : RadialRemainder ν)
    {x : E (n+2)} (hx : ‖x‖ = 1) {i j : Fin (n+2)} (hij : i ≠ j)
    (hv : ∀ k, 0 < v k)
    (hm : ∀ b, 0 < b → marginal (etaDensity p ν v b) =
      offset (remainder p (tail x i j)) (f p b)) {δ : ℝ}
    (hα : 0 < (x i)^2-δ) (hβ : 0 < (x j)^2+δ) :
    let a := √((x i)^2-δ)
    let b := √((x j)^2+δ)
    let μ := remainder p (tail x i j)
    TwoClasses.A p (balance x i j δ) / (2*Overlap.J p) = F p μ a b ∧
    F p μ a b = 2*π * ∫ z, f p 1 z *
      (∫ t in Ioi |a*z|, t * etaDensity p ν v b (pt t 0)) := by
  dsimp only
  letI := remainder_prob hp (tail x i j)
  constructor
  · rw [normalized_scale hp,rotated_density hp hx hij hα hβ,
      mul_inv_cancel_left₀ (Layers.factor_pos hp _).ne']
  have hb := Real.sqrt_pos.mpr hβ
  exact (displaced_partial hp (Real.sqrt_pos.mpr hα) hb
    (eta_valid hν.rotational hp hb hv).1 (hm _ hb)).1
theorem path_normalized {n : ℕ} (hp : 2 < p) (hν : RadialRemainder ν)
    {x : E (n+2)} (hx : ‖x‖ = 1) {i j : Fin (n+2)} (hij : i ≠ j)
    (hv : ∀ k, 0 < v k ∧ v k ≤ c₀)
    (hm : ∀ b, 0 < b → marginal (etaDensity p ν v b) =
      offset (remainder p (tail x i j)) (f p b)) {δ : ℝ}
    (hα : 0 < (x i)^2-δ) (hβ : 0 < (x j)^2+δ) :
    HasDerivAt (fun t => TwoClasses.A p (balance x i j t))
      ((2*π*Overlap.J p*(sigma (1/p))^2) * ∫ u in Ioo (0:ℝ) 1,
        PairKernel.gain (physical p ν v) (√((x i)^2-δ)) (√((x j)^2+δ)) u ∂radialLaw (1/p)) δ := by
  letI := remainder_prob hp (tail x i j)
  have h := (balanced_physical hp hν hv hm _ _ _ hα hβ).2
  have he : (fun t => TwoClasses.A p (balance x i j t)) =ᶠ[𝓝 δ]
      (fun t => 2*Overlap.J p * F p (remainder p (tail x i j)) (√((x i)^2-t)) (√((x j)^2+t))) := by
    have h₁ : ∀ᶠ t in 𝓝 δ, 0 < (x i)^2 - t :=
      (continuous_const.sub continuous_id).continuousAt.eventually (lt_mem_nhds hα)
    have h₂ : ∀ᶠ t in 𝓝 δ, 0 < (x j)^2 + t :=
      (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds hβ)
    filter_upwards [h₁,h₂] with t ht ht'
    have hJ := (c_pos hp).ne'
    have hJ' : 2*Overlap.J p ≠ 0 := fun h => hJ (by rw [c,h,inv_zero])
    rw [mul_comm (2*Overlap.J p),← div_eq_iff hJ']
    exact (path_density_chain hp hν hx hij (fun i => (hv i).1) hm ht ht').1
  apply ((h.const_mul (2*Overlap.J p)).congr_of_eventuallyEq he).congr_deriv
  ring

theorem exact_radial {n : ℕ} (hp : 2 < p) : RadialInput n p := by
  match n with
  | 0 => intro a _ _ i; exact Fin.elim0 i
  | 1 => intro a _ _ i j hij; exact (hij (Subsingleton.elim _ _)).elim
  | n+2 =>
    intro x hx hx' i j hij _ hs
    obtain ⟨ν,m,v,hν,hR,hv,hm⟩ := split_spatial hp hx' hij hs
    letI := hν
    letI := remainder_prob hp (tail x i j)
    have hq := Overlap.reciprocal hp
    letI := Arc.Fourier.LobeFamily.probability hq
    let C := (Layers.factor p (n+1))⁻¹ * (π*(sigma (1/p))^2)
    have hpos : 0 < C := by
      have hq' := hq.1
      have hs : 0 < sigma (1/p) := Real.sqrt_pos.mpr (div_pos
        (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos hq'))
      exact mul_pos (inv_pos.mpr (Layers.factor_pos hp _)) (mul_pos Real.pi_pos (sq_pos_of_pos hs))
    have hmass : 0 < radialLaw (1/p) (Ioo 0 1) := by
      rw [radialLaw,← Measure.restrict_apply_univ,
        Measure.restrict_eq_self_of_ae_mem (Arc.Fourier.LobeFamily.law_range hq),measure_univ]
      exact zero_lt_one
    have aux (δ : ℝ) (hδ : δ ∈ Ico 0 (halfGap x i j)) (hβ : 0 < (x j)^2 + δ) :
        0 < (x i)^2 - δ := by
      have h := hδ.2
      unfold halfGap at h
      linarith
    refine ⟨physical p ν v,radialLaw (1/p),C,fixed_profile hp hR hv,hmass,hpos,?_,?_⟩
    · intro δ hδ hβ
      exact (balanced_physical hp hR hv hm _ _ _ (aux δ hδ hβ) hβ).1
    intro δ hδ hβ
    have hα := aux δ hδ hβ
    have h := path_normalized hp hR hx hij hv hm hα hβ
    have he : (fun t => sectionVol p (balance x i j t)) =
        (fun t => (Layers.factor p (n+1))⁻¹ *
          (TwoClasses.A p (balance x i j t)/(2*Overlap.J p))) := by
      funext t
      rw [normalized_scale hp,inv_mul_cancel_left₀ (Layers.factor_pos hp _).ne']
    rw [he]
    apply ((h.div_const (2*Overlap.J p)).const_mul (Layers.factor p (n+1))⁻¹).congr_deriv
    have hJ := (c_pos hp).ne'
    have hJ' : 2*Overlap.J p ≠ 0 := fun h => hJ (by rw [c,h,inv_zero])
    have hJ₀ : Overlap.J p ≠ 0 := right_ne_zero_of_mul hJ'
    unfold C gainAt
    field_simp

end Lp.Space
end
