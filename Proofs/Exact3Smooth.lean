import Restore3Geometry
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Space
open Layers
variable {F G : E 3 → ℝ} {p r a b R C : ℝ} {m : ℕ} {v : Fin m → ℝ}
section SmoothWidths
open Width
variable {k : ℕ} {ν : Measure (E 3)} [IsProbabilityMeasure ν]

def smoothDensity3 (R C : ℝ) (k : ℕ) (z : E 3) :=
  C/(2*π) * exp (-(‖z‖/R)^k)

theorem smooth_density_anti (hR : 0 < R) (hC : 0 < C) (k : ℕ) :
    (∀ z, 0 ≤ smoothDensity3 R C k z) ∧ RadialAnti (smoothDensity3 R C k) := by
  constructor
  · intro z
    unfold smoothDensity3
    positivity
  intro x y _ h
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ C/(2*π))
  exact Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀
    (div_nonneg (norm_nonneg _) hR.le) (div_le_div_of_nonneg_right h hR.le) k))

theorem smooth_density_profile (hR : 0 < R) (hC : 0 < C) (k : ℕ) (x : ℝ) :
    tailProfile (smoothDensity3 R C k) (x^2) = radialMarginal R C k x := by
  have hr := (smooth_density_anti hR hC k).2.radial
  rw [tailProfile,← projection hr,projection_radius hr,radialMarginal,
    ← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only [smoothDensity3]
  have hr' := (abs_nonneg x).trans (le_of_lt hr)
  rw [axis_norm _ hr']
  have := Real.pi_pos
  field_simp

theorem physical_width_path (hp : 2 < p) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ i, 0 < v i) (hR : 0 < R) (hC : 0 < C) (hk : 2 ≤ k) (he : Even k)
    (hν : ν = densityLaw (smoothDensity3 R C k)) :
    (fun s => sumDensity p ν v (a*exp (-s)) (b*exp s) 0) =
      widthPath p a b v (radialMarginal R C k) := by
  obtain ⟨hn,hd⟩ := smooth_density_anti hR hC k
  have hs : RadialRemainder ν := Or.inr ⟨_,hn,hd,hν⟩
  have hm := represented_marginal (μ := ν) hn hd hν
  obtain ⟨M,h⟩ := radial_bounded hR hC hk he
  letI := remainder_prob hp v
  have hi : Integrable (radialMarginal R C k) := by
    simpa only [smooth_density_profile hR hC] using hm.integ
  funext s
  let u := a*exp (-s)
  have hu : 0 < u := mul_pos ha (exp_pos _)
  have hu' : a*b/u = b*exp s := by unfold u;rw [exp_neg];field_simp
  have hsign (z : ℝ) : signed p u (offset (remainder p v) (radialMarginal R C k)) z =
      offset (addLaw (firstCoord ν) (remainder p v)) (d p u) z := by
    rw [signed_move _ hp hu hi h.smooth.cont.measurable h.val,
      hm.offset_law _ ⟨d_cont hp u,_,d_norm hp u⟩]
    simp only [smooth_density_profile hR hC]
  rw [sumDensity_origin hs.rotational hp hu (mul_pos hb (exp_pos _)) hv,
    K_swap _ hp hu (mul_pos hb (exp_pos _)),widthPath,← hu',
    div_eq_iff (by positivity : 2*π ≠ 0),mul_comm (smoothRay _ _ _ _ _),
    ← inserted_smooth hp hu (mul_pos ha hb) hv h]
  unfold PairKernel.ray inserted K
  simp_rw [hsign]

/-- The value π K(0) in the common half-width measure of the manuscript. -/
theorem physical_width_value (hp : 2 < p) (hb : 0 < b) (hle : b ≤ a)
    (hv : ∀ i, 0 < v i ∧ v i ≤ a) (hR : 0 < R) (hC : 0 < C) (hk : 2 ≤ k) (he : Even k)
    (hν : ν = densityLaw (smoothDensity3 R C k)) :
    π * sumDensity p ν v a b 0 =
      ∫ x, ratio p a b x.1 * (∏ i, ratio p a (v i) (x.2.2 i)) *
        H (radialMarginal R C k) x.2.1 x.1 (widths Finset.univ x.2.2) ∂commonWidths m p a := by
  obtain ⟨M,h⟩ := radial_bounded hR hC hk he
  have hf := h.widthPath_scaled hp hb hle hv 0
  rw [← physical_width_path hp (hb.trans_le hle) hb (fun i => (hv i).1) hR hC hk he hν] at hf
  simpa only [expWidths,widthWeight,ratios,neg_zero,exp_zero,one_mul,mul_one] using hf

theorem physical_width_derivative (hp : 2 < p) (hb : 0 < b) (hle : b ≤ a)
    (hv : ∀ i, 0 < v i ∧ v i ≤ a) (hR : 0 < R) (hC : 0 < C) (hk : 2 ≤ k) (he : Even k)
    (hν : ν = densityLaw (smoothDensity3 R C k)) :
    π * deriv (fun s => sumDensity p ν v (a*exp (-s)) (b*exp s) 0) 0 =
      ∫ z, ∫ x, contribution Finset.univ (radialMarginal R C k) (ratio p a b)
        (fun i => ratio p a (v i)) z x ∂productLaw m p a ∂law p a := by
  rw [physical_width_path hp (hb.trans_le hle) hb (fun i => (hv i).1) hR hC hk he hν]
  exact (widthintegral hp hb hle hv hR hC hk he).2

theorem physical_width_lower (hp : 2 < p) (hb : 0 < b) (hle : b ≤ a)
    (hv : ∀ i, 0 < v i ∧ v i ≤ a) (hR : 0 < R) (hC : 0 < C) (hk : 2 ≤ k) (he : Even k)
    (hν : ν = densityLaw (smoothDensity3 R C k)) :
    let L := ∫ z, ∫ x, exchanged Finset.univ (radialMarginal R C k) (ratio p a b)
      (fun i => ratio p a (v i)) z x ∂productLaw m p a ∂law p a
    0 ≤ L ∧ L ≤ π * deriv (fun s => sumDensity p ν v (a*exp (-s)) (b*exp s) 0) 0 := by
  dsimp only
  rw [physical_width_derivative hp hb hle hv hR hC hk he hν]
  exact widthintegral_lower hp hb hle hv hR hC hk he

theorem physical_comparison (hp : 2 < p) (hr : 0 < r) (ha : 0 < a)
    (hv : ∀ i, 0 < v i ∧ v i ≤ a) (hsize : r ≤ a^2) (hab : a ≤ b)
    (hR : 0 < R) (hC : 0 < C) (hk : 2 ≤ k) (he : Even k)
    (hν : ν = densityLaw (smoothDensity3 R C k)) :
    sumDensity p ν v b (r/b) 0 ≤ sumDensity p ν v a (r/a) 0 := by
  obtain ⟨M,h⟩ := radial_bounded hR hC hk he
  let f := smoothRay p r v (radialMarginal R C k)
  have hd (x : ℝ) (hx : a ≤ x) : DifferentiableAt ℝ f x :=
    (h.ray_deriv hp (ha.trans_le hx) hr (fun i => (hv i).1)).differentiableAt
  have hv' (x : ℝ) (hx : a ≤ x) (i : Fin m) :=
    And.intro (hv i).1 ((hv i).2.trans hx)
  have hle (x : ℝ) (hx : a ≤ x) : r/x ≤ x :=
    (div_le_iff₀ (ha.trans_le hx)).mpr (by nlinarith)
  have hxval (x : ℝ) (hx : a ≤ x) : sumDensity p ν v x (r/x) 0 = f x := by
    have hx₀ := ha.trans_le hx
    have heq := h.widthPath_scaled hp (div_pos hr hx₀) (hle x hx) (hv' x hx) 0
    apply mul_left_cancel₀ Real.pi_ne_zero
    rw [physical_width_value hp (div_pos hr hx₀) (hle x hx) (hv' x hx) hR hC hk he hν]
    simpa only [widthPath,mul_div_cancel₀ _ hx₀.ne',neg_zero,exp_zero,mul_one,
      expWidths,widthWeight,ratios,one_mul,f] using heq.symm
  have hanti : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx).1).differentiableWithinAt
    intro x hx
    rw [interior_Icc] at hx
    have hx₀ := ha.trans hx.1
    have hvx := hv' x hx.1.le
    have hlow := physical_width_lower hp (div_pos hr hx₀) (hle x hx.1.le)
      hvx hR hC hk he hν
    have hnonneg := hlow.1.trans hlow.2
    rw [physical_width_path hp hx₀ (div_pos hr hx₀) (fun i => (hv i).1)
      hR hC hk he hν, ← widthPath_to_ray hx₀ p r v _ (hd x hx.1.le)] at hnonneg
    by_contra! hpos
    exact hnonneg.not_gt (mul_neg_of_neg_of_pos
      (neg_lt_zero.mpr (mul_pos Real.pi_pos hx₀)) hpos)
  rw [hxval b hab,hxval a le_rfl]
  exact hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
end SmoothWidths

variable {k : ℕ}

def spatialKernel (R : ℝ) (k : ℕ) (z : E 3) := exp (-(‖z‖/R)^k)

def spatialMajor (R : ℝ) (z : E 3) := exp 1 * exp (-(R^2)⁻¹ * ‖z‖^2)

theorem spatialMajor_integrable (hR : 0 < R) : Integrable (spatialMajor R) := by
  have hi := integrable_fun_norm_addHaar (volume : Measure (E 3))
    (f := fun r => exp (-(R^2)⁻¹ * r^2))
  norm_num [smul_eq_mul] at hi
  have hh := integrableOn_rpow_mul_exp_neg_mul_sq (show 0 < (R^2)⁻¹ by positivity)
    (show (-1:ℝ) < 2 by norm_num)
  unfold spatialMajor
  simpa only [neg_mul] using
    (hi.mpr (by simpa only [Real.rpow_two,neg_mul] using hh)).const_mul (exp 1)

theorem spatialKernel_bound (hR : 0 < R) (hk : 2 ≤ k) (z : E 3) :
    ‖spatialKernel R k z‖ ≤ spatialMajor R z := by
  have he : (‖z‖/R)^2 ≤ 1 + (‖z‖/R)^k := by
    rcases le_total (‖z‖/R) 1 with hl|hl
    · exact (pow_le_one₀ (by positivity) hl).trans (le_add_of_nonneg_right (by positivity))
    exact (pow_le_pow_right₀ hl hk).trans (le_add_of_nonneg_left zero_le_one)
  rw [spatialKernel,Real.norm_of_nonneg (exp_pos _).le,spatialMajor,← exp_add,exp_le_exp,
    show -(R^2)⁻¹*‖z‖^2 = -(‖z‖/R)^2 by ring]
  linarith

theorem spatialKernel_int (hR : 0 < R) (hk : 2 ≤ k) : Integrable (spatialKernel R k) :=
  (spatialMajor_integrable hR).mono'
    (show Continuous (spatialKernel R k) by unfold spatialKernel;fun_prop).aestronglyMeasurable
    (Eventually.of_forall (spatialKernel_bound hR hk))

theorem spatial_mass_pos (hR : 0 < R) (hk : 2 ≤ k) : 0 < ∫ z, spatialKernel R k z := by
  have hp (z : E 3) : 0 < spatialKernel R k z := exp_pos _
  apply (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (fun z => (hp z).le)) (spatialKernel_int hR hk)).mpr
  rw [show Function.support (spatialKernel R k) = Set.univ from
    Set.eq_univ_of_forall fun z => (hp z).ne']
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

def marginalConstant (R : ℝ) (k : ℕ) := (2*π) / ∫ z, spatialKernel R k z

theorem marginalConstant_pos (hR : 0 < R) (hk : 2 ≤ k) : 0 < marginalConstant R k :=
  div_pos (by positivity) (spatial_mass_pos hR hk)

def spatialLaw (R : ℝ) (k : ℕ) := densityLaw (smoothDensity3 R (marginalConstant R k) k)

theorem spatial_probability (hR : 0 < R) (hk : 2 ≤ k) :
    IsProbabilityMeasure (spatialLaw R k) := by
  let C := marginalConstant R k
  have hi : Integrable (smoothDensity3 R C k) := (spatialKernel_int hR hk).const_mul (C/(2*π))
  have hn := (smooth_density_anti hR (marginalConstant_pos hR hk) k).1
  have he : (∫ z, smoothDensity3 R C k z) = 1 := by
    change (∫ z, (C/(2*π)) * spatialKernel R k z) = _
    rw [integral_const_mul]
    unfold C marginalConstant
    have := spatial_mass_pos hR hk
    field_simp
  constructor
  rw [spatialLaw,densityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),he,ENNReal.ofReal_one]

theorem spatial_tendsto (hR : 0 < R) (hF : Continuous F) (hB : ∃ M, ∀ z, ‖F z‖ ≤ M) :
    Tendsto (fun n => ∫ z, spatialKernel R (Ramps.exponent n) z * F z) atTop
      (𝓝 (∫ z in Metric.ball (0:E 3) R, F z)) := by
  obtain ⟨M,hM⟩ := hB
  rw [← integral_indicator measurableSet_ball]
  apply tendsto_integral_of_dominated_convergence (fun z => spatialMajor R z * M)
  · intro n
    exact ((show Continuous (spatialKernel R (Ramps.exponent n)) by unfold spatialKernel;fun_prop).mul
      hF).aestronglyMeasurable
  · exact (spatialMajor_integrable hR).mul_const _
  · intro n
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul (spatialKernel_bound hR (Ramps.exponent_ge n) z) (hM z) (norm_nonneg _)
      (by unfold spatialMajor;positivity)
  have hs : ∀ᵐ z ∂volume, z ∉ Metric.sphere (0:E 3) R :=
    by simpa only [ae_iff,not_not] using Measure.addHaar_sphere volume (0:E 3) R
  filter_upwards [hs] with z hz
  rw [Metric.mem_sphere,dist_zero_right] at hz
  rcases lt_or_gt_of_ne hz with hl|hl
  · rw [Set.indicator_of_mem (show z ∈ Metric.ball (0:E 3) R by
      rwa [Metric.mem_ball,dist_zero_right])]
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg z) hR.le)
      ((div_lt_one hR).mpr hl)).comp Ramps.exponent_limit
    simpa only [Function.comp_def,neg_zero,exp_zero,one_mul,spatialKernel] using
      h.neg.rexp.mul_const (F z)
  rw [Set.indicator_of_notMem (show z ∉ Metric.ball (0:E 3) R by
    rw [Metric.mem_ball,dist_zero_right];exact not_lt.mpr hl.le)]
  have h := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hR).mpr hl)).comp Ramps.exponent_limit
  simpa only [Function.comp_def,zero_mul,spatialKernel] using
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)).mul_const (F z)

theorem ball_volume_pos (hR : 0 < R) : 0 < volume.real (Metric.ball (0:E 3) R) :=
  ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
    (Metric.nonempty_ball.mpr hR)).ne' (measure_ball_lt_top).ne

/-- Weak convergence on all bounded continuous three-dimensional test functions. -/
theorem spatial_weak_limit (hR : 0 < R) (hF : Continuous F) (hB : ∃ M, ∀ z, ‖F z‖ ≤ M) :
    Tendsto (fun n => ∫ z, F z ∂spatialLaw R (Ramps.exponent n)) atTop
      (𝓝 ((∫ z in Metric.ball (0:E 3) R, F z) / volume.real (Metric.ball (0:E 3) R))) := by
  have hmass := spatial_tendsto (F := fun _ => 1) hR continuous_const
    ⟨1,fun _ => by simp⟩
  simp only [mul_one,setIntegral_const,smul_eq_mul] at hmass
  refine ((spatial_tendsto hR hF hB).div hmass (ball_volume_pos hR).ne').congr' (Eventually.of_forall fun n => ?_)
  obtain ⟨hn,hd⟩ := smooth_density_anti hR
    (marginalConstant_pos hR (Ramps.exponent_ge n)) (Ramps.exponent n)
  change (∫ z, spatialKernel R (Ramps.exponent n) z * F z) /
      (∫ z, spatialKernel R (Ramps.exponent n) z) =
    ∫ z, F z ∂spatialLaw R (Ramps.exponent n)
  rw [spatialLaw,densityLaw,integral_withDensity_eq_integral_toReal_smul hd.meas.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hn _),smul_eq_mul,smoothDensity3,mul_assoc]
  rw [integral_const_mul]
  unfold marginalConstant spatialKernel
  have := Real.pi_pos
  have := spatial_mass_pos hR (Ramps.exponent_ge n)
  field_simp

end Lp.Space

