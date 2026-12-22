import Exact3Smooth
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Space
open Layers
variable {F G H : E 3 → ℝ}

theorem integral_average (hf : RadialAnti F) (hn : ∀ z, 0 ≤ F z)
    (hi : Integrable F) (hg : Valid G) :
    ENNReal.ofReal (average (densityLaw F) G 0) =
      ∫⁻ t : ℝ, densityLaw G {z | t ∈ Ioo 0 (F z)} := by
  let D := fun (z : E 3) (t : ℝ) =>
    (Ioo 0 (F z)).indicator (fun _ => ENNReal.ofReal (G z)) t
  have hd : Measurable (Function.uncurry D) := by
    have hs : MeasurableSet {w : E 3 × ℝ | 0 < w.2 ∧ w.2 < F w.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (hf.meas.comp measurable_fst))
    exact (hg.cont.measurable.comp measurable_fst).ennreal_ofReal.indicator hs
  have hs (t : ℝ) : MeasurableSet {z | t ∈ Ioo 0 (F z)} :=
    (measurableSet_lt measurable_const measurable_const).inter
      (measurableSet_lt measurable_const hf.meas)
  have h₁ (t : ℝ) : densityLaw G {z | t ∈ Ioo 0 (F z)} = ∫⁻ z, D z t := by
    rw [densityLaw,withDensity_apply _ (hs t),← lintegral_indicator (hs t)]
    rfl
  have h₂ (z : E 3) : (∫⁻ t, D z t) = ENNReal.ofReal (F z * G z) := by
    unfold D
    rw [lintegral_indicator measurableSet_Ioo,setLIntegral_const,Real.volume_Ioo,
      sub_zero,ENNReal.ofReal_mul (hn z),mul_comm]
  have h₃ : average (densityLaw F) G 0 = ∫ z, F z * G z := by
    rw [average,densityLaw,integral_withDensity_eq_integral_toReal_smul
      hf.meas.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with z
    rw [ENNReal.toReal_ofReal (hn z),smul_eq_mul,zero_sub,hg.rad (-z) z (norm_neg _)]
  obtain ⟨C,hC⟩ := hg.bound
  have hi' : Integrable (fun z => F z * G z) := by
    apply (hi.norm.mul_const C).mono' (hf.meas.mul hg.cont.measurable).aestronglyMeasurable
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  rw [h₃,ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall
    fun z => mul_nonneg (hn z) (hg.nn z))]
  simp_rw [h₁,← h₂]
  exact lintegral_lintegral_swap hd.aemeasurable

theorem superlevel_compare (hf : RadialAnti F) (hg : Valid G) (hh : Valid H)
    (hu : (∫ z, G z) = ∫ z, H z)
    (hball : ∀ R : ℝ, 0 < R →
      (∫ z in Metric.ball (0:E 3) R, G z) ≤ ∫ z in Metric.ball (0:E 3) R, H z)
    (t : ℝ) :
    densityLaw G {z | t ∈ Ioo 0 (F z)} ≤ densityLaw H {z | t ∈ Ioo 0 (F z)} := by
  let S := {z | t ∈ Ioo 0 (F z)}
  have hs : MeasurableSet S :=
    (measurableSet_lt (show Measurable (fun _ : E 3 => (0:ℝ)) from measurable_const) (show Measurable (fun _ : E 3 => t) from measurable_const)).inter
      (measurableSet_lt measurable_const hf.meas)
  rw [densityLaw_set hg hs,densityLaw_set hh hs]
  apply ENNReal.ofReal_le_ofReal
  have hinit (x y : E 3) (hx : 0 < ‖x‖) (hxy : ‖x‖ ≤ ‖y‖) (hy : y ∈ S) : x ∈ S :=
    ⟨hy.1, hy.2.trans_le (hf x y hx hxy)⟩
  let T := (fun z : E 3 => ‖z‖) '' S
  have ha : ∀ᵐ z : E 3, z ≠ 0 := by simp [ae_iff]
  by_cases hT : BddAbove T
  · by_cases he : T.Nonempty
    · let R := sSup T
      have hR : ∀ᵐ z : E 3, z ∉ Metric.sphere (0:E 3) R :=
        by simpa only [ae_iff,not_not] using Measure.addHaar_sphere volume (0:E 3) R
      have heq : S =ᵐ[volume] Metric.ball (0:E 3) R := by
        filter_upwards [ha,hR] with z hz hz'
        apply propext
        change z ∈ S ↔ z ∈ Metric.ball (0:E 3) R
        rw [Metric.mem_ball,dist_zero_right]
        rw [Metric.mem_sphere,dist_zero_right] at hz'
        constructor
        · intro h
          exact (le_csSup hT (show ‖z‖ ∈ T from ⟨z,h,rfl⟩)).lt_of_ne hz'
        intro h
        obtain ⟨_,⟨w,hw,rfl⟩,hw'⟩ := exists_lt_of_lt_csSup he h
        exact hinit _ _ (norm_pos_iff.mpr hz) hw'.le hw
      rw [setIntegral_congr_set heq,setIntegral_congr_set heq]
      rcases lt_or_ge 0 R with hr|hr
      · exact hball R hr
      rw [Metric.ball_eq_empty.mpr hr];simp
    have hs' : S = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => he ⟨_,z,hz,rfl⟩
    rw [hs'];simp
  have heq : S =ᵐ[volume] (Set.univ : Set (E 3)) := by
    filter_upwards [ha] with z hz
    obtain ⟨_,⟨w,hw,rfl⟩,hw'⟩ := not_bddAbove_iff.mp hT ‖z‖
    exact propext ⟨fun _ => trivial, fun _ => hinit _ _ (norm_pos_iff.mpr hz) hw'.le hw⟩
  rw [setIntegral_congr_set heq,setIntegral_congr_set heq,setIntegral_univ,setIntegral_univ,hu]

variable {p r a b R C : ℝ} {m : ℕ} {v : Fin m → ℝ}

def ballWeight (R C : ℝ) := (Metric.ball (0:E 3) R).indicator (fun _ => C)

theorem ball_weight_anti (R : ℝ) (hC : 0 < C) :
    RadialAnti (ballWeight R C) ∧ ∀ z, 0 ≤ ballWeight R C z := by
  unfold ballWeight
  constructor
  · intro u v _ h
    simp only [indicator,Metric.mem_ball,dist_zero_right]
    split_ifs <;> linarith
  intro z
  simp only [indicator]
  split_ifs <;> linarith

theorem ball_profile (hR : 0 < R) (C x : ℝ) :
    tailProfile (ballWeight R C) (x^2) = π*C * Ramps.ramp (R^2) (x^2) := by
  have he : Set.EqOn (kernel (ballWeight R C)) ((Iio (R^2)).indicator (fun _ => C))
      (Ioi (x^2)) := by
    intro u hu
    have hu' := (sq_nonneg x).trans (le_of_lt hu)
    simp only [kernel,ballWeight,indicator,Metric.mem_ball,dist_zero_right,norm_axis,
      Real.sqrt_lt hu' hR.le,mem_Iio]
  rw [tailProfile,setIntegral_congr_fun measurableSet_Ioi he,setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio,setIntegral_const,Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal',
    smul_eq_mul,Ramps.ramp]
  ring

theorem average_ball (hf : Valid F) (R C : ℝ) (hC : 0 < C) :
    average (densityLaw (ballWeight R C)) F 0 =
      C * ∫ z in Metric.ball (0:E 3) R, F z := by
  obtain ⟨ha,hn⟩ := ball_weight_anti R hC
  rw [average,densityLaw,integral_withDensity_eq_integral_toReal_smul
    ha.meas.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (hn z),smul_eq_mul,zero_sub,hf.rad (-z) z (norm_neg _)]
  simp only [ballWeight,indicator]
  split_ifs <;> simp

def smoothProbability (R : ℝ) (hR : 0 < R) (n : ℕ) : {μ : Measure (E 3) // IsProbabilityMeasure μ} :=
  ⟨spatialLaw R (Ramps.exponent n),spatial_probability hR (Ramps.exponent_ge n)⟩

def uniformBall (R : ℝ) (hR : 0 < R) : {μ : Measure (E 3) // IsProbabilityMeasure μ} := by
  let S := Metric.ball (0:E 3) R
  refine ⟨(volume S)⁻¹ • volume.restrict S,⟨?_⟩⟩
  have hn : volume S ≠ 0 := (Metric.isOpen_ball.measure_pos volume
    (Metric.nonempty_ball.mpr hR)).ne'
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
    ENNReal.inv_mul_cancel hn measure_ball_lt_top.ne]

theorem uniformBall_test (hR : 0 < R) (f : E 3 → ℝ) :
    (∫ x, f x ∂(uniformBall R hR).1) =
      (∫ x in Metric.ball (0:E 3) R, f x) / volume.real (Metric.ball (0:E 3) R) := by
  let S := Metric.ball (0:E 3) R
  change (∫ x, f x ∂((volume S)⁻¹ • volume.restrict S)) = _
  simp only [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,div_eq_inv_mul,Measure.real_def,S]

/-- Weak convergence of the actual normalized probability measures on E³. -/
theorem smooth_to_uniform (hR : 0 < R) (hF : Continuous F) (hB : ∃ M, ∀ z, ‖F z‖ ≤ M) :
    Tendsto (fun n => ∫ z, F z ∂(smoothProbability R hR n).1) atTop
      (𝓝 (∫ z, F z ∂(uniformBall R hR).1)) := by
  rw [uniformBall_test]
  exact spatial_weak_limit hR hF hB
theorem ball_weak (hp : 2 < p) (hr : 0 < r) (ha : 0 < a)
    (hv : ∀ i, 0 < v i ∧ v i ≤ a) (hsize : r ≤ a^2) (hab : a ≤ b) (hR : 0 < R) :
    (∫ z in Metric.ball (0:E 3) R, block p (List.ofFn v ++ [r/b]) b z) ≤
      ∫ z in Metric.ball (0:E 3) R, block p (List.ofFn v ++ [r/a]) a z := by
  have lim {f : E 3 → ℝ} (hf : Valid f) :
      Tendsto (fun n => average (spatialLaw R (Ramps.exponent n)) f 0) atTop
        (𝓝 (∫ z, f z ∂(uniformBall R hR).1)) := by
    apply (smooth_to_uniform hR hf.cont hf.bound).congr'
    filter_upwards with n
    unfold average
    apply integral_congr_ae
    filter_upwards with z
    rw [zero_sub,hf.rad (-z) z (norm_neg _)]
  have h₁ := (small_pair hp ha (div_pos hr ha) (fun i => (hv i).1)).1
  have h₂ := (small_pair hp (ha.trans_le hab) (div_pos hr (ha.trans_le hab))
    (fun i => (hv i).1)).1
  apply (div_le_div_iff_of_pos_right (ball_volume_pos hR)).mp
  rw [← uniformBall_test hR,← uniformBall_test hR]
  apply le_of_tendsto_of_tendsto (lim h₂) (lim h₁)
  filter_upwards with n
  letI := spatial_probability hR (Ramps.exponent_ge n)
  exact physical_comparison hp hr ha hv hsize hab hR
    (marginalConstant_pos hR (Ramps.exponent_ge n)) (Ramps.exponent_ge n)
    (Ramps.exponent_even n) (ν := spatialLaw R (Ramps.exponent n)) rfl

theorem ball_average_tendsto (hf : Continuous F) :
    Tendsto (fun R : ℝ => (∫ z in Metric.ball (0:E 3) R, F z) /
      volume.real (Metric.ball (0:E 3) R)) (𝓝[>] (0:ℝ)) (𝓝 (F 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := half_pos hε
  have hc : ∀ᶠ z in 𝓝 (0:E 3), dist (F z) (F 0) < ε/2 :=
    hf.continuousAt.eventually (Metric.ball_mem_nhds _ he)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hc
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with R hR hR'
  have hr : 0 < R := hR
  let S := Metric.ball (0:E 3) R
  have hb (z : E 3) (hz : z ∈ S) : F 0-ε/2 ≤ F z ∧ F z ≤ F 0+ε/2 := by
    have h := hδ' (Metric.ball_subset_ball (show R ≤ δ from le_of_lt hR') hz)
    change dist (F z) (F 0) < ε/2 at h
    rw [Real.dist_eq,abs_lt] at h
    constructor <;> linarith
  have hi (x : ℝ) : IntegrableOn (fun _ => x) S := integrableOn_const measure_ball_lt_top.ne
  have hfi : IntegrableOn F S :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:E 3) R)).mono_set
      Metric.ball_subset_closedBall
  have hlo := setIntegral_mono_on (hi _) hfi measurableSet_ball
    (fun z hz => (hb z hz).1)
  have hup := setIntegral_mono_on hfi (hi _) measurableSet_ball
    (fun z hz => (hb z hz).2)
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hlo hup
  have hvol : 0 < volume.real S := ball_volume_pos hr
  have hl := (le_div_iff₀ hvol).mpr hlo
  have hu := (div_le_iff₀ hvol).mpr hup
  rw [Real.dist_eq,abs_lt]
  change -(ε) < (∫ z in S, F z) / volume.real S - F 0 ∧
    (∫ z in S, F z) / volume.real S - F 0 < ε
  constructor <;> linarith

theorem ball_shrink (hf : Valid F) (hg : Valid G)
    (hball : ∀ R : ℝ, 0 < R →
      (∫ z in Metric.ball (0:E 3) R, F z) ≤ ∫ z in Metric.ball (0:E 3) R, G z) :
    F 0 ≤ G 0 := by
  apply le_of_tendsto_of_tendsto (ball_average_tendsto hf.cont) (ball_average_tendsto hg.cont)
  filter_upwards [self_mem_nhdsWithin] with R hR
  exact div_le_div_of_nonneg_right (hball R hR) (ball_volume_pos hR).le

theorem spatial_weak {ν : Measure (E 3)} [IsProbabilityMeasure ν] (hp : 2 < p)
    (h : RadialRemainder ν) (hr : 0 < r) (ha : 0 < a)
    (hv : ∀ i, 0 < v i ∧ v i ≤ a) (hsize : r ≤ a^2) (hab : a ≤ b) :
    sumDensity p ν v b (r/b) 0 ≤ sumDensity p ν v a (r/a) 0 := by
  have hw := fun R hR => ball_weak hp hr ha hv hsize hab (R := R) hR
  obtain ⟨hg,hg',_⟩ := small_pair hp (ha.trans_le hab)
    (div_pos hr (ha.trans_le hab)) (fun i => (hv i).1)
  obtain ⟨hh,hh',_⟩ := small_pair hp ha (div_pos hr ha) (fun i => (hv i).1)
  rcases h with h|⟨F,hn,hf,he⟩
  · simp only [sumDensity,average,h,integral_dirac,sub_zero]
    exact ball_shrink hg hh hw
  have hi := integrable_of_unit (normalized_density hn hf he)
  change ν = densityLaw F at he
  rw [he,sumDensity,sumDensity]
  have hnn {A : E 3 → ℝ} (hA : Valid A) : 0 ≤ average (densityLaw F) A 0 :=
    integral_nonneg (fun _ => hA.nn _)
  rw [← ENNReal.ofReal_le_ofReal_iff (hnn hh),integral_average hf hn hi hg,
    integral_average hf hn hi hh]
  exact lintegral_mono (superlevel_compare hf hg hh (hg'.trans hh'.symm) hw)

end Lp.Space
end
