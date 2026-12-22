import WidthMeans
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.LIntegral

/-! Independent convolution factors and the conditional distribution of one
interval coordinate given the sum. We identify the kernel by integration
against every nonnegative measurable test, including at null conditioning
events by the explicit everywhere-positive density formula. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Lp.Width

def numerator (f : ℝ → ℝ) (v w : ℝ) := ∫ u in -w..w, u * f (v-u)

theorem box_shift (f : ℝ → ℝ) (v w : ℝ) :
    box w f v = ∫ u in -w..w, f (v-u) := by
  rw [box, intervalIntegral.integral_comp_sub_left, sub_neg_eq_add]

def factorMass (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

def coordDensity (f : ℝ → ℝ) (w v u : ℝ) := f (v-u) / box w f v

def coordLaw (f : ℝ → ℝ) (w v : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (-w) w)).withDensity
    (fun u => ENNReal.ofReal (coordDensity f w v u))

variable {f : ℝ → ℝ} {w : ℝ}

theorem coord_density_cont (hf : DecreasingProfile f) (hw : 0 < w) :
    Continuous (fun z : ℝ × ℝ => coordDensity f w z.1 z.2) :=
  (hf.cont.comp (continuous_fst.sub continuous_snd)).div
    ((hf.convolve hw).cont.comp continuous_fst) (fun z => ((hf.convolve hw).positive z.1).ne')

theorem coord_density_nn (hf : DecreasingProfile f) (hw : 0 < w) (v u : ℝ) :
    0 ≤ coordDensity f w v u :=
  div_nonneg (hf.nonneg _) ((hf.convolve hw).positive v).le

theorem coord_density_int (hf : DecreasingProfile f) (hw : 0 < w) (v : ℝ) :
    IntegrableOn (coordDensity f w v) (Ioc (-w) w) :=
  ((coord_density_cont hf hw).comp (continuous_const.prodMk continuous_id)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem coord_probability (hf : DecreasingProfile f) (hw : 0 < w) (v : ℝ) :
    IsProbabilityMeasure (coordLaw f w v) := by
  have hd : 0 < box w f v := (hf.convolve hw).positive v
  have hi : (∫ u in Ioc (-w) w, coordDensity f w v u) = 1 := by
    rw [← intervalIntegral.integral_of_le (neg_le_self hw.le)]
    simp only [coordDensity,intervalIntegral.integral_div,← box_shift,div_self hd.ne']
  constructor
  rw [coordLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (coord_density_int hf hw v)
      (Eventually.of_forall (coord_density_nn hf hw v)),hi,ENNReal.ofReal_one]

theorem coord_integrable (hf : DecreasingProfile f) (hw : 0 < w) (v : ℝ) :
    Integrable (fun u => u) (coordLaw f w v) := by
  have hc : Continuous (coordDensity f w v) :=
    (coord_density_cont hf hw).comp (continuous_const.prodMk continuous_id)
  rw [coordLaw,integrable_withDensity_iff_integrable_smul' hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (coord_density_nn hf hw v _),smul_eq_mul]
  exact (hc.mul continuous_id).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem coord_expectation (hf : DecreasingProfile f) (hw : 0 < w) (v : ℝ) :
    (∫ u, u ∂coordLaw f w v) = numerator f v w / box w f v := by
  have hc : Continuous (coordDensity f w v) :=
    (coord_density_cont hf hw).comp (continuous_const.prodMk continuous_id)
  rw [coordLaw,integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),numerator,
    intervalIntegral.integral_of_le (neg_le_self hw.le),← integral_div]
  apply integral_congr_ae
  filter_upwards with u
  rw [ENNReal.toReal_ofReal (coord_density_nn hf hw v u),smul_eq_mul,coordDensity]
  ring

def trialKernel (f : ℝ → ℝ) (w : ℝ) (G : ℝ → ℝ → ℝ≥0∞) (v u : ℝ) :=
  ENNReal.ofReal (coordDensity f w v u) * G v u

theorem coord_test (hf : DecreasingProfile f) (hw : 0 < w) {G : ℝ → ℝ → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) (v : ℝ) :
    (∫⁻ u, G v u ∂coordLaw f w v) = ∫⁻ u in Ioc (-w) w, trialKernel f w G v u := by
  have hc : Continuous (coordDensity f w v) :=
    (coord_density_cont hf hw).comp (continuous_const.prodMk continuous_id)
  exact lintegral_withDensity_eq_lintegral_mul _ hc.measurable.ennreal_ofReal
    (hG.comp (measurable_const.prodMk measurable_id))

theorem coord_measurable (hf : DecreasingProfile f) (hw : 0 < w) {G : ℝ → ℝ → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) :
    Measurable (fun v => ∫⁻ u, G v u ∂coordLaw f w v) := by
  simp_rw [coord_test hf hw hG]
  apply Measurable.lintegral_prod_right
  exact (coord_density_cont hf hw).measurable.ennreal_ofReal.mul hG

theorem coord_joint (hf : DecreasingProfile f) (hw : 0 < w) {G : ℝ → ℝ → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) :
    (∫⁻ u in Ioc (-w) w, ∫⁻ x, G (x+u) u ∂factorMass f) =
      ∫⁻ v, ∫⁻ u, G v u ∂coordLaw f w v ∂factorMass (box w f) := by
  have he (u : ℝ) :
      (∫⁻ x, G (x+u) u ∂factorMass f) =
        ∫⁻ v, ENNReal.ofReal (f (v-u)) * G v u := by
    have hm : Measurable (fun x => G (x+u) u) :=
      hG.comp ((measurable_id.add measurable_const).prodMk measurable_const)
    rw [factorMass,lintegral_withDensity_eq_lintegral_mul _ hf.cont.measurable.ennreal_ofReal hm,
      ← lintegral_add_right_eq_self (fun v => ENNReal.ofReal (f (v-u)) * G v u) u]
    simp only [add_sub_cancel_right,Pi.mul_apply]
  simp_rw [he]
  have hmeas : Measurable (Function.uncurry
      (fun u v : ℝ => ENNReal.ofReal (f (v-u)) * G v u)) :=
    (hf.cont.measurable.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal.mul
      (hG.comp measurable_swap)
  rw [lintegral_lintegral_swap hmeas.aemeasurable,factorMass,
    lintegral_withDensity_eq_lintegral_mul _
      (hf.convolve hw).cont.measurable.ennreal_ofReal (coord_measurable hf hw hG)]
  apply lintegral_congr
  intro v
  dsimp only [Pi.mul_apply]
  rw [coord_test hf hw hG,← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
  apply lintegral_congr
  intro u
  have hd : 0 < box w f v := (hf.convolve hw).positive v
  rw [trialKernel,← mul_assoc,← ENNReal.ofReal_mul hd.le,coordDensity,mul_div_cancel₀ _ hd.ne']

/-- Independent factors, integrated successively against the normalized
law of the density factor and normalized length on each interval. -/
def densityScale (f : ℝ → ℝ) := ENNReal.ofReal (∫ x, f x)⁻¹
def widthScale (w : ℝ) := ENNReal.ofReal (2*w)⁻¹
def densityFactor (f : ℝ → ℝ) := densityScale f • factorMass f
def uniformFactor (w : ℝ) := widthScale w • volume.restrict (Ioc (-w) w)

theorem density_probability (hf : DecreasingProfile f) (hi : Integrable f) :
    IsProbabilityMeasure (densityFactor f) := by
  have hp : 0 < ∫ x, f x := by
    apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hf.nonneg) hi).mpr
    rw [show Function.support f = Set.univ from Set.eq_univ_of_forall fun x => (hf.positive x).ne']
    exact isOpen_univ.measure_pos volume Set.univ_nonempty
  constructor
  rw [densityFactor,densityScale,Measure.smul_apply,smul_eq_mul,factorMass,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf.nonneg),
    ← ENNReal.ofReal_mul (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one]

theorem uniform_probability (hw : 0 < w) : IsProbabilityMeasure (uniformFactor w) := by
  constructor
  rw [uniformFactor,widthScale,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply
    MeasurableSet.univ,Set.univ_inter,Real.volume_Ioc,show w - -w = 2*w by ring,
    ← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]

def sumTrial (f : ℝ → ℝ) : List ℝ → (ℝ → ℝ≥0∞) → ℝ≥0∞
  | [], T => ∫⁻ x, T x ∂densityFactor f
  | w :: ws, T => ∫⁻ u, sumTrial f ws (fun x => T (x+u)) ∂uniformFactor w

def normalizer (f : ℝ → ℝ) : List ℝ → ℝ≥0∞
  | [] => densityScale f
  | w :: ws => widthScale w * normalizer f ws

theorem normalizer_finite (f : ℝ → ℝ) (ws : List ℝ) : normalizer f ws ≠ ⊤ := by
  induction ws with
  | nil => exact ENNReal.ofReal_lt_top.ne
  | cons _ _ ih => exact ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne ih

def sumLaw (f : ℝ → ℝ) (ws : List ℝ) :=
  normalizer f ws • factorMass (boxes ws f)

variable {ws : List ℝ}

theorem trial_joint (hf : DecreasingProfile f) (hw : 0 < w) (hs : ∀ a ∈ ws, 0 < a)
    (hi : ∀ T : ℝ → ℝ≥0∞, Measurable T → sumTrial f ws T = ∫⁻ x, T x ∂sumLaw f ws)
    {G : ℝ → ℝ → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    (∫⁻ u, sumTrial f ws (fun x => G (x+u) u) ∂uniformFactor w) =
      ∫⁻ v, ∫⁻ u, G v u ∂coordLaw (boxes ws f) w v ∂sumLaw f (w :: ws) := by
  have he (u : ℝ) := hi (fun x => G (x+u) u)
    (hG.comp ((measurable_id.add measurable_const).prodMk measurable_const))
  simp_rw [he,sumLaw,uniformFactor,lintegral_smul_measure,smul_eq_mul,normalizer,boxes]
  rw [lintegral_const_mul' _ _ (normalizer_finite f ws),coord_joint (hf.iterate hs) hw hG,
    mul_assoc]

theorem trial_sum (hf : DecreasingProfile f) (hs : ∀ a ∈ ws, 0 < a) :
    ∀ T : ℝ → ℝ≥0∞, Measurable T → sumTrial f ws T = ∫⁻ x, T x ∂sumLaw f ws := by
  induction ws with
  | nil => intros; rfl
  | cons w ws ih =>
    have hw := hs w List.mem_cons_self
    have ht : ∀ a ∈ ws, 0 < a := fun a ha => hs a (List.mem_cons_of_mem _ ha)
    intro T hT
    rw [sumTrial,trial_joint hf hw ht (ih ht) (G := fun x _ => T x)
      (hT.comp measurable_fst)]
    apply lintegral_congr
    intro v
    letI := coord_probability (hf.iterate ht) hw v
    simp

theorem sum_trial_mass (hf : IsProbabilityMeasure (densityFactor f))
    (hs : ∀ a ∈ ws, IsProbabilityMeasure (uniformFactor a)) :
    sumTrial f ws (fun _ => 1) = 1 := by
  induction ws with
  | nil => simp [sumTrial]
  | cons w ws ih =>
    letI := hs w List.mem_cons_self
    have ht := fun a (ha : a ∈ ws) => hs a (List.mem_cons_of_mem _ ha)
    simp [sumTrial,ih ht]

theorem sum_probability (hf : DecreasingProfile f) (hi : Integrable f)
    (hs : ∀ a ∈ ws, 0 < a) : IsProbabilityMeasure (sumLaw f ws) := by
  have hu := sum_trial_mass (ws := ws) (density_probability hf hi)
    (fun a ha => uniform_probability (hs a ha))
  rw [trial_sum hf hs _ measurable_const,lintegral_const,one_mul] at hu
  exact ⟨hu⟩

/-- The tests are all nonnegative and measurable, so this specifies the
disintegration for the pair consisting of the sum and the selected interval
coordinate. The given density ratio fixes a version for every real v. -/
structure ConditionalCoordinate (f : ℝ → ℝ) (ws : List ℝ) (w : ℝ)
    (K : ℝ → Measure ℝ) : Prop where
  prob : ∀ v, IsProbabilityMeasure (K v)
  borel : ∀ G : ℝ → ℝ → ℝ≥0∞, Measurable (Function.uncurry G) →
    Measurable (fun v => ∫⁻ u, G v u ∂K v)
  independent : IsProbabilityMeasure (densityFactor f) ∧
    (∀ t ∈ w :: ws, IsProbabilityMeasure (uniformFactor t)) ∧
      IsProbabilityMeasure (sumLaw f (w :: ws))
  joint : ∀ G : ℝ → ℝ → ℝ≥0∞, Measurable (Function.uncurry G) →
    (∫⁻ u, sumTrial f ws (fun x => G (x+u) u) ∂uniformFactor w) =
      ∫⁻ v, ∫⁻ u, G v u ∂K v ∂sumLaw f (w :: ws)
  finite : ∀ v, Integrable (fun u => u) (K v)
  /-- The factors specify the shape up to the common normalization
  of the product density. The joint identity fixes this normalization. -/
  proportional : ∃ c : ℝ≥0∞, ∀ v, K v = c • coordLaw (boxes ws f) w v

theorem regular_coordinate (hf : DecreasingProfile f) (hi : Integrable f) (hw : 0 < w)
    (hs : ∀ a ∈ ws, 0 < a) : ∃ K, ConditionalCoordinate f ws w K := by
  have ht : ∀ t ∈ w :: ws, 0 < t := List.forall_mem_cons.mpr ⟨hw,hs⟩
  refine ⟨coordLaw (boxes ws f) w,coord_probability (hf.iterate hs) hw,
    fun _ hG => coord_measurable (hf.iterate hs) hw hG,?_,
    fun _ hG => trial_joint hf hw hs (trial_sum hf hs) hG,coord_integrable (hf.iterate hs) hw,⟨1,fun v => (one_smul _ _).symm⟩⟩
  exact ⟨density_probability hf hi,fun t h => uniform_probability (ht t h),
    sum_probability hf hi ht⟩

/-- For actual independent probability factors, testing the joint law on
the whole space determines the common constant. -/
theorem ConditionalCoordinate.density {K : ℝ → Measure ℝ}
    (h : ConditionalCoordinate f ws w K)
    (hf : DecreasingProfile f) (hw : 0 < w) (hs : ∀ a ∈ ws, 0 < a) :
    K = coordLaw (boxes ws f) w := by
  obtain ⟨c,hc⟩ := h.proportional
  have hmass (v : ℝ) : K v univ = c := by
    letI := coord_probability (hf.iterate hs) hw v
    rw [hc,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  have hnorm : c = 1 := by
    obtain ⟨hf',hu,hS⟩ := h.independent
    have he := h.joint (fun _ _ => 1) measurable_const
    have h1 := sum_trial_mass hf' hu
    change sumTrial f (w::ws) (fun _ => 1) =
      ∫⁻ v, ∫⁻ _u, (1:ℝ≥0∞) ∂K v ∂sumLaw f (w::ws) at he
    have ht (v : ℝ) : (∫⁻ _u, (1:ℝ≥0∞) ∂K v) = c := by
      rw [lintegral_const,one_mul,hmass]
    simp_rw [h1,ht] at he
    rw [lintegral_const,measure_univ,mul_one] at he
    exact he.symm
  funext v
  rw [hc,hnorm,one_smul]

theorem ConditionalCoordinate.mean {K : ℝ → Measure ℝ} (h : ConditionalCoordinate f ws w K)
    (hf : DecreasingProfile f) (hw : 0 < w) (hs : ∀ a ∈ ws, 0 < a) (v : ℝ) :
    (∫ u, u ∂K v) = numerator (boxes ws f) v w / box w (boxes ws f) v := by
  rw [h.density hf hw hs]
  exact coord_expectation (hf.iterate hs) hw v
open scoped Classical in
/-- Successive conditioning of the density coordinate on the total. Once
the first interval coordinate is u, the still-unseen sum is v-u. -/
def densityMean (f : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [], v => v
  | w :: ws, v =>
    if h : DecreasingProfile f ∧ Integrable f volume ∧ 0 < w ∧ (∀ a ∈ ws, 0 < a) then
      ∫ u, densityMean f ws (v-u) ∂(regular_coordinate h.1 h.2.1 h.2.2.1 h.2.2.2).choose v
    else 0

theorem densityMean_ratio (hf : DecreasingProfile f) (hi : Integrable f) (hs : ∀ a ∈ ws, 0 < a) (v : ℝ) :
    densityMean f ws v = boxes ws (fun x => x * f x) v / boxes ws f v := by
  induction ws generalizing v with
  | nil =>
    rw [densityMean,boxes,boxes,mul_div_cancel_right₀ _ (hf.positive v).ne']
  | cons w ws ih =>
    have hw := hs w List.mem_cons_self
    have ht : ∀ t ∈ ws, 0 < t := fun t h => hs t (List.mem_cons_of_mem _ h)
    have hb := hf.iterate ht
    have hc : Continuous (coordDensity (boxes ws f) w v) :=
      (coord_density_cont hb hw).comp (continuous_const.prodMk continuous_id)
    rw [densityMean,dif_pos (show DecreasingProfile f ∧ Integrable f volume ∧ 0 < w ∧ (∀ a ∈ ws, 0 < a)
      from ⟨hf,hi,hw,ht⟩),(regular_coordinate hf hi hw ht).choose_spec.density hf hw ht,
      coordLaw,integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),boxes,boxes,box_shift,
      intervalIntegral.integral_of_le (neg_le_self hw.le),← integral_div]
    apply integral_congr_ae
    filter_upwards with u
    rw [ENNReal.toReal_ofReal (coord_density_nn hb hw v u),smul_eq_mul,ih ht,coordDensity]
    have hp : 0 < boxes ws f (v-u) := hb.positive _
    have hd : 0 < box w (boxes ws f) v := (hb.convolve hw).positive _
    field_simp

end Lp.Width
end

