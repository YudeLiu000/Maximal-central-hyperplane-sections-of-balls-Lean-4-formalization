import SymmetricPair
import RayMotion

/-! The paired derivative formula for every smooth radial component,
with all finite families of positive smaller scales allowed. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Width
variable {p a b M z r c : ℝ} {m : ℕ} {d : Fin m → ℝ} {F : ℝ → ℝ}

theorem assembled_motion (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (hle : b ≤ a)
    (hd : ∀ i, 0 < d i ∧ d i ≤ a) (h : BoundedShape F M) (hz : 0 < z) :
    (∫ x, contribution Finset.univ F (ratio p a b) (fun i => ratio p a (d i)) z x
      ∂productLaw m p a) =
      ∫ w, averageMotion p d F w z * max (ratio p a b z - ratio p a b w) 0 ∂law p a := by
  letI := Layers.width_finite hp ha
  letI := body_finite hp (d := fun _ : Fin m => a) (fun _ => ha)
  let G := contribution Finset.univ F (ratio p a b) (fun i => ratio p a (d i)) z
  have hi : Integrable G (productLaw m p a) :=
    (integrable_main hp ha h (ratio_meas p a b) (fun i => ratio_meas p a (d i))
      (fun _ hx => weight_bound hp hb hle hd hz hx)).2
  have hm := assembly_preserving hp ha m
  have hi' := (hm.integrable_comp_emb (assembly _).measurableEmbedding).mpr hi
  refine (hm.integral_comp' G).symm.trans ?_
  change (∫ x, (G ∘ assembly m) x ∂(bodyLaw p (fun _ => a)).prod (law p a)) = _
  rw [integral_prod_symm _ hi']
  apply integral_congr_ae
  filter_upwards with w
  rw [averageMotion, body_change hp ha hd, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  change motion F w z (widths Finset.univ y) *
    (max (ratio p a b z - ratio p a b w) 0 * ratios p a d y) = _
  ring

theorem paired_derivative (hp : 2 < p) (ha : 0 < a) (hr : 0 < r) (hs : r < a^2)
    (hd : ∀ i, 0 < d i ∧ d i ≤ a) (h : BoundedShape F M) :
    -(Real.pi*a) * deriv (smoothRay p r d F) a =
      ∫ z, ∫ x, contribution Finset.univ F (ratio p a (r/a))
        (fun i => ratio p a (d i)) z x ∂productLaw m p a ∂law p a := by
  have hb := div_pos hr ha
  have hba : r/a ≤ a := (div_le_iff₀ ha).mpr (by nlinarith)
  letI := Layers.width_finite hp ha
  have h₀ : ∀ᵐ z ∂law p a, 0 ≤ ratio p a (r/a) z ∧ ratio p a (r/a) z ≤ (a/(r/a))^(p+1) := by
    filter_upwards [law_positive p a] with z hz
    exact ⟨(ratio_pos ha hb p z).le,ratio_max hp hb hba hz⟩
  rw [h.ray_identity hp ha hr (fun i => (hd i).1), law_change hp ha hb,
    pair_motion (A := averageMotion p d F) (h.average_int hp ha ha (fun i => (hd i).1))
      (h.average_swap p d) (ratio_meas p a (r/a)) h₀]
  apply integral_congr_ae
  filter_upwards [law_positive p a] with z hz
  exact (assembled_motion hp ha hb hba hd h hz).symm

def widthPath (p a b : ℝ) (d : Fin m → ℝ) (F : ℝ → ℝ) (s : ℝ) :=
  smoothRay p (a*b) d F (a*exp (-s))

theorem widthPath_explicit (ha : 0 < a) (p b : ℝ) (d : Fin m → ℝ) (F : ℝ → ℝ) (s : ℝ) :
    widthPath p a b d F s =
    (∫ z, ∫ w, ∫ y, H F w z (widths Finset.univ y)
      ∂bodyLaw p d ∂law p (a*exp (-s)) ∂law p (b*exp s)) / π := by
  rw [widthPath,smoothRay,show a*b/(a*exp (-s)) = b*exp s by rw [exp_neg];field_simp]

/-- The common measure μ and the density Rβ(z)∏ Rᵢ(yᵢ) of the other widths. -/
abbrev commonWidths (m : ℕ) (p a : ℝ) :=
  sampleLaw p a a (fun _ : Fin m => a)

def widthWeight (p a b : ℝ) (d : Fin m → ℝ) (x : Sample m) :=
  ratio p a b x.1 * ratios p a d x.2.2

theorem widthWeight_meas (p a b : ℝ) (d : Fin m → ℝ) :
    Measurable (widthWeight p a b d) :=
  ((ratio_meas p a b).comp measurable_fst).mul
    ((ratios_meas p a d).comp (measurable_snd.comp measurable_snd))

theorem widthWeight_int (hp : 2 < p) (hb : 0 < b) (hle : b ≤ a)
    (hd : ∀ i, 0 < d i ∧ d i ≤ a) {G : Sample m → ℝ}
    (hi : Integrable G (commonWidths m p a)) :
    Integrable (fun x => widthWeight p a b d x * G x) (commonWidths m p a) := by
  have ha := hb.trans_le hle
  letI := Layers.width_finite hp ha
  letI := body_finite hp (d := fun _ : Fin m => a) (fun _ => ha)
  let ν := bodyLaw p (fun _ : Fin m => a)
  have hz : ∀ᵐ x ∂commonWidths m p a, 0 < x.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := law p a) (ν := (law p a).prod ν)).ae (law_positive p a)
  have hy : ∀ᵐ y ∂ν, ∀ i, 0 < y i := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => law p a) (i := i)).eventually
      (law_positive p a)
  have hy' : ∀ᵐ x ∂commonWidths m p a, ∀ i, 0 < x.2.2 i :=
    (Measure.quasiMeasurePreserving_snd (μ := law p a) (ν := (law p a).prod ν)).ae
      ((Measure.quasiMeasurePreserving_snd (μ := law p a) (ν := ν)).ae hy)
  apply (hi.norm.const_mul ((a/b)^(p+1) * ∏ i, (a/d i)^(p+1))).mono'
    ((widthWeight_meas _ _ _ _).aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards [hz,hy'] with x hx hx'
  have hr := ratios_pos ha (fun i => (hd i).1) p x.2.2
  rw [Pi.mul_apply,norm_mul,widthWeight,Real.norm_of_nonneg (mul_pos (ratio_pos ha hb p x.1) hr).le]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine mul_le_mul (ratio_max hp hb hle hx) ?_ hr.le (by positivity)
  exact Finset.prod_le_prod (fun i _ => (ratio_pos ha (hd i).1 p _).le)
    (fun i _ => ratio_max hp (hd i).1 (hd i).2 (hx' i))

theorem widthWeight_fubini (hp : 2 < p) (hb : 0 < b) (hle : b ≤ a)
    (hd : ∀ i, 0 < d i ∧ d i ≤ a) {G : Sample m → ℝ}
    (hi : Integrable G (commonWidths m p a)) :
    (∫ x, widthWeight p a b d x * G x ∂commonWidths m p a) =
      ∫ z, ∫ w, ∫ y, G (z,w,y) ∂bodyLaw p d ∂law p a ∂law p b := by
  have ha := hb.trans_le hle
  rw [sample_fubini hp ha ha (fun _ => ha) (widthWeight_int hp hb hle hd hi),law_change hp ha hb]
  apply integral_congr_ae
  filter_upwards with z
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [body_change hp ha hd,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  exact mul_assoc _ _ _

/-- The exponential rescaling of the two half-widths. -/
def expWidths (F : ℝ → ℝ) (s : ℝ) (x : Sample m) :=
  H F (exp (-s)*x.2.1) (exp s*x.1) (widths Finset.univ x.2.2)

def expMotion (F : ℝ → ℝ) (s : ℝ) (x : Sample m) :=
  motion F (exp (-s)*x.2.1) (exp s*x.1) (widths Finset.univ x.2.2)

namespace BoundedShape
variable (h : BoundedShape F M)
include h

theorem expWidths_cont (m : ℕ) (s : ℝ) : Continuous (expWidths (m := m) F s) :=
  h.joint Finset.univ (continuous_snd.comp continuous_snd)
    (continuous_const.mul (continuous_fst.comp continuous_snd)) (continuous_const.mul continuous_fst)

theorem expWidths_int (hp : 2 < p) (ha : 0 < a) (m : ℕ) (s : ℝ) :
    Integrable (expWidths F s) (commonWidths m p a) := by
  apply ((sample_lengths hp ha ha (d := fun _ : Fin m => a) (fun _ => ha)).const_mul
    (2*M)).mono' (h.expWidths_cont m s).aestronglyMeasurable
  exact Eventually.of_forall fun x => h.eval_bound _ _ _ _

/-- Formula at arbitrary s. The two factors from scaling the laws cancel. -/
theorem widthPath_scaled (hp : 2 < p) (hb : 0 < b) (hle : b ≤ a)
    (hd : ∀ i, 0 < d i ∧ d i ≤ a) (s : ℝ) :
    π * widthPath p a b d F s =
      ∫ x, widthWeight p a b d x * expWidths F s x ∂commonWidths m p a := by
  have ha := hb.trans_le hle
  rw [widthWeight_fubini hp hb hle hd (h.expWidths_int hp ha m s),
    widthPath_explicit ha, mul_div_cancel₀ _ Real.pi_ne_zero, law_scale hp hb (exp_pos s)]
  simp_rw [law_scale hp ha (exp_pos (-s))]
  rw [integral_const_mul, exp_neg, inv_inv, inv_mul_cancel_left₀ (exp_pos s).ne']
  simp only [expWidths,exp_neg]

theorem expWidths_deriv (s : ℝ) (x : Sample m) :
    HasDerivAt (fun t => expWidths F t x) (expMotion F s x) s := by
  have hw := ((hasDerivAt_id' s).neg.exp).mul_const x.2.1
  have hz := ((hasDerivAt_id' s).exp).mul_const x.1
  convert h.varies (widths Finset.univ x.2.2) hw hz using 1
  simp only [Pi.neg_apply,expMotion,motion,h.formulaW,h.formulaZ]
  ring

theorem expMotion_bound (s : ℝ) (hs : s ∈ Metric.ball (0:ℝ) 1) (x : Sample m) :
    ‖expMotion F s x‖ ≤ (exp 1 * (2*M)) * ((|x.1| + |x.2.1|) * lengths Finset.univ x.2.2) := by
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt] at hs
  refine (h.bound_motion _ _ _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (exp_pos _)]
  calc
    _ ≤ (exp 1 * |x.1| + exp 1 * |x.2.1|) * (2*M * lengths Finset.univ x.2.2) := by
      exact mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hs.2.le) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [hs.1])) (abs_nonneg _)))
        (mul_nonneg (mul_nonneg two_pos.le h.nonneg) (lengths_nonneg _ _))
    _ = _ := by ring

theorem expMotion_int (hp : 2 < p) (ha : 0 < a) (m : ℕ) :
    Integrable (expMotion F 0) (commonWidths m p a) := by
  have hc : Continuous (expMotion (m := m) F 0) :=
    h.joint_motion Finset.univ (continuous_snd.comp continuous_snd)
      (continuous_const.mul (continuous_fst.comp continuous_snd)) (continuous_const.mul continuous_fst)
  apply ((sample_int hp ha ha (d := fun _ : Fin m => a) (fun _ => ha)).const_mul
    (exp 1 * (2*M))).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun x => h.expMotion_bound 0 (Metric.mem_ball_self one_pos) x


/-- Differentiate πK(s) on the fixed common product measure at s = 0. -/
theorem widthPath_deriv (hp : 2 < p) (hb : 0 < b) (hle : b ≤ a)
    (hd : ∀ i, 0 < d i ∧ d i ≤ a) :
    HasDerivAt (fun s => π * widthPath p a b d F s)
      (∫ x, widthWeight p a b d x * expMotion F 0 x ∂commonWidths m p a) 0 := by
  have ha := hb.trans_le hle
  let D := fun x : Sample m => (exp 1 * (2*M)) *
    ((|x.1| + |x.2.1|) * lengths Finset.univ x.2.2)
  have hi : Integrable D (commonWidths m p a) :=
    (sample_int hp ha ha (fun _ => ha)).const_mul _
  simp_rw [h.widthPath_scaled hp hb hle hd]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => widthWeight p a b d x * expWidths F s x)
    (F' := fun s x => widthWeight p a b d x * expMotion F s x)
    (x₀ := (0:ℝ)) one_pos ?_
    (widthWeight_int hp hb hle hd (h.expWidths_int hp ha m 0))
    (widthWeight_int hp hb hle hd (h.expMotion_int hp ha m)).aestronglyMeasurable ?_
    (widthWeight_int hp hb hle hd hi)
    (Eventually.of_forall fun x s _ => (h.expWidths_deriv s x).const_mul _)).2
  · exact Eventually.of_forall fun s =>
      (widthWeight_int hp hb hle hd (h.expWidths_int hp ha m s)).aestronglyMeasurable
  · refine Eventually.of_forall fun x s hs => ?_
    have hw := mul_pos (ratio_pos ha hb p x.1) (ratios_pos ha (fun i => (hd i).1) p x.2.2)
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ widthWeight p a b d x from hw.le)]
    exact mul_le_mul_of_nonneg_left (h.expMotion_bound s hs x) hw.le

end BoundedShape

variable {R C : ℝ} {k : ℕ}

theorem widthintegral (hp : 2 < p) (hb : 0 < b) (hle : b ≤ a)
    (hd : ∀ i, 0 < d i ∧ d i ≤ a)
    (hR : 0 < R) (hC : 0 < C) (hk : 2 ≤ k) (he : Even k) :
    DifferentiableAt ℝ (widthPath p a b d (radialMarginal R C k)) 0 ∧
    π * deriv (widthPath p a b d (radialMarginal R C k)) 0 =
      ∫ z, ∫ x, contribution Finset.univ (radialMarginal R C k) (ratio p a b)
        (fun i => ratio p a (d i)) z x ∂productLaw m p a ∂law p a := by
  have ha := hb.trans_le hle
  obtain ⟨M,h⟩ := radial_bounded hR hC hk he
  let F := radialMarginal R C k
  have hpath := h.widthPath_deriv hp hb hle hd
  have hdif : DifferentiableAt ℝ (widthPath p a b d F) 0 := by
    simpa only [mul_div_cancel_left₀ _ Real.pi_ne_zero] using
      (hpath.div_const π).differentiableAt
  refine ⟨hdif,?_⟩
  letI := Layers.width_finite hp ha
  have h₀ : ∀ᵐ z ∂law p a, 0 ≤ ratio p a b z ∧ ratio p a b z ≤ (a/b)^(p+1) := by
    filter_upwards [law_positive p a] with z hz
    exact ⟨(ratio_pos ha hb p z).le,ratio_max hp hb hle hz⟩
  have h₁ := (hdif.hasDerivAt.const_mul π).unique hpath
  rw [widthWeight_fubini hp hb hle hd (h.expMotion_int hp ha m)] at h₁
  simp only [expMotion,neg_zero,exp_zero,one_mul] at h₁
  change π * deriv (widthPath p a b d F) 0 =
    ∫ z, ∫ w, averageMotion p d F w z ∂law p a ∂law p b at h₁
  rw [h₁,law_change hp ha hb,
    pair_motion (A := averageMotion p d F) (h.average_int hp ha ha (fun i => (hd i).1))
      (h.average_swap p d) (ratio_meas p a b) h₀]
  apply integral_congr_ae
  filter_upwards [law_positive p a] with z hz
  exact (assembled_motion hp ha hb hle hd h hz).symm

theorem exchanged_joint (h : BoundedShape F M)
    {B : ℝ → ℝ} {U : Fin m → ℝ → ℝ} (hB : Measurable B) (hU : ∀ i, Measurable (U i)) :
    Measurable (fun u : ℝ × (Option (Fin m) → ℝ) =>
      exchanged Finset.univ F B U u.1 u.2) := by
  have hw : Measurable (fun u : ℝ × (Option (Fin m) → ℝ) =>
      weight Finset.univ B U u.1 u.2) := by unfold weight psi tailY; fun_prop
  have hy : Continuous (fun u : ℝ × (Option (Fin m) → ℝ) => tailY u.2) :=
    (tailY_cont m).comp continuous_snd
  have hx (j : Option (Fin m)) :
      Continuous (fun u : ℝ × (Option (Fin m) → ℝ) => u.2 j) :=
    (continuous_apply j).comp continuous_snd
  unfold exchanged
  apply Measurable.mul
  · exact ((h.jointW Finset.univ hy (hx none) continuous_fst).neg.measurable.max measurable_const)
  apply Measurable.sub ((hx none).measurable.mul hw)
  apply Finset.measurable_fun_sum
  intro i _
  have ht : Measurable (fun u : ℝ × (Option (Fin m) → ℝ) =>
      weight Finset.univ B U u.1 (exchange i u.2)) := by
    unfold weight psi tailY
    simp only [exchange_apply]
    fun_prop
  have hmean := widthMean_meas h.smooth.cont (Finset.univ.erase i)
    hy (hx none) (hx (some i)) continuous_fst
  exact hmean.mul ht

/-- The lower bound on the whole product, with a single common negative
part, including the outer integration over z. -/
theorem widthintegral_lower (hp : 2 < p) (hb : 0 < b) (hle : b ≤ a)
    (hd : ∀ i, 0 < d i ∧ d i ≤ a)
    (hR : 0 < R) (hC : 0 < C) (hk : 2 ≤ k) (he : Even k) :
    let U := fun i => ratio p a (d i)
    let L := fun z => ∫ x, exchanged Finset.univ (radialMarginal R C k)
      (ratio p a b) U z x ∂productLaw m p a
    0 ≤ (∫ z, L z ∂law p a) ∧ (∫ z, L z ∂law p a) ≤
      ∫ z, ∫ x, contribution Finset.univ (radialMarginal R C k)
        (ratio p a b) U z x ∂productLaw m p a ∂law p a := by
  let U := fun i => ratio p a (d i)
  let F := radialMarginal R C k
  let B := ratio p a b
  let L := fun z => ∫ x, exchanged Finset.univ F B U z x ∂productLaw m p a
  let D := fun z => ∫ x, contribution Finset.univ F B U z x ∂productLaw m p a
  have ha := hb.trans_le hle
  letI := Layers.width_finite hp ha
  obtain ⟨M,h⟩ := radial_bounded hR hC hk he
  have hlocal : ∀ᵐ z ∂law p a, 0 ≤ L z ∧ L z ≤ D z := by
    filter_upwards [law_positive p a] with z hz
    obtain ⟨h₁,h₂⟩ := integrable_main hp ha h (ratio_meas p a b)
      (fun i => ratio_meas p a (d i)) (fun _ hx => weight_bound hp hb hle hd hz hx)
    refine width_integral_bound (law p a) hR hC hk he hz (ratio_anti hp hb hle)
      (fun i _ u _ => (ratio_pos ha (hd i).1 p u).le)
      (fun i _ => ratio_anti hp (hd i).1 (hd i).2) (common_positive hp ha m) h₁ h₂ ?_
    intro i _
    exact integrable_loss hp ha hR hC hk he hz (ratio_meas p a b)
      (fun j => ratio_meas p a (d j)) (ratio_anti hp hb hle)
      (fun j => ratio_anti hp (hd j).1 (hd j).2)
      (fun j t _ => (ratio_pos ha (hd j).1 p t).le) h₁ i
  have hnn : 0 ≤ᵐ[law p a] L := hlocal.mono (fun _ ht => ht.1)
  have hi : Integrable D (law p a) := by
    have hw := h.average_int hp ha ha (fun i => (hd i).1)
    have hpair : Integrable (fun u : ℝ × ℝ =>
        averageMotion p d F u.2 u.1 * max (B u.1 - B u.2) 0) ((law p a).prod (law p a)) := by
      have hm : Measurable B := ratio_meas _ _ _
      apply (hw.norm.mul_const ((a/b)^(p+1))).mono' (hw.aestronglyMeasurable.mul
        (((hm.comp measurable_fst).sub (hm.comp measurable_snd)).max
          measurable_const).aestronglyMeasurable)
      filter_upwards [(Measure.quasiMeasurePreserving_fst
        (μ := law p a) (ν := law p a)).ae (law_positive p a)] with u hu
      change ‖averageMotion p d F u.2 u.1 * max (B u.1 - B u.2) 0‖ ≤ _
      rw [norm_mul,Real.norm_of_nonneg (le_max_right _ _)]
      refine mul_le_mul_of_nonneg_left (max_le ?_ (by positivity)) (norm_nonneg _)
      exact (sub_le_self _ (ratio_pos ha hb p u.2).le).trans (ratio_max hp hb hle hu)
    apply hpair.integral_prod_left.congr
    filter_upwards [law_positive p a] with z hz
    exact (assembled_motion hp ha hb hle hd h hz).symm
  have hm := exchanged_joint h (ratio_meas p a b) (fun i => ratio_meas p a (d i))
  have hsub : L ≤ᵐ[law p a] D := hlocal.mono (fun _ ht => ht.2)
  letI : IsFiniteMeasure (productLaw m p a) := by unfold productLaw;infer_instance
  have hli : Integrable L (law p a) := by
    apply hi.norm.mono' (hm.stronglyMeasurable.integral_prod_right'
      (ν := productLaw m p a)).aestronglyMeasurable
    filter_upwards [hlocal] with z hz
    change ‖L z‖ ≤ ‖D z‖
    rw [Real.norm_of_nonneg hz.1,Real.norm_of_nonneg (hz.1.trans hz.2)]
    exact hz.2
  exact ⟨integral_nonneg_of_ae hnn,integral_mono_ae hli hi hsub⟩
/-- The fixed-product ray used in the limiting argument is K(s)
reparametrized by its larger coefficient, x = a exp(-s). -/
theorem widthPath_to_ray (ha : 0 < a) (p r : ℝ) (d : Fin m → ℝ) (F : ℝ → ℝ)
    (hf : DifferentiableAt ℝ (smoothRay p r d F) a) :
    -(π*a) * deriv (smoothRay p r d F) a = π * deriv (widthPath p a (r/a) d F) 0 := by
  have ht : HasDerivAt (fun s => a*exp (-s)) (-a) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).neg.exp.const_mul a)
  have hg : HasDerivAt (smoothRay p r d F) (deriv (smoothRay p r d F) a) (a*exp (-(0:ℝ))) := by
    rw [neg_zero,exp_zero,mul_one]
    exact hf.hasDerivAt
  have hp : HasDerivAt (widthPath p a (r/a) d F) (deriv (smoothRay p r d F) a * -a) 0 := by
    unfold widthPath
    rw [mul_div_cancel₀ _ ha.ne']
    exact hg.comp 0 ht
  rw [hp.deriv]
  ring

theorem smooth_generated (hp : 2 < p) (hr : 0 < r) (hd : ∀ i, 0 < d i ∧ d i ≤ c)
    {R C : ℝ} {k : ℕ} (hR : 0 < R) (hC : 0 < C) (hk : 2 ≤ k) (he : Even k) :
    Generated p c r (smoothRay p r d (radialMarginal R C k)) := by
  obtain ⟨M,h⟩ := radial_bounded hR hC hk he
  refine .smooth hR hC hk he hd (fun a ha =>
    (h.ray_deriv hp ha hr (fun i => (hd i).1)).differentiableAt) ?_
  intro a ha hca hs
  have hd' (i : Fin m) := And.intro (hd i).1 ((hd i).2.trans hca.le)
  refine formula_of_identity hp ha hr hs hd' hR hC hk he ?_
  rw [widthPath_to_ray ha p r d _ (h.ray_deriv hp ha hr (fun i => (hd i).1)).differentiableAt]
  exact (widthintegral hp (div_pos hr ha) ((div_le_iff₀ ha).mpr (by nlinarith)) hd' hR hC hk he).2

end Lp.Width
end
#print axioms Lp.Width.smooth_generated
