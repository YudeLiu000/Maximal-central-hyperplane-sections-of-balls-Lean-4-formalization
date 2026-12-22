import Increase
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Differentiability of the section volume on positive squared coordinates

Replace the sharp sublevel indicator by a smooth, compactly supported
function of the homogeneous gauge. Integrating over the level first
recovers the volume with a positive factor independent of the normal.
A local reflection then puts all integrals on a single compact set.
-/

noncomputable section
open MeasureTheory Set Real Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace Lp
namespace SmoothVolume

section Compact
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]

/-- Local joint C¹ regularity permits differentiation on a fixed compact domain. -/
theorem integral_diff {F : X × Y → ℝ} {a : X} {K : Set Y} (hk : IsCompact K)
    (hs : ∀ᶠ b in 𝓝 a, ∀ y : Y, ContDiffAt ℝ 1 F (b,y)) :
    DifferentiableAt ℝ (fun b => ∫ y in K, F (b,y) ∂μ) a := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let L : X →L[ℝ] X × Y := (ContinuousLinearMap.id ℝ X).prod 0
  let D := fun p : X × Y => (fderiv ℝ F p).comp L
  have hd (b : X) (hb : b ∈ Metric.closedBall a r) (y : Y) :
      HasFDerivAt (fun x => F (x,y)) (D (b,y)) b := by
    have hby := ((hsub hb y).differentiableAt le_rfl).hasFDerivAt
    have hin : HasFDerivAt (fun x => (x,y)) L b :=
      (hasFDerivAt_id b).prodMk (hasFDerivAt_const y b)
    exact hby.comp b hin
  have dc (p : X × Y) (hp : p.1 ∈ Metric.closedBall a r) : ContinuousAt D p := by
    have hfd : ContDiffAt ℝ 0 (fderiv ℝ F) p :=
      (hsub hp p.2).fderiv_right (by norm_num)
    exact (hfd.clm_comp contDiffAt_const).continuousAt
  have hkc := (isCompact_closedBall a r).prod hk
  have hdK : ContinuousOn D (Metric.closedBall a r ×ˢ K) :=
    fun p hp => (dc p hp.1).continuousWithinAt
  obtain ⟨C,hC⟩ := hkc.exists_bound_of_continuousOn hdK
  have ha : a ∈ Metric.closedBall a r := Metric.mem_closedBall_self hr.le
  have hc (b) (hb : b ∈ Metric.closedBall a r) : Continuous (fun y => F (b,y)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (hsub hb y).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have hdca : Continuous (fun y => D (a,y)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (dc (a,y) ha).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have hm : ∀ᶠ b in 𝓝 a, AEStronglyMeasurable (fun y => F (b,y)) (μ.restrict K) := by
    filter_upwards [Metric.closedBall_mem_nhds a hr] with b hb
    exact (hc b hb).aestronglyMeasurable
  have hi : IntegrableOn (fun y => F (a,y)) K μ :=
    (hc a ha).continuousOn.integrableOn_compact hk
  have hib : IntegrableOn (fun _ => C) K μ :=
    continuousOn_const.integrableOn_compact hk
  have hbnd : ∀ᵐ y ∂μ.restrict K, ∀ b ∈ Metric.ball a r, ‖D (b,y)‖ ≤ C := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with y hy
    exact fun b hb => hC (b,y) ⟨Metric.ball_subset_closedBall hb,hy⟩
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun b y => F (b,y)) (F' := fun b y => D (b,y))
    hr hm hi hdca.aestronglyMeasurable hbnd hib
    (Eventually.of_forall fun y b hb => hd b (Metric.ball_subset_closedBall hb) y)).differentiableAt

end Compact

/-- Twice the cube of the positive part of 1-s. -/
def cutoff (s : ℝ) := |1-s| ^ 3 + (1-s) ^ 3
def weight (t : ℝ) := 6 * (1-t) ^ 2

theorem abs_pow_smooth {p : ℝ} (hp : 2 ≤ p) :
    ContDiff ℝ 1 (fun x : ℝ => |x| ^ p) := by
  have he : (fun x : ℝ => |x| ^ p) = fun x : ℝ => (x ^ 2) ^ (p/2) := by
    funext x
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg x), show (↑(2:ℕ) : ℝ) * (p/2) = p by norm_num; ring]
  rw [he]
  exact (contDiff_id.pow 2).rpow_const_of_le (m := 1) (by norm_num; linarith)

theorem cutoff_smooth : ContDiff ℝ 1 cutoff := by
  have h : ContDiff ℝ 1 (fun x : ℝ => |x| ^ 3) := by
    simpa using abs_pow_smooth (p := (↑(3:ℕ) : ℝ)) (by norm_num)
  have h₀ : ContDiff ℝ 1 (fun s : ℝ => 1-s) := contDiff_const.sub contDiff_id
  exact (h.comp h₀).add (h₀.pow 3)

theorem weight_cont : Continuous weight := by unfold weight; fun_prop

theorem weight_int (s : ℝ) : (∫ t in s..(1:ℝ), weight t) = 2 * (1-s)^3 := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => -2*(1-t)^3) (weight t) t := by
    convert ((((hasDerivAt_id' t).const_sub 1).fun_pow 3).const_mul (-2)) using 1
    unfold weight
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (weight_cont.intervalIntegrable _ _)]
  ring

theorem cutoff_layers {s : ℝ} (hs : 0 ≤ s) :
    cutoff s = ∫ t in Ioc (0:ℝ) 1, (Ici s).indicator weight t := by
  rw [← integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Ici]
  have he : Icc (0:ℝ) 1 ∩ Ici s = Icc s 1 := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Ici]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hs.trans h.1,h.2⟩,h.1⟩⟩
  rw [he,cutoff]
  rcases le_or_gt s 1 with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h, weight_int]
    ring
  rw [Icc_eq_empty_of_lt h, setIntegral_empty, abs_of_nonpos (sub_nonpos.mpr h.le)]
  ring

def multiplier (d : ℕ) (p : ℝ) :=
  ∫ t in Ioc (0:ℝ) 1, weight t * (t ^ (1/p)) ^ d

theorem multiplier_pos (d : ℕ) {p : ℝ} (hp : 0 < p) : 0 < multiplier d p := by
  have hc : Continuous (fun t : ℝ => weight t * (t ^ (1/p)) ^ d) :=
    weight_cont.mul ((Real.continuous_rpow_const (by positivity : 0 ≤ 1/p)).pow d)
  rw [multiplier, ← intervalIntegral.integral_of_le zero_le_one]
  apply intervalIntegral.integral_pos zero_lt_one hc.continuousOn
  · intro t ht
    have ht' := ht.1
    unfold weight
    positivity
  refine ⟨1/2, by constructor <;> norm_num, ?_⟩
  unfold weight
  have hx : (0:ℝ) < 1 - 1/2 := by norm_num
  positivity


section Layer
variable {n : ℕ} {p : ℝ}

/-- The unnormalized p-th power of the norm. -/
def gauge (p : ℝ) (x : E n) := ∑ i, |x i| ^ p

def levels (a : E n) (e : E n ≃ₗᵢ[ℝ] E n) (p t : ℝ) : Set (plane a) :=
  {x | gauge p (e (x : E n)) ≤ t}

def domain (a : E n) := Metric.closedBall (0 : plane a) (√(n : ℝ))

theorem compact_domain (a : E n) : IsCompact (domain a) := isCompact_closedBall _ _

theorem level_sub (a : E n) (e : E n ≃ₗᵢ[ℝ] E n) (hp : 0 < p) {t : ℝ} (ht : t ≤ 1) :
    levels a e p t ⊆ domain a := by
  intro x hx
  have h := ball_bound (x := e (x : E n)) hp (le_trans hx ht)
  rw [LinearIsometryEquiv.norm_map] at h
  rw [domain, Metric.mem_closedBall, dist_zero_right]
  exact h

theorem level_scale (a : E n) (e : E n ≃ₗᵢ[ℝ] E n) (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    levels a e p t = (t ^ (1/p)) • levels a e p 1 := by
  let r := t ^ (1/p)
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have hpow : r ^ p = t := by
    rw [show r = t ^ (1/p) from rfl, ← Real.rpow_mul ht.le,
        one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  have he (y : plane a) : gauge p (e ((r • y : plane a) : E n)) = t * gauge p (e (y : E n)) := by
    change gauge p (e (r • (y : E n))) = _
    rw [map_smul]
    simp only [gauge, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr,
      Real.mul_rpow hr.le (abs_nonneg _), ← Finset.mul_sum, hpow]
  ext x
  constructor
  · intro hx
    refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
    have h := he (r⁻¹ • x)
    rw [smul_inv_smul₀ hr.ne' x] at h
    change gauge p (e (x : E n)) ≤ t at hx
    change gauge p (e ((r⁻¹ • x : plane a) : E n)) ≤ 1
    rw [h] at hx
    exact (mul_le_mul_iff_right₀ ht).mp (hx.trans_eq (mul_one t).symm)
  rintro ⟨y,hy,rfl⟩
  change gauge p (e ((r • y : plane a) : E n)) ≤ t
  rw [he]
  exact (mul_le_mul_of_nonneg_left hy ht.le).trans_eq (mul_one _)

theorem level_measure (a : E n) (e : E n ≃ₗᵢ[ℝ] E n) (hp : 0 < p) {t : ℝ} (ht : 0 < t) :
    volume.real (levels a e p t) =
      (t ^ (1/p)) ^ Module.finrank ℝ (plane a) * volume.real (levels a e p 1) := by
  have hr := Real.rpow_nonneg ht.le (1/p)
  rw [level_scale a e hp ht, measureReal_def, Measure.addHaar_smul_of_nonneg volume hr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _), measureReal_def]


/-- Integrating first over levels of the gauge, then over the fixed plane. -/
theorem volume_formula (a : E n) (e : E n ≃ₗᵢ[ℝ] E n) (hp : 0 < p) :
    (∫ x in domain a, cutoff (gauge p (e (x : E n)))) =
      multiplier (Module.finrank ℝ (plane a)) p * sectionVol p (e a) := by
  let u := fun x : plane a => gauge p (e (x : E n))
  have hu : Continuous u := (power_cont n hp).comp (e.continuous.comp continuous_subtype_val)
  have hu₀ (x : plane a) : 0 ≤ u x :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  let g := fun (x : plane a) (t : ℝ) => (Ici (u x)).indicator weight t
  have hint : Integrable (Function.uncurry g)
      ((volume.restrict (domain a)).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    let S := {z : plane a × ℝ | u z.1 ≤ z.2}
    have hs : MeasurableSet S := (isClosed_le (hu.comp continuous_fst) continuous_snd).measurableSet
    have hg : Function.uncurry g = S.indicator (fun z => weight z.2) := by
      funext z
      by_cases h : z ∈ S
      · have h' : z.2 ∈ Ici (u z.1) := h
        exact (indicator_of_mem h' weight).trans (indicator_of_mem h (fun z => weight z.2)).symm
      · have h' : z.2 ∉ Ici (u z.1) := h
        exact (indicator_of_notMem h' weight).trans (indicator_of_notMem h (fun z => weight z.2)).symm
    rw [hg, Measure.prod_restrict]
    have hi : IntegrableOn (fun z => weight z.2) (domain a ×ˢ Icc (0:ℝ) 1) (volume.prod volume) :=
      (weight_cont.comp continuous_snd).continuousOn.integrableOn_compact
        ((compact_domain a).prod isCompact_Icc)
    have hsub : domain a ×ˢ Ioc (0:ℝ) 1 ⊆ domain a ×ˢ Icc (0:ℝ) 1 :=
      fun _ hz => ⟨hz.1,hz.2.1.le,hz.2.2⟩
    exact (hi.mono_set hsub).integrable.indicator hs
  calc
    _ = ∫ x in domain a, ∫ t in Ioc (0:ℝ) 1, g x t := by
      apply setIntegral_congr_fun (compact_domain a).measurableSet
      intro x _
      exact cutoff_layers (hu₀ x)
    _ = ∫ t in Ioc (0:ℝ) 1, ∫ x in domain a, g x t := integral_integral_swap hint
    _ = multiplier (Module.finrank ℝ (plane a)) p * volume.real (levels a e p 1) := by
      rw [multiplier, ← integral_mul_const]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have hmeas : MeasurableSet (levels a e p t) := (isClosed_le hu continuous_const).measurableSet
      have he : (fun x => g x t) = (levels a e p t).indicator (fun _ => weight t) := by
        funext x
        by_cases h : x ∈ levels a e p t
        · have h' : t ∈ Ici (u x) := h
          exact (indicator_of_mem h' weight).trans (indicator_of_mem h (fun _ => weight t)).symm
        have h' : t ∉ Ici (u x) := h
        exact (indicator_of_notMem h' weight).trans (indicator_of_notMem h (fun _ => weight t)).symm
      change (∫ x in domain a, g x t) = weight t * _ * _
      rw [he, setIntegral_indicator hmeas, inter_eq_right.mpr (level_sub a e hp ht.2),
        setIntegral_const, smul_eq_mul, level_measure a e hp ht.1]
      ring
    _ = _ := by rw [move_volume]; rfl

end Layer


section Moving
variable {n : ℕ} {p : ℝ}

def unitDir (b : E n) := ‖b‖⁻¹ • b

theorem unit_norm {b : E n} (hb : b ≠ 0) : ‖unitDir b‖ = 1 := by
  rw [unitDir, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb)]

theorem unit_volume {b : E n} (hb : b ≠ 0) : sectionVol p (unitDir b) = sectionVol p b := by
  have hv : plane (unitDir b) = plane b := by
    ext x
    change ⟪unitDir b,x⟫ = 0 ↔ ⟪b,x⟫ = 0
    rw [unitDir, inner_smul_left]
    simp [hb]
  let V := fun P : Submodule ℝ (E n) => (volume {x : P | (x : E n) ∈ ballP n p}).toReal
  exact congrArg V hv

theorem unit_smooth {b : E n} (hb : b ≠ 0) : ContDiffAt ℝ 1 unitDir b :=
  ((contDiffAt_norm ℝ hb).inv (norm_ne_zero_iff.mpr hb)).smul contDiffAt_id

theorem gauge_smooth (n : ℕ) (hp : 2 ≤ p) : ContDiff ℝ 1 (gauge (n := n) p) := by
  unfold gauge
  apply ContDiff.sum
  intro i _
  exact (abs_pow_smooth hp).comp (contDiff_piLp_apply 2 (i := i))

theorem flip_smooth {a b : E n} (hb : b ≠ 0) (hne : a + unitDir b ≠ 0) (x : plane a) :
    ContDiffAt ℝ 1 (fun z : E n × plane a => flipPlane a (unitDir z.1) z.2) (b,x) := by
  simp only [flipPlane, Submodule.reflection_singleton_apply, two_smul]
  have hh : ContDiffAt ℝ 1 (fun z : E n × plane a => a + unitDir z.1) (b,x) :=
    contDiffAt_const.add ((unit_smooth hb).comp (b,x) contDiffAt_fst)
  have hv : ContDiffAt ℝ 1 (fun z : E n × plane a => (z.2 : E n)) (b,x) :=
    ((plane a).subtypeL.contDiff.comp contDiff_snd).contDiffAt
  have h := ((hh.inner ℝ hv).div (hh.norm_sq ℝ) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))).smul hh
  exact (h.add h).sub hv


/-- An intrinsic Euclidean section has differentiable volume away from the zero normal. -/
theorem section_diff {b : E n} (hb : b ≠ 0) (hp : 2 ≤ p) :
    DifferentiableAt ℝ (sectionVol p) b := by
  let a := unitDir b
  have ha : ‖a‖ = 1 := unit_norm hb
  have hne : a + unitDir b ≠ 0 := by
    change a + a ≠ 0
    rw [← two_smul ℝ]
    exact smul_ne_zero two_ne_zero (norm_ne_zero_iff.mp (by rw [ha]; norm_num))
  have hw : ∀ᶠ c in 𝓝 b, c ≠ 0 ∧ a + unitDir c ≠ 0 :=
    (eventually_ne_nhds hb).and
      ((continuousAt_const.add (unit_smooth hb).continuousAt).eventually_ne hne)
  let F := fun z : E n × plane a => cutoff (gauge p (flipPlane a (unitDir z.1) (z.2 : E n)))
  have hs : ∀ᶠ c in 𝓝 b, ∀ x : plane a, ContDiffAt ℝ 1 F (c,x) := by
    filter_upwards [hw] with c hc
    intro x
    exact (cutoff_smooth.comp (gauge_smooth n hp)).contDiffAt.comp (c,x)
      (flip_smooth hc.1 hc.2 x)
  let k := multiplier (Module.finrank ℝ (plane a)) p
  have hp' : 0 < p := by linarith
  have hk : 0 < k := multiplier_pos _ hp'
  have hd := integral_diff (μ := volume) (compact_domain a) hs
  apply (hd.mul_const k⁻¹).congr_of_eventuallyEq
  filter_upwards [hw] with c hc
  change sectionVol p c = (∫ x in domain a, cutoff (gauge p
    (flipPlane a (unitDir c) (x : E n)))) * k⁻¹
  rw [← div_eq_mul_inv, volume_formula a _ hp', flip_normal (ha.trans (unit_norm hc.1).symm), unit_volume hc.1]
  exact (mul_div_cancel_left₀ _ hk.ne').symm

theorem roots_diff {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    DifferentiableAt ℝ roots x := by
  suffices ContDiffAt ℝ 1 roots x from this.differentiableAt le_rfl
  apply (contDiffAt_piLp 2).2
  intro i
  exact (contDiffAt_apply ℝ ℝ i x).sqrt (hx i).ne'

end Moving
end SmoothVolume

/-- The differentiability used in the proof of strict increase in dimension n+1. -/
theorem squared_regular {n : ℕ} {p : ℝ} (hn : 3 ≤ n) (hp : 2 < p) : SquaredRegular n p := by
  intro t ht
  have h : ∀ i, 0 < along n t i := by
    intro i
    unfold along
    split
    · exact ht.1
    exact ht.1.trans_le (small_bound hn ht.2.le)
  have hne : roots (along n t) ≠ 0 :=
    norm_ne_zero_iff.mp ((uniform_norm hn ⟨ht.1.le,ht.2.le⟩).trans_ne one_ne_zero)
  exact (SmoothVolume.section_diff hne hp.le).comp _ (SmoothVolume.roots_diff h)

end Lp
end

#print axioms Lp.squared_regular

