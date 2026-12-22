import Restore4Endpoint
import ChordEndpoint

/-! §4.1. Supporting integrals, including the contact point v=0.
The strict inequality comes from the increase of N(v,·), even when φ(v·)
is constant. The slope argument is carried out for every admissible γ. -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier.ClosedLayer
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b γ : ℝ}

theorem closed_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) (v : ℝ) : Continuous (closedLens q v) := by
  unfold closedLens
  by_cases h : v = 0
  · simp only [if_pos h];fun_prop
  simp only [if_neg h]
  exact lens_cont hq _

theorem closed_mono (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) :
    StrictMonoOn (closedLens q v) (Ioi 0) := by
  rcases hv.eq_or_lt with h|h
  · subst v
    intro u hu t ht hut
    simp only [closedLens]
    exact sqrt_lt_sqrt (mul_nonneg zero_le_two (le_of_lt hu)) (mul_lt_mul_of_pos_left hut two_pos)
  intro u hu t ht hut
  rw [closedLens,closedLens,if_neg h.ne',if_neg h.ne']
  exact lens_mono hq h hu ht hut

theorem closed_lower (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (hu : 0 < u) :
    √u*phiLobe q (v*u) ≤ closedLens q v u := by
  rcases hv.eq_or_lt with h|h
  · subst v
    rw [closedLens,if_pos rfl,zero_mul,phiLobe,speed_zero hq,sqrt_mul zero_le_two,mul_comm]
  rw [closedLens,if_neg h.ne']
  exact lens_lower hq h hu

/-! Positive supporting integral at a fixed interpolation point. -/

def kernelJ (q v r : ℝ) := ∫ s in Ioi (0:ℝ), exp (-s) / closedLens q v (r+s)
def tailJ (q v r : ℝ) := phiLobe q (v*r) * kernelJ q v r
def minorKernel (q v y r : ℝ) := exp (-r) * tailJ q v r * phiLobe q (y*r)
def minor (q v y : ℝ) := ∫ r in Ioi (0:ℝ), minorKernel q v y r

variable {r : ℝ}

theorem kernelJ_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (hr : 0 < r) :
    IntegrableOn (fun s => exp (-s) / closedLens q v (r+s)) (Ioi 0) := by
  have hc := closed_cont hq v
  apply ((integrableOn_exp_neg_Ioi 0).integrable.div_const (closedLens q v r)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  have hup := add_pos hr hs'
  rw [Real.norm_of_nonneg (div_pos (exp_pos _) (closed_pos hq hv hup)).le]
  apply div_le_div_of_nonneg_left (exp_pos _).le (closed_pos hq hv hr)
  exact (closed_mono hq hv hr hup (lt_add_of_pos_right _ hs')).le

theorem kernelJ_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (hr : 0 < r) :
    0 < kernelJ q v r := by
  exact integral_pos_Ioi (kernelJ_int hq hv hr) fun s hs =>
    div_pos (exp_pos _) (closed_pos hq hv (add_pos hr hs))

theorem kernelJ_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (hr : 0 < r) :
    kernelJ q v r ≤ 1 / closedLens q v r := by
  have h := setIntegral_mono_on (kernelJ_int hq hv hr)
    ((integrableOn_exp_neg_Ioi 0).integrable.div_const (closedLens q v r)) measurableSet_Ioi
    (fun s hs => div_le_div_of_nonneg_left (exp_pos _).le (closed_pos hq hv hr)
      (closed_mono hq hv hr (add_pos hr hs) (lt_add_of_pos_right r hs)).le)
  rwa [integral_div,integral_exp_neg_Ioi_zero] at h


theorem kernelJ_strict (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) :
    StrictAntiOn (kernelJ q v) (Ioi 0) := by
  intro r hr t ht h
  rw [kernelJ,kernelJ,← sub_pos,← integral_sub (kernelJ_int hq hv hr).integrable
    (kernelJ_int hq hv ht).integrable]
  apply integral_pos_Ioi ((kernelJ_int hq hv hr).integrable.sub (kernelJ_int hq hv ht).integrable)
  intro s hs
  apply sub_pos.mpr
  exact div_lt_div_of_pos_left (exp_pos _) (closed_pos hq hv (add_pos hr hs))
    (closed_mono hq hv (add_pos hr hs) (add_pos ht hs) (add_lt_add_right h _))

theorem tailJ_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (hr : 0 < r) :
    0 < tailJ q v r := mul_pos (phiLobe_pos hq _) (kernelJ_pos hq hv hr)

theorem tailJ_anti (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) :
    StrictAntiOn (tailJ q v) (Ioi 0) := by
  intro r hr t ht h

  change 0 < r at hr
  change 0 < t at ht
  have he := (phiLobe_anti hq).antitoneOn (mem_Ici.mpr (mul_nonneg hv hr.le))
    (mem_Ici.mpr (mul_nonneg hv ht.le)) (mul_le_mul_of_nonneg_left h.le hv)
  exact (mul_le_mul_of_nonneg_right he (kernelJ_pos hq hv ht).le).trans_lt
    (mul_lt_mul_of_pos_left (kernelJ_strict hq hv hr ht h) (phiLobe_pos hq _))

theorem tailJ_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (hr : 0 < r) :
    tailJ q v r ≤ r^(-(1/2:ℝ)) := by
  have h := phiLobe_pos hq (v*r)
  rw [tailJ,Real.rpow_neg hr.le,← Real.sqrt_eq_rpow,← one_div]
  apply le_trans (mul_le_mul_of_nonneg_left (kernelJ_bound hq hv hr) h.le)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (closed_pos hq hv hr) (sqrt_pos.mpr hr),
    one_mul,mul_comm]
  exact closed_lower hq hv hr

theorem tailJ_meas (hq : q ∈ Ioo (0:ℝ) (1/2)) (v : ℝ) : Measurable (tailJ q v) := by
  have hc := closed_cont hq v
  have hp := phiLobe_cont hq
  have hm : Measurable (Function.uncurry (fun r s : ℝ => exp (-s) / closedLens q v (r+s))) :=
    by unfold Function.uncurry; fun_prop
  have hk : Measurable (kernelJ q v) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))).measurable
  unfold tailJ
  fun_prop

theorem minorKernel_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (y : ℝ) :
    IntegrableOn (minorKernel q v y) (Ioi 0) := by
  have ht := tailJ_meas hq v
  have hc := phiLobe_cont hq
  have hm : Measurable (minorKernel q v y) := by unfold minorKernel; fun_prop
  apply ((Mixing.gamma_int (by norm_num : (0:ℝ) < 1/2)).integrable.mul_const 2).mono'
    hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have h := tailJ_pos hq hv (show 0 < r from hr)
  rw [minorKernel,Real.norm_of_nonneg (mul_pos (mul_pos (exp_pos _) h) (phiLobe_pos hq _)).le]
  dsimp only [Mixing.gammaWeight]
  rw [show (1:ℝ)/2-1 = -(1/2) by norm_num]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (tailJ_bound hq hv hr) (exp_pos _).le)
    (phiLobe_bound hq _) (phiLobe_pos hq _).le
      (mul_nonneg (exp_pos _).le (Real.rpow_nonneg (le_of_lt hr) _))

theorem kernelJ_shift (q v r : ℝ) :
    (∫ u in Ioi r, exp (-u) / closedLens q v u) = exp (-r)*kernelJ q v r := by
  let f := fun x : ℝ => r+x
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt f 1 (Ioi 0) x :=
    fun x _ => ((hasDerivAt_id' x).const_add r).hasDerivWithinAt
  have hi : InjOn f (Ioi (0:ℝ)) := fun _ _ _ _ he => add_left_cancel he
  have he : f '' Ioi (0:ℝ) = Ioi r := by
    apply Subset.antisymm
    · rintro t ⟨x,hx,rfl⟩
      exact mem_Ioi.mpr (lt_add_of_pos_right r (show 0 < x from hx))
    exact fun z hz => ⟨z-r,mem_Ioi.mpr (sub_pos.mpr (show r < z from hz)),by dsimp [f]; ring⟩
  have h := integral_image_eq_integral_abs_deriv_smul (f' := fun _ => 1)
    measurableSet_Ioi hd hi (fun u => exp (-u)/closedLens q v u)
  rw [he] at h
  rw [h,kernelJ,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  simp only [f,abs_one,one_smul,neg_add,exp_add,mul_div_assoc]

def cone (q v y u r : ℝ) :=
  (Iio u).indicator (fun r => phiLobe q (y*r)*phiLobe q (v*r) * (exp (-u)/closedLens q v u)) r

theorem cone_meas (hq : q ∈ Ioo (0:ℝ) (1/2)) (v y : ℝ) :
    Measurable (Function.uncurry (cone q v y)) := by
  have hl := closed_cont hq v
  have hp := phiLobe_cont hq
  have he : Function.uncurry (cone q v y) = {p : ℝ × ℝ | p.2 < p.1}.indicator
      (fun p => phiLobe q (y*p.2)*phiLobe q (v*p.2)*(exp (-p.1)/closedLens q v p.1)) := by
    ext p
    simp [Function.uncurry,cone,Set.indicator]
  rw [he]
  exact Measurable.indicator (by fun_prop) (measurableSet_lt measurable_snd measurable_fst)

theorem cone_nonneg (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (y : ℝ)
    (hu : 0 < u) (r : ℝ) : 0 ≤ cone q v y u r := by
  apply indicator_nonneg
  exact fun x _ => (mul_pos (mul_pos (phiLobe_pos hq _) (phiLobe_pos hq _))
    (div_pos (exp_pos _) (closed_pos hq hv hu))).le

theorem cone_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (v y u : ℝ) :
    IntegrableOn (cone q v y u) (Ioi 0) := by
  unfold cone
  rw [IntegrableOn,integrable_indicator_iff measurableSet_Iio,IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio,inter_comm,Ioi_inter_Iio]
  exact (phi_cross_int hq y v u).integrable.mul_const _

theorem cone_inner (q v y u : ℝ) :
    (∫ r in Ioi (0:ℝ), cone q v y u r) =
      (∫ r in Ioo (0:ℝ) u, phiLobe q (y*r)*phiLobe q (v*r))*(exp (-u)/closedLens q v u) := by
  unfold cone
  rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    inter_comm,Ioi_inter_Iio,integral_mul_const]

theorem cone_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) (hv : 0 ≤ v) (hu : 0 < u) :
    (∫ r in Ioi (0:ℝ), cone q v y u r) ≤ exp (-u)*closedLens q y u := by
  have hl := closed_pos hq hv hu
  rw [cone_inner]
  apply le_trans (mul_le_mul_of_nonneg_right (closed_cross hq hy hv hu)
    (div_pos (exp_pos _) hl).le)
  exact le_of_eq (by field_simp)

theorem cone_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) (hv : 0 ≤ v) :
    Integrable (Function.uncurry (cone q v y))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hm := cone_meas hq v y
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall (fun u => (cone_int hq v y u).integrable),?_⟩
  apply (closed_int hq hy).integrable.mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change ‖∫ r in Ioi (0:ℝ), ‖cone q v y u r‖‖ ≤ exp (-u)*closedLens q y u
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp_rw [fun r => Real.norm_of_nonneg (cone_nonneg hq hv y hu r)]
  exact cone_bound hq hy hv hu

theorem cone_outer (q v y : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ u in Ioi (0:ℝ), cone q v y u r) = minorKernel q v y r := by
  have he : (fun u => cone q v y u r) = (Ioi r).indicator
      (fun u => phiLobe q (y*r)*phiLobe q (v*r)*(exp (-u)/closedLens q v u)) := by
    ext u
    simp [cone,Set.indicator]
  rw [he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hr.le), integral_const_mul,kernelJ_shift,
    minorKernel,tailJ]
  ring

theorem minor_repr (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) (hv : 0 ≤ v) :
    minor q v y = ∫ u in Ioi (0:ℝ), ∫ r in Ioi (0:ℝ), cone q v y u r := by
  rw [integral_integral_swap (f := cone q v y) (cone_integrable hq hy hv)]
  exact (setIntegral_congr_fun measurableSet_Ioi (fun _ hr => cone_outer q v y hr)).symm


theorem support_rep (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) (hv : 0 ≤ v) :
    supportI q v y = minor q v y / √2 := by
  rw [supportI,minor_repr hq hy hv]
  simp_rw [inner,cone_inner]

theorem minor_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) :
    Continuous (minor q v) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  refine continuousAt_of_dominated (F := minorKernel q v)
    (Eventually.of_forall fun t => (minorKernel_int hq hv t).integrable.aestronglyMeasurable)
    ?_ ((Mixing.gamma_int (by norm_num : (0:ℝ) < 1/2)).integrable.mul_const 2) ?_
  · refine Eventually.of_forall fun t => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have h := tailJ_pos hq hv (show 0 < r from hr)
    rw [minorKernel,Real.norm_of_nonneg (mul_pos (mul_pos (exp_pos _) h) (phiLobe_pos hq _)).le]
    dsimp only [Mixing.gammaWeight]
    rw [show (1:ℝ)/2-1 = -(1/2) by norm_num]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (tailJ_bound hq hv hr) (exp_pos _).le)
      (phiLobe_bound hq _) (phiLobe_pos hq _).le
        (mul_nonneg (exp_pos _).le (Real.rpow_nonneg (le_of_lt hr) _))
  filter_upwards with r
  have hc := phiLobe_cont hq
  unfold minorKernel
  fun_prop

def ψ (q γ t : ℝ) := exp (-(γ-gammaLobe q)*t) * psiLobe q t

theorem ψ_eq (q γ t : ℝ) : ψ q γ t = exp (-γ*t)*curvature q t*phiLobe q t/2 := by
  rw [ψ,psiLobe,← mul_div_assoc,← mul_assoc,← mul_assoc,← exp_add]
  congr 4
  ring

theorem ψ_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (γ t : ℝ) : 0 < ψ q γ t :=
  mul_pos (exp_pos _) (psiLobe_pos hq _)

theorem ψ_anti (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ) :
    AntitoneOn (ψ q γ) (Ici 0) := by
  intro x hx y hy h
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h
    (neg_nonpos.mpr (sub_nonneg.mpr hγ)))) (psiLobe_anti hq hx hy h)
    (psiLobe_pos hq _).le (exp_pos _).le

theorem ψ_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ) (hx : 0 ≤ x) :
    ψ q γ x ≤ 1 := by
  rw [ψ_eq,div_le_one two_pos]
  have he := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ((gamma_pos hq).trans_le hγ).le) hx)
  exact (mul_le_of_le_one_left (phiLobe_pos hq _).le
    ((mul_le_of_le_one_left (curvature_pos hq _).le he).trans (curvature_range hq _).2)).trans
      (phiLobe_bound hq x)

theorem chart_deriv (hγ : 0 < γ) (hz : 1 ≤ z) :
    HasDerivAt (chart γ) (1/(γ*z^2)) z := by
  have h₀ := zero_lt_one.trans_le hz
  apply ((((hasDerivAt_const z (1:ℝ)).fun_div (hasDerivAt_id' z) h₀.ne').const_sub 1).div_const
    γ).congr_deriv
  field_simp
  norm_num

def minorSlope (q v y r : ℝ) :=
  exp (-r)*tailJ q v r*((curvature q (y*r) * phiLobe q (y*r)/2)*r)

def supportChord (q γ v z : ℝ) := minor q v (chart γ z)
def rescaled (q γ v z x : ℝ) :=
  exp (-x)*x*(ψ q γ ((z-1)*x/γ)*tailJ q v (z*x))

theorem minorSlope_meas (hq : q ∈ Ioo (0:ℝ) (1/2)) (v y : ℝ) :
    Measurable (minorSlope q v y) := by
  have ht := tailJ_meas hq v
  have hc := curvature_cont hq
  have hp := phiLobe_cont hq
  unfold minorSlope
  fun_prop

theorem minorSlope_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (y : ℝ)
    (hx : 0 < x) : ‖-minorSlope q v y x‖ ≤ Mixing.gammaWeight (3/2) x := by
  have h₁ := curvature_pos hq (y*x)
  have h₂ := phiLobe_pos hq (y*x)
  have h₃ := tailJ_pos hq hv hx
  have ha : curvature q (y*x)*phiLobe q (y*x)/2 ≤ 1 := by
    rw [div_le_one two_pos]
    exact (mul_le_of_le_one_left h₂.le (curvature_range hq _).2).trans (phiLobe_bound hq _)
  rw [minorSlope,norm_neg,Real.norm_of_nonneg (by positivity),Mixing.gammaWeight,
    show (3:ℝ)/2-1 = -(1/2)+1 by norm_num,Real.rpow_add_one hx.ne',← mul_assoc (exp (-x)) (x^(-(1/2:ℝ)))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (tailJ_bound hq hv hx) (exp_pos _).le)
    (mul_le_of_le_one_left hx.le ha) (by positivity) (by positivity)

/-- The integrand obtained by differentiating before exchanging u and r. -/
def dCone (q v y u r : ℝ) := cone q v y u r * (curvature q (y*r)/2*r)

theorem dCone_inner (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (hu : 0 < u) (y : ℝ) :
    (∫ r in Ioi (0:ℝ), dCone q v y u r) = -√2*(exp (-u)*slopeM q v u y) := by
  have he : dCone q v y u = (Iio u).indicator (fun r =>
      -√2 * (exp (-u) * (rate q v y r / N q v u))) := by
    ext r
    unfold dCone cone
    by_cases hr : r ∈ Iio u
    · rw [indicator_of_mem hr,indicator_of_mem hr]
      have hn := closed_pos hq hv hu
      have hs : 0 < √(2:ℝ) := by positivity
      unfold rate slopePhi φ N
      field_simp
    rw [indicator_of_notMem hr,indicator_of_notMem hr,zero_mul]
  rw [he,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    inter_comm,Ioi_inter_Iio,integral_const_mul,integral_const_mul,integral_div,slopeM]

theorem dCone_outer (q v y : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ u in Ioi (0:ℝ), dCone q v y u r) = minorSlope q v y r := by
  unfold dCone
  rw [integral_mul_const,cone_outer q v y hr,minorKernel,minorSlope]
  ring

set_option maxHeartbeats 650000 in
theorem dCone_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) (hv : 0 ≤ v) :
    Integrable (Function.uncurry (dCone q v y))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hc := curvature_cont hq
  have hm : Measurable (Function.uncurry (dCone q v y)) :=
    (cone_meas hq v y).mul (show Measurable (fun p : ℝ × ℝ => curvature q (y*p.2)/2*p.2)
      by fun_prop)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · filter_upwards [(cone_integrable hq hy hv).prod_left_ae] with r hr
    exact hr.mul_const (curvature q (y*r)/2*r)
  apply (Mixing.gamma_int (by norm_num : (0:ℝ) < 3/2)).integrable.mono'
    hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change ‖∫ u in Ioi (0:ℝ), ‖dCone q v y u r‖‖ ≤ Mixing.gammaWeight (3/2) r
  have he : (∫ u in Ioi (0:ℝ), ‖dCone q v y u r‖) = minorSlope q v y r := by
    rw [← dCone_outer q v y hr]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact Real.norm_of_nonneg (mul_nonneg (cone_nonneg hq hv y hu r)
      (mul_nonneg (half_pos (curvature_pos hq (y*r))).le (le_of_lt hr)))
  rw [he,← norm_neg]
  exact minorSlope_bound hq hv y hr

theorem minor_before_swap (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (hy : 0 ≤ y) :
    HasDerivWithinAt (minor q v) (√2*(∫ u in Ioi (0:ℝ), exp (-u)*slopeM q v u y)) (Ici 0) y := by
  have hd := (supportI_deriv hq hv hy).const_mul (√2)
  have hs : 0 < √(2:ℝ) := by positivity
  have he (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : minor q v t = √2 * supportI q v t := by
    rw [support_rep hq ht hv,← mul_div_assoc,mul_div_cancel_left₀ _ hs.ne']
  exact hd.congr he (he _ hy)

theorem interchange_derivative (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (hy : 0 ≤ y) :
    √2*(∫ u in Ioi (0:ℝ), exp (-u)*slopeM q v u y) =
      -(∫ r in Ioi (0:ℝ), minorSlope q v y r) := by
  have he : (∫ r in Ioi (0:ℝ), minorSlope q v y r) =
      -√2*(∫ u in Ioi (0:ℝ), exp (-u)*slopeM q v u y) := by
    rw [← integral_const_mul]
    have hi := integral_integral_swap (f := dCone q v y) (dCone_integrable hq hy hv)
    refine Eq.trans ?_ (hi.symm.trans ?_)
    · exact (setIntegral_congr_fun measurableSet_Ioi (fun _ hr => dCone_outer q v y hr)).symm
    exact setIntegral_congr_fun measurableSet_Ioi (fun _ hu => dCone_inner hq hv hu y)
  rw [he,neg_mul,neg_neg]

theorem minor_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) (hy : 0 < y) :
    HasDerivAt (minor q v) (-(∫ r in Ioi (0:ℝ), minorSlope q v y r)) y :=
  ((minor_before_swap hq hv hy.le).hasDerivAt (Ici_mem_nhds hy)).congr_deriv
    (interchange_derivative hq hv hy.le)


theorem rescale_formula (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ) (hz : 1 ≤ z) (v x : ℝ) :
    rescaled q γ v z x = z * minorSlope q v (chart γ z) (z*x) / z^2 := by
  have h₁ := (gamma_pos hq).trans_le hγ
  have h₂ := zero_lt_one.trans_le hz
  have he : chart γ z*(z*x) = (z-1)*x/γ := by
    unfold chart
    field_simp
  rw [rescaled,minorSlope,he,ψ_eq,show -γ*((z-1)*x/γ) =
    - (z*x) + x by field_simp; ring, exp_add,exp_neg x]
  have hx := exp_pos x
  field_simp

theorem chord_deriv_within (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ) (hv : 0 ≤ v) (hz : 1 ≤ z) :
    HasDerivWithinAt (supportChord q γ v)
      (-(∫ x in Ioi (0:ℝ), rescaled q γ v z x)/γ) (Ici 1) z := by
  have h₁ := (gamma_pos hq).trans_le hγ
  have h₂ := zero_lt_one.trans_le hz
  have hy := chart_nonneg h₁ hz
  have hd := (minor_before_swap hq hv hy).comp z (chart_deriv h₁ hz).hasDerivWithinAt
    (fun _ ht => chart_nonneg h₁ ht)
  apply hd.congr_deriv
  rw [interchange_derivative hq hv hy]
  simp_rw [rescale_formula hq hγ hz]
  rw [integral_div,integral_const_mul,integral_comp_mul_left_Ioi _ _ h₂,mul_zero,smul_eq_mul]
  field_simp

theorem chord_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ) (hv : 0 ≤ v) (hz : 1 < z) :
    HasDerivAt (supportChord q γ v)
      (-(∫ x in Ioi (0:ℝ), rescaled q γ v z x)/γ) z :=
  (chord_deriv_within hq hγ hv hz.le).hasDerivAt (Ici_mem_nhds hz)

theorem inner_rescaled (q γ v z x : ℝ) :
    (∫ s in Ioi (0:ℝ), x * exp (-x-s) * manuscriptPsi q γ ((z-1)*x/γ) *
      (φ q (v*(z*x)) / N q v (z*x+s))) = rescaled q γ v z x / √2 := by
  rw [rescaled,tailJ,kernelJ,← mul_assoc (ψ _ _ _),← integral_const_mul,← integral_const_mul,
    ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp only
  rw [sub_eq_add_neg (-x),exp_add,ψ_eq,manuscriptPsi,manuscriptPhi,φ,N,
    div_div_div_cancel_right₀ (by positivity : √(2:ℝ) ≠ 0)]
  ring

/-- Supporting double integral after u = r+s and r = zx, valid through z = 1. -/
theorem support_deriv_double (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ)
    (hv : 0 ≤ v) (hz : 1 ≤ z) :
    HasDerivWithinAt (fun t => supportI q v (chart γ t))
      (-(∫ x in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), x * exp (-x-s) *
        manuscriptPsi q γ ((z-1)*x/γ) * (φ q (v*(z*x)) / N q v (z*x+s))) / γ)
      (Ici 1) z := by
  have he (t : ℝ) (ht : t ∈ Ici (1:ℝ)) :
      supportI q v (chart γ t) = supportChord q γ v t / √2 :=
    support_rep hq (chart_nonneg ((gamma_pos hq).trans_le hγ) ht) hv
  apply HasDerivWithinAt.congr _ he (he z hz)
  apply ((chord_deriv_within hq hγ hv hz).div_const (√2)).congr_deriv
  simp_rw [inner_rescaled, integral_div]
  ring

/-- At z = 1 the argument of ψ is zero and zx = x. -/
theorem support_deriv_right (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ)
    (hv : 0 ≤ v) :
    HasDerivWithinAt (fun t => supportI q v (chart γ t))
      (-(∫ x in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), x * exp (-x-s) *
        manuscriptPsi q γ 0 * (φ q (v*x) / N q v (x+s))) / γ) (Ici 1) 1 := by
  simpa only [sub_self,zero_mul,zero_div,one_mul] using support_deriv_double hq hγ hv le_rfl

theorem rescaled_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ) (hv : 0 ≤ v) (hz : 1 ≤ z) :
    IntegrableOn (rescaled q γ v z) (Ioi 0) := by
  have ht := tailJ_meas hq v
  have hp : Continuous (ψ q γ) := by
    have hc := psiLobe_cont hq
    unfold ψ
    fun_prop
  have hm : Measurable (rescaled q γ v z) := by unfold rescaled; fun_prop
  apply (Mixing.gamma_int (by norm_num : (0:ℝ) < 3/2)).integrable.mono'
    hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  have hz' := zero_lt_one.trans_le hz
  have hs := mul_pos hz' hx
  have h₀ := div_nonneg (mul_nonneg (sub_nonneg.mpr hz) hx.le) ((gamma_pos hq).trans_le hγ).le
  have h₁ := ψ_pos hq γ ((z-1)*x/γ)
  have h₂ := tailJ_pos hq hv hs
  rw [rescaled,Real.norm_of_nonneg (by positivity),Mixing.gammaWeight,
    show (3:ℝ)/2-1 = -(1/2)+1 by norm_num,Real.rpow_add_one hx.ne',
    mul_comm (x^(-(1/2:ℝ))),← mul_assoc (exp (-x)) x]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ((mul_le_of_le_one_left h₂.le (ψ_bound hq hγ h₀)).trans
    ((tailJ_anti hq hv).antitoneOn (mem_Ioi.mpr hx) (mem_Ioi.mpr hs)
      (le_mul_of_one_le_left hx.le hz))).trans (tailJ_bound hq hv hx)

/-- The rescaled integral decreases strictly starting at z = 1, even for v = 0. -/
theorem rescaled_strict_anti (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ) (hv : 0 ≤ v) :
    StrictAntiOn (fun z => ∫ x in Ioi (0:ℝ), rescaled q γ v z x) (Ici 1) := by
  intro z hz t ht h
  change 1 ≤ z at hz
  change 1 ≤ t at ht
  dsimp only
  have hi : IntegrableOn (fun x => rescaled q γ v z x - rescaled q γ v t x) (Ioi 0) :=
    (rescaled_int hq hγ hv hz).integrable.sub (rescaled_int hq hγ hv ht).integrable
  rw [← sub_pos,← integral_sub (rescaled_int hq hγ hv hz).integrable
    (rescaled_int hq hγ hv ht).integrable]
  apply integral_pos_Ioi hi
  intro x hx
  rw [sub_pos,rescaled,rescaled]
  apply mul_lt_mul_of_pos_left _ (mul_pos (exp_pos _) hx)
  have hxz := mul_pos (zero_lt_one.trans_le hz) hx
  have hxt := mul_pos (zero_lt_one.trans_le ht) hx
  have h₁ := div_nonneg (mul_nonneg (sub_nonneg.mpr hz) hx.le) ((gamma_pos hq).trans_le hγ).le
  have h₂ := div_nonneg (mul_nonneg (sub_nonneg.mpr ht) hx.le) ((gamma_pos hq).trans_le hγ).le
  have hl := (tailJ_anti hq hv) (mem_Ioi.mpr hxz) (mem_Ioi.mpr hxt)
    (mul_lt_mul_of_pos_right h hx)
  have hp := (ψ_anti hq hγ) (mem_Ici.mpr h₁) (mem_Ici.mpr h₂)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_right h.le 1) hx.le) ((gamma_pos hq).trans_le hγ).le)
  exact (mul_le_mul_of_nonneg_right hp (tailJ_pos hq hv hxt).le).trans_lt
    (mul_lt_mul_of_pos_left hl (ψ_pos hq γ _))


/-- Monotonicity of the actual support derivative, including its right value at one. -/
theorem support_deriv_strict (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ)
    (hv : 0 ≤ v) :
    StrictMonoOn (derivWithin (fun z => supportI q v (chart γ z)) (Ici 1)) (Ici 1) := by
  have he (z : ℝ) (hz : 1 ≤ z) :
      derivWithin (fun t => supportI q v (chart γ t)) (Ici 1) z =
        -((∫ x in Ioi (0:ℝ), rescaled q γ v z x) / √2) / γ := by
    rw [(support_deriv_double hq hγ hv hz).derivWithin (uniqueDiffOn_Ici _ _ hz)]
    simp_rw [inner_rescaled,integral_div]
  intro z hz t ht h
  rw [he z hz,he t ht]
  apply div_lt_div_of_pos_right _ ((gamma_pos hq).trans_le hγ)
  exact neg_lt_neg (div_lt_div_of_pos_right (rescaled_strict_anti hq hγ hv hz ht h) (by positivity))

theorem support_strict (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ) (hv : 0 ≤ v) :
    StrictConvexOn ℝ (Ioi 1) (fun z => supportI q v (chart γ z)) := by
  have hc : ContinuousOn (fun z => supportChord q γ v z / √2) (Ioi 1) :=
    fun z hz => ((chord_deriv hq hγ hv hz).div_const (√2)).continuousAt.continuousWithinAt
  have he : ContinuousOn (fun z => supportI q v (chart γ z)) (Ioi 1) :=
    hc.congr (fun _ hz => support_rep hq (chart_pos ((gamma_pos hq).trans_le hγ) hz).le hv)
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _) he
  rw [interior_Ioi]
  intro z hz t ht h
  change 1 < z at hz
  change 1 < t at ht
  have hm := support_deriv_strict hq hγ hv (mem_Ici.mpr hz.le) (mem_Ici.mpr ht.le) h
  rwa [derivWithin_of_mem_nhds (Ici_mem_nhds hz),derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at hm

theorem support_closed (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ) (hv : 0 ≤ v) :
    StrictConvexOn ℝ (Ici 1) (fun z => supportI q v (chart γ z)) :=
  strict_endpoint (support_deriv_right hq hγ hv).continuousWithinAt (support_strict hq hγ hv)

theorem comparison_strict (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : gammaLobe q ≤ γ) :
    StrictConvexOn ℝ (Ici 1) (curve q γ) := by
  have hγ₀ := (gamma_pos hq).trans_le hγ
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy hxy a b ha hb hab
  let z := a • x + b • y
  have hz : z ∈ Ici (1:ℝ) := (convex_Ici (1:ℝ) (𝕜 := ℝ)) hx hy ha.le hb.le hab
  let v := chart γ z
  have hv := chart_nonneg hγ₀ hz
  have hh : supportI q v v < a • supportI q v (chart γ x) + b • supportI q v (chart γ y) :=
    (support_closed hq hγ hv).2 hx hy hxy ha hb hab
  rw [support_exact hq hv,smul_eq_mul,smul_eq_mul] at hh
  change comparisonExt q v < _
  rw [smul_eq_mul,smul_eq_mul]
  exact hh.trans_le (add_le_add
    (mul_le_mul_of_nonneg_left (support_le hq (chart_nonneg hγ₀ hx) hv) ha.le)
    (mul_le_mul_of_nonneg_left (support_le hq (chart_nonneg hγ₀ hy) hv) hb.le))

end Lp.Arc.Fourier.ClosedLayer
end

#print axioms Lp.Arc.Fourier.ClosedLayer.support_deriv_right
#print axioms Lp.Arc.Fourier.ClosedLayer.support_deriv_strict
#print axioms Lp.Arc.Fourier.ClosedLayer.support_closed
#print axioms Lp.Arc.Fourier.ClosedLayer.comparison_strict
