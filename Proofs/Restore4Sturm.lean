import ExactMeans
import S4Ratio
import ChordRate
import ScaleEdge
import FamilyShape
import Restore4Root

/-! # Differential comparison for two successive scale equations -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers
namespace Scale

variable {q j l x t : ℝ} {W W' F G K : ℝ → ℝ}

def avg (q : ℝ) (f : ℝ → ℝ) := intensity q * ∫ v, f v ∂mix (1/q)

structure Equation (q j l : ℝ) (W W' F G K : ℝ → ℝ) : Prop where
  fc : Continuous F
  gc : Continuous G
  fd : ∀ t, 0 < t → HasDerivAt F (-G t) t
  gd : ∀ t, 0 < t → HasDerivAt G (-K t) t
  wc : Continuous W
  wd : ∀ z, HasDerivAt W (W' z) z
  wp : ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ W z
  order : ∀ z, z * W' z = j * W z
  first : ∀ t, G t = avg q (fun v => W (v^2) * F (v^2*t))
  second : ∀ t, K t = avg q (fun v => W (v^2) * v^2 * G (v^2*t))
  mass : avg q (fun v => W (v^2)) = l
  mean : (3/2+j + (1 - 5/2*theta q))*l ≤
    (3/2+j+1)*avg q (fun v => W (v^2) * v^2)

private theorem support {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : v^2 ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,pow_le_one₀ hv.1.le hv.2.le⟩

private theorem mul_mem (ht : t ∈ Icc 0 x) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    v^2*t ∈ Icc 0 x := ⟨mul_nonneg (sq_nonneg _) ht.1,
      (mul_le_of_le_one_left ht.1 (support hv).2).trans ht.2⟩

private theorem Equation.tangent (h : Equation q j l W W' F G K)
    (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) (hf : ∀ y ∈ Icc 0 x, 0 ≤ F y) :
    0 ≤ G x ∧ ∀ z ∈ Ioo (0:ℝ) 1, 0 ≤ F (z*x) - F x - (1-z)*x*G x := by
  have hg (y : ℝ) (hy : y ∈ Icc 0 x) : 0 ≤ G y := by
    rw [h.first]
    apply mul_nonneg (intensity_pos hq).le
    apply integral_nonneg_of_ae
    filter_upwards [mix_range (q_domain hq)] with v hv
    exact mul_nonneg (h.wp _ (support hv)) (hf _ (mul_mem hy hv))
  refine ⟨hg x (right_mem_Icc.mpr hx),?_⟩
  have ha : AntitoneOn G (Icc 0 x) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) h.gc.continuousOn
      (f' := fun y => -K y) ?_ ?_
    · intro y hy
      rw [interior_Icc] at hy
      exact (h.gd y hy.1).hasDerivWithinAt
    intro y hy
    apply neg_nonpos.mpr
    rw [h.second]
    apply mul_nonneg (intensity_pos hq).le
    apply integral_nonneg_of_ae
    filter_upwards [mix_range (q_domain hq)] with v hv
    exact mul_nonneg (mul_nonneg (h.wp _ (support hv)) (sq_nonneg _))
      (hg _ (mul_mem (interior_subset hy) hv))
  intro z hz
  rcases hx.eq_or_lt with h₀|hx
  · subst x
    simp
  have hz₀ := mul_pos hz.1 hx
  have hz₁ := mul_lt_of_lt_one_left hx hz.2
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F (fun t => -G t) hz₁ h.fc.continuousOn
    (fun t ht => h.fd t (hz₀.trans ht.1))
  rw [eq_div_iff (sub_pos.mpr hz₁).ne'] at he
  have hn := ha ⟨(hz₀.trans ht.1).le,ht.2.le⟩ (right_mem_Icc.mpr hx.le) ht.2.le
  linarith only [he,mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hz₁.le)]

/-- The weighted difference in the integration by parts formula.
At z = v² the factor zω'(z)/ω(z) is the reciprocal of z^(-1/(2q))−1.
The measure of avg already contains the base scale density. -/
def scaleGap (q : ℝ) (W P : ℝ → ℝ) (x v : ℝ) :=
  W (v^2) * ((P (v^2*x) - P x) / ((v^2)^(-1/(2*q))-1))

private theorem denominator_pos {z : ℝ} (hq : 0 < q) (hz : z ∈ Ioo (0:ℝ) 1) :
    0 < z^(-1/(2*q))-1 := by
  rw [neg_div, Real.rpow_neg hz.1.le]
  exact sub_pos.mpr ((one_lt_inv₀ (Real.rpow_pos_of_pos hz.1 _)).mpr
    (Real.rpow_lt_one hz.1.le hz.2 (by positivity)))

private theorem gap_int {P Q : ℝ → ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 < x)
    (hw : Continuous W) (hp : Continuous P) (hc : Continuous Q)
    (hd : ∀ t, 0 < t → HasDerivAt P (-Q t) t) :
    Integrable (scaleGap q W P x) (mix (1/q)) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (0:ℝ) x))
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw.continuousOn (s := Icc (0:ℝ) 1))
  have hmeas : Measurable (scaleGap q W P x) := by unfold scaleGap; fun_prop
  apply ((w_int hq).1.norm.const_mul (N * (M*x))).mono' hmeas.aestronglyMeasurable
  filter_upwards [mix_range (q_domain hq)] with v hv
  have hz : v^2 ∈ Ioo (0:ℝ) 1 :=
    ⟨sq_pos_of_pos hv.1,pow_lt_one₀ hv.1.le hv.2 (by decide)⟩
  have hl := mul_pos hz.1 hx
  have hu := mul_lt_of_lt_one_left hx hz.2
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope P (fun t => -Q t) hu hp.continuousOn
    (fun t ht => hd t (hl.trans ht.1))
  have hm := hM t ⟨(hl.trans ht.1).le,ht.2.le⟩
  rw [← norm_neg,he,norm_div, Real.norm_of_nonneg (sub_nonneg.mpr hu.le),
    div_le_iff₀ (sub_pos.mpr hu),norm_sub_rev] at hm
  have hN' := hN _ (support hv)
  have hd' := denominator_pos hq.1 hz
  rw [scaleGap,norm_mul,norm_div,Real.norm_of_nonneg hd'.le,wLaw_eq,
    Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hz.2.le) hd'.le)]
  apply (mul_le_mul hN' (div_le_div_of_nonneg_right hm hd'.le)
    (by positivity) ((norm_nonneg _).trans hN')).trans_eq
  ring

set_option maxHeartbeats 800000 in
/-- Integrating by parts with W(z)(P(zx)−P(x)) gives an equality
before using the tangent line. The choice P(y) = −y also computes the weight mean. -/
theorem Equation.parts_value (h : Equation q j l W W' F G K) {P Q : ℝ → ℝ}
    (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 < x) (hp : Continuous P) (hc : Continuous Q)
    (hd : ∀ t, 0 < t → HasDerivAt P (-Q t) t) :
    x * avg q (fun v => W (v^2) * v^2 * Q (v^2*x)) +
      (3/2+j) * (l * P x - avg q (fun v => W (v^2) * P (v^2*x))) =
      avg q (scaleGap q W P x) := by
  let r := 3/2+j
  let A := fun v : ℝ => W (v^2) * v^2 * Q (v^2*x)
  let B := fun v : ℝ => W (v^2) * P (v^2*x)
  let C := fun v : ℝ => W (v^2)
  let H := fun v => x*A v - r*B v + (r*P x)*C v - scaleGap q W P x v
  let U := fun z => W z * (P (z*x) - P x)
  let V := fun z => W' z * (P (z*x) - P x) + W z * (-x * Q (z*x))
  have hW := h.wc
  have hU : Continuous U := by unfold U; fun_prop
  have hA : Continuous A := by unfold A; fun_prop
  have hB : Continuous B := by unfold B; fun_prop
  have hC : Continuous C := by unfold C; fun_prop
  have hi₁ := (int hq hA).const_mul x
  have hi₂ := (int hq hB).const_mul r
  have hi₃ := (int hq hC).const_mul (r*P x)
  have hi₄ := gap_int hq hx hW hp hc hd
  have hH : Integrable H (mix (1/q)) := ((hi₁.sub hi₂).add hi₃).sub hi₄
  have hH' : Measurable H := by unfold H scaleGap; fun_prop
  have hder (z : ℝ) (hz : z ∈ Ioc (0:ℝ) 1) : HasDerivAt U (V z) z := by
    have he : HasDerivAt (fun z => P (z*x) - P x) (-x * Q (z*x)) z := by
      convert ((hd _ (mul_pos hz.1 hx)).comp z
        ((hasDerivAt_id' z).mul_const x)).sub_const (P x) using 1
      ring
    exact (h.wd z).mul he
  have hh (w : ℝ) (hw : 0 < w) :
      -s q w * V (s q w) - 3/2*U (s q w) - U (s q w)/w = H (shrink q w) := by
    have hden : (s q w)^(-1/(2*q))-1 = w := by
      have := hq.1
      rw [s,← Real.rpow_mul (by positivity),show -2*q*(-1/(2*q))=1 by field_simp,
        Real.rpow_one,add_sub_cancel_left]
    unfold H A B C V U r scaleGap
    rw [← s_eq hq.1 hw,hden,mul_div_assoc (W (s q w)) _ w]
    linarith only [congrArg (fun z => z * (P (s q w*x) - P x)) (h.order (s q w))]
  have he := parts_equal hq (G := U) (by simp [U]) hU.continuousAt hder hH hH' hh
  have he₂ := integral_add (hi₁.sub hi₂) hi₃
  have he₃ := integral_sub ((hi₁.sub hi₂).add hi₃) hi₄
  simp only [Pi.sub_apply,Pi.add_apply] at he₃
  simp only [Pi.sub_apply] at he₂
  unfold H at he
  rw [he₃,he₂,integral_sub hi₁ hi₂,integral_const_mul,integral_const_mul,
    integral_const_mul] at he
  change x * avg q A + r * (l * P x - avg q B) = _
  rw [← show avg q C = l from h.mass]
  unfold avg
  linarith only [congrArg (fun z : ℝ => intensity q * z) he]

/-- The first line of the comparison for F, before the convexity estimate. -/
theorem Equation.parts_identity (h : Equation q j l W W' F G K)
    (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) :
    x*K x + (3/2+j)*(l*F x-G x) = avg q (scaleGap q W F x) := by
  rcases hx.eq_or_lt with h₀|hx
  · subst x
    have he : G 0 = l*F 0 := by
      rw [h.first,← h.mass]
      simp only [avg,mul_zero,integral_mul_const,mul_assoc]
    simp [he,avg,scaleGap]
  rw [h.second x,h.first x]
  exact h.parts_value hq hx h.fc h.gc h.fd

private theorem Equation.weight_mean (h : Equation q j l W W' F G K)
    (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    (1-5/2*theta q)*l ≤ avg q (fun v => W (v^2) * wLaw q (v^2)) := by
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun y => -y) (-(1:ℝ)) t :=
    fun t _ => (hasDerivAt_id' t).neg
  have he := h.parts_value (P := fun y => -y) (Q := fun _ => 1) hq zero_lt_one
    continuous_id'.neg continuous_const hd
  have hr : scaleGap q W (fun y => -y) 1 = fun v => W (v^2) * wLaw q (v^2) := by
    ext v
    simp only [scaleGap,wLaw_eq,mul_one,neg_sub_neg]
  rw [hr] at he
  simp only [mul_one,one_mul,mul_neg] at he
  have hneg : avg q (fun v => -(W (v^2) * v^2)) = -avg q (fun v => W (v^2) * v^2) := by
    simp only [avg,integral_neg,mul_neg]
  rw [hneg] at he
  linarith only [he,h.mean]

/-- The second line of the comparison, retaining the exact weighted mean. -/
theorem Equation.tangent_bound (h : Equation q j l W W' F G K)
    (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) (hf : ∀ y ∈ Icc 0 x, 0 ≤ F y) :
    0 ≤ G x ∧ x * G x * avg q (fun v => W (v^2) * wLaw q (v^2)) ≤
      x*K x + (3/2+j)*(l*F x-G x) := by
  obtain ⟨hg,ht⟩ := h.tangent hq hx hf
  refine ⟨hg,?_⟩
  rw [h.parts_identity hq hx]
  rcases hx.eq_or_lt with h₀|hx
  · subst x
    simp [scaleGap,avg]
  have hi : Integrable (fun v => W (v^2) * wLaw q (v^2)) (mix (1/q)) := by
    have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun y => -y) (-(1:ℝ)) t :=
      fun t _ => (hasDerivAt_id' t).neg
    have he := gap_int (P := fun y => -y) (Q := fun _ => 1) hq zero_lt_one h.wc
      continuous_id'.neg continuous_const hd
    simpa only [show scaleGap q W (fun y => -y) 1 = fun v => W (v^2) * wLaw q (v^2) by
      ext v; simp only [scaleGap,wLaw_eq,mul_one,neg_sub_neg]] using he
  have hj := gap_int hq hx h.wc h.fc h.gc h.fd
  have hcomp := integral_mono_ae (hi.const_mul (x * G x)) hj (by
    filter_upwards [mix_range (q_domain hq)] with v hv
    have hz : v^2 ∈ Ioo (0:ℝ) 1 :=
      ⟨sq_pos_of_pos hv.1,pow_lt_one₀ hv.1.le hv.2 (by decide)⟩
    have h₀ := sub_nonneg.mp (ht _ hz)
    have h₁ := div_le_div_of_nonneg_right h₀ (denominator_pos hq.1 hz).le
    simp only [scaleGap,wLaw_eq]
    apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (h.wp _ (support hv)))
    exact le_of_eq (by ring))
  rw [integral_const_mul] at hcomp
  unfold avg
  linarith only [mul_le_mul_of_nonneg_left hcomp (intensity_pos hq).le]

theorem Equation.differential (h : Equation q j l W W' F G K)
    (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) (hf : ∀ y ∈ Icc 0 x, 0 ≤ F y) :
    (1 - 5/2*theta q)*l*x*G x ≤ x*K x + (3/2+j)*(l*F x-G x) := by
  obtain ⟨hg,hb⟩ := h.tangent_bound hq hx hf
  have hm := mul_le_mul_of_nonneg_left (h.weight_mean hq) (mul_nonneg hx hg)
  linarith only [hm,hb]

/-- In these coordinates the argument of the normalized F is l*x, hence
a = ε*l/2. The equation below is the manuscript equation multiplied by l. -/
def Zstar (a : ℝ) (F : ℝ → ℝ) (x : ℝ) := exp (a*x)*F x

theorem Equation.star_deriv (h : Equation q j l W W' F G K) (a : ℝ) (hx : 0 < x) :
    HasDerivAt (Zstar a F) (exp (a*x)*(a*F x-G x)) x := by
  apply ((((hasDerivAt_id' x).const_mul a).exp).mul (h.fd x hx)).congr_deriv
  ring

theorem Equation.star_second (h : Equation q j l W W' F G K) (a : ℝ) (hx : 0 < x) :
    HasDerivAt (deriv (Zstar a F)) (exp (a*x)*(a^2*F x-2*a*G x+K x)) x := by
  have hd : HasDerivAt (fun t => exp (a*t)*(a*F t-G t)) (exp (a*x)*(a^2*F x-2*a*G x+K x)) x := by
    apply ((((hasDerivAt_id' x).const_mul a).exp).mul
      (((h.fd x hx).const_mul a).sub (h.gd x hx))).congr_deriv
    simp only [Pi.sub_apply]
    ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with t ht using (h.star_deriv a ht).deriv

theorem Equation.star_bound (h : Equation q j l W W' F G K)
    (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 < x) (hf : ∀ y ∈ Icc 0 x, 0 ≤ F y)
    {a : ℝ} (ha : a = (1-5/2*theta q)*l/2) :
    0 ≤ a^2*x*Zstar a F x ∧
    a^2*x*Zstar a F x ≤ x*deriv (deriv (Zstar a F)) x +
      (3/2+j)*deriv (Zstar a F) x + (3/2+j)*(l-a)*Zstar a F x := by
  constructor
  · exact mul_nonneg (mul_nonneg (sq_nonneg a) hx.le)
      (mul_nonneg (exp_pos _).le (hf x (right_mem_Icc.mpr hx.le)))
  rw [(h.star_second a hx).deriv,(h.star_deriv a hx).deriv,Zstar,ha]
  linarith only [mul_le_mul_of_nonneg_left (h.differential hq hx.le hf)
    (exp_pos ((1-5/2*theta q)*l/2*x)).le]

/-- Continuity of the second moment follows from the equation. On every
compact interval the joint integrand is bounded on the support of the law. -/
private theorem Equation.second_cont (h : Equation q j l W W' F G K)
    (hq : q ∈ Ioo (0:ℝ) (1/2)) : Continuous K := by
  haveI := scale_finite hq
  have hw := h.wc
  have hg := h.gc
  let P := fun (t v : ℝ) => W (v^2) * v^2 * G (v^2*t)
  have hp : Continuous (fun z : ℝ × ℝ => P z.1 z.2) := by unfold P; fun_prop
  rw [show K = fun t => avg q (P t) from funext h.second]
  unfold avg
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hp.continuousOn (s := Icc (t-1) (t+1) ×ˢ Icc (0:ℝ) 1))
  refine continuousAt_of_dominated (F := P) (Eventually.of_forall fun y =>
    (show Continuous (P y) by unfold P; fun_prop).aestronglyMeasurable) ?_
    (integrable_const M) (Eventually.of_forall fun v => by unfold P; fun_prop)
  filter_upwards [Icc_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith)]
    with y hy
  filter_upwards [mix_range (q_domain hq)] with v hv
  exact hM (y,v) ⟨hy,hv.1.le,hv.2.le⟩

/-- The derivative on the closed half-line is the right derivative at zero. -/
theorem Equation.star_deriv_closed (h : Equation q j l W W' F G K) (a : ℝ) (hx : 0 ≤ x) :
    HasDerivWithinAt (Zstar a F) (exp (a*x)*(a*F x-G x)) (Ici 0) x := by
  have hf := h.fc
  have hg := h.gc
  exact LobeFamily.within_right (g := fun t => exp (a*t)*(a*F t-G t))
    (by unfold Zstar; fun_prop) (by fun_prop) (fun _ ht => h.star_deriv a ht) hx

/-- Differentiate the first right derivative itself, including at zero. -/
theorem Equation.star_second_closed (h : Equation q j l W W' F G K)
    (hq : q ∈ Ioo (0:ℝ) (1/2)) (a : ℝ) (hx : 0 ≤ x) :
    HasDerivWithinAt (derivWithin (Zstar a F) (Ici 0))
      (exp (a*x)*(a^2*F x-2*a*G x+K x)) (Ici 0) x := by
  have hf := h.fc
  have hg := h.gc
  have hk := h.second_cont hq
  have hd (t : ℝ) (ht : 0 ≤ t) :
      derivWithin (Zstar a F) (Ici 0) t = exp (a*t)*(a*F t-G t) :=
    (h.star_deriv_closed a ht).derivWithin (uniqueDiffOn_Ici _ _ ht)
  refine HasDerivWithinAt.congr (f := fun t => exp (a*t)*(a*F t-G t)) ?_
    (fun t ht => hd t ht) (hd x hx)
  refine LobeFamily.within_right (g := fun t => exp (a*t)*(a^2*F t-2*a*G t+K t))
    (by fun_prop) (by fun_prop) ?_ hx
  intro t ht
  apply (h.star_second a ht).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with y hy using (h.star_deriv a hy).deriv.symm

/-- The transformed differential inequality up to the first zero, starting
at the singular endpoint. Both derivatives are taken within the same half-line. -/
theorem Equation.star_bound_closed (h : Equation q j l W W' F G K)
    (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) (hf : ∀ y ∈ Icc 0 x, 0 ≤ F y)
    {a : ℝ} (ha : a = (1-5/2*theta q)*l/2) :
    0 ≤ a^2*x*Zstar a F x ∧
    a^2*x*Zstar a F x ≤ x*derivWithin (derivWithin (Zstar a F) (Ici 0)) (Ici 0) x +
      (3/2+j)*derivWithin (Zstar a F) (Ici 0) x + (3/2+j)*(l-a)*Zstar a F x := by
  have hu := uniqueDiffOn_Ici (0:ℝ) x hx
  rw [(h.star_second_closed hq a hx).derivWithin hu, (h.star_deriv_closed a hx).derivWithin hu]
  rcases hx.eq_or_lt with he | hx
  · subst x
    have hd := h.differential hq le_rfl hf
    simp only [Zstar,mul_zero,zero_mul,exp_zero,one_mul,zero_add] at hd ⊢
    exact ⟨le_rfl,by linarith only [hd]⟩
  rw [← (h.star_second a hx).deriv, ← (h.star_deriv a hx).deriv]
  exact h.star_bound hq hx hf ha

theorem Equation.star_residual (h : Equation q j l W W' F G K)
    (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) (hf : ∀ y ∈ Icc 0 x, 0 ≤ F y)
    {a : ℝ} (ha : a = (1-5/2*theta q)*l/2) :
    0 ≤ 4*x*K x - (4*(3/2+j)+8*a*x)*G x +
      (4*(3/2+j)*l+4*a^2*x)*F x := by
  obtain ⟨hp,hd⟩ := h.star_bound_closed hq hx hf ha
  have hu := uniqueDiffOn_Ici (0:ℝ) x hx
  rw [(h.star_second_closed hq a hx).derivWithin hu,
    (h.star_deriv_closed a hx).derivWithin hu,Zstar] at hd
  unfold Zstar at hp
  apply nonneg_of_mul_nonneg_right _ (exp_pos (a*x))
  linarith only [hp,hd]

/-- After substituting x = t², the transformed function and its first
derivative are continuous at t = 0 by the two one-sided derivatives above. -/
theorem Equation.star_cont_sq (h : Equation q j l W W' F G K)
    (hq : q ∈ Ioo (0:ℝ) (1/2)) (a : ℝ) :
    Continuous (fun t : ℝ => exp (a*t^2)*F (t^2)) ∧
    Continuous (fun t : ℝ => exp (a*t^2)*(a*F (t^2)-G (t^2))) := by
  have hc : ContinuousOn (Zstar a F) (Ici 0) :=
    fun _ ht => (h.star_deriv_closed a ht).continuousWithinAt
  have hd : ContinuousOn (derivWithin (Zstar a F) (Ici 0)) (Ici 0) :=
    fun _ ht => (h.star_second_closed hq a ht).continuousWithinAt
  have hs : Continuous (fun t : ℝ => t^2) := by fun_prop
  refine ⟨hc.comp_continuous hs (fun t => sq_nonneg t),?_⟩
  have he (t : ℝ) : derivWithin (Zstar a F) (Ici 0) (t^2) =
      exp (a*t^2)*(a*F (t^2)-G (t^2)) :=
    (h.star_deriv_closed a (sq_nonneg t)).derivWithin (uniqueDiffOn_Ici _ _ (sq_nonneg t))
  simp_rw [← he]
  exact hd.comp_continuous hs (fun t => sq_nonneg t)

end Scale

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.Scale.Equation.differential
#print axioms Lp.Arc.Fourier.Scale.Equation.star_bound_closed

/-! # The first two zero bounds for the true characteristic function -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers Scale
variable {q x a k R : ℝ}

private theorem first_eq (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Equation q 0 (1/2) (fun _ => 1) (fun _ => 0)
      (profile q) (profileSlope q) (slopeMean q) where
  fc := profile_cont hq.1
  gc := profileSlope_cont hq
  fd := fun _ hx => profile_deriv hq hx
  gd := fun _ hx => profileSlope_deriv hq hx
  wc := continuous_const
  wd := fun _ => hasDerivAt_const _ _
  wp := fun _ _ => zero_le_one
  order := by simp
  first := by simp [profileSlope, avg]
  second := by simp [slopeMean,slopeTerm,avg]
  mass := scale_norm hq
  mean := by
    simp only [one_mul,avg,scale_second hq]
    linarith

private theorem second_eq (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Equation q 1 ((1-theta q)/2) (fun t => t) (fun _ => 1)
      (profileSlope q) (slopeMean q) (slopeNext q) where
  fc := profileSlope_cont hq
  gc := slopeMean_cont hq
  fd := fun _ hx => profileSlope_deriv hq hx
  gd := fun _ hx => slopeMean_deriv hq hx
  wc := continuous_id'
  wd := fun _ => hasDerivAt_id' _
  wp := fun _ h => h.1
  order := by simp
  first := fun _ => rfl
  second := by
    intro t
    unfold slopeNext avg
    simp only [show ∀ v : ℝ, v^2 * v^2 = v^4 from fun _ => by ring]
  mass := scale_second hq
  mean := by
    simp only [avg, ← sq]
    linarith only [Scale.mix_square_lower hq]

/-- Integrate the Wronskian derivative. Its sign is established on the
whole closed interval, including the singular endpoint of the scale equation. -/
private theorem wronskian_mono {w d : ℝ → ℝ} {b : ℝ}
    (hw : Continuous w) (hd : Continuous d)
    (hder : ∀ t, 0 < t → HasDerivAt w (d t) t)
    (hs : ∀ t ∈ Icc 0 b, 0 ≤ d t) : MonotoneOn w (Icc 0 b) := by
  intro x hx y hy hxy
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy hw.continuousOn
    (fun t ht => hder t (hx.1.trans_lt ht.1)) (hd.intervalIntegrable x y)
  rw [← sub_nonneg,← he]
  exact intervalIntegral.integral_nonneg hxy
    (fun t ht => hs t ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩)

private def Wronskian (q a k t : ℝ) :=
  exp (a*t^2) * ((profile q (t^2) + 2*t^2*(a*profile q (t^2)-profileSlope q (t^2))) *
    sin (k*t) - k*t*profile q (t^2)*cos (k*t))

private def sturmResidual (q a k t : ℝ) :=
  4*t^2 * slopeMean q (t^2) - (6+8*a*t^2) * profileSlope q (t^2) +
    (6*a + k^2 + 4*a^2*t^2) * profile q (t^2)

set_option maxHeartbeats 700000 in
private theorem Wronskian_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 < x) (a k : ℝ) (hk' : 0 < k) :
    HasDerivAt (Wronskian q a k)
      (exp (a*x^2)*x*sin (k*x)*sturmResidual q a k x) x := by
  have h := (hasDerivAt_id' x).pow 2
  have h₁ := (profile_deriv hq (sq_pos_of_pos hx)).comp x (h := fun y => y^2) h
  have h₂ := (profileSlope_deriv hq (sq_pos_of_pos hx)).comp x (h := fun y => y^2) h
  have h₃ := (hasDerivAt_id' x).const_mul k
  have h₄ := (h.const_mul a).exp
  have h₅ := h₁.add ((h.const_mul 2).mul ((h₁.const_mul a).sub h₂))
  have hf := (Sturm.flux3 (mul_pos hk' hx)).comp x (h:=fun t => k*t) h₃
  have h₆ := (h₅.mul h₃.sin).sub ((h₃.mul h₁).mul hf)
  apply (h₄.mul h₆).congr_deriv
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Function.comp_apply,sturmResidual]
  ring

private theorem residual_nonneg (hq : q ∈ Ioo (0:ℝ) (1/2))
    (ha : a = (1-5/2*theta q)/4) (hk : k^2 = 6*(1/2-a))
    (hx : x ∈ Icc 0 (rho q)) : 0 ≤ sturmResidual q a k x := by
  have h := pow_le_pow_left₀ hx.1 hx.2 2
  have hf : ∀ y ∈ Icc (0:ℝ) (x^2), 0 ≤ profile q y := by
    intro y hy
    rcases (hy.2.trans h).eq_or_lt with he | ht
    · exact (show profile q y = 0 by rw [he,profile_end hq]).ge
    exact (profile_pos hq ⟨hy.1,ht⟩).le
  have hd := (first_eq hq).star_residual hq (sq_nonneg x) hf
    (show a = (1-5/2*theta q)*(1/2)/2 by rw [ha];ring)
  unfold sturmResidual
  rw [hk]
  linarith only [hd]


open Sturm
set_option maxHeartbeats 2000000 in
/-- The normalized first quotient is nondecreasing up to any point where
the sine is still positive, even at a hypothetical earlier zero of the profile. -/
theorem first_ratio (hq : q ∈ Ioo (0:ℝ) (1/2))
    (ha : a = (1-5/2*theta q)/4) (hk : k^2 = 6*(1/2-a)) (hk' : 0 < k)
    {b : ℝ} (hr : 0 < b) (hb : b ≤ rho q) (h : k * b < π) :
    let f := fun t => exp (a*t^2) * profile q (t^2) / Sturm.normalized z3 (k*t)
    MonotoneOn f (Icc 0 b) ∧ 1 ≤ f b := by
  obtain ⟨hZ,hZ'⟩ := (first_eq hq).star_cont_sq hq a
  have hc : Continuous (Wronskian q a k) := by
    have ht : Continuous (fun t : ℝ => k*t) := by fun_prop
    have hs : Continuous (fun t : ℝ => 2*t^2) := by fun_prop
    have hsi : Continuous (fun t : ℝ => sin (k*t)) := by fun_prop
    have hco : Continuous (fun t : ℝ => cos (k*t)) := by fun_prop
    convert ((hZ.add (hs.mul hZ')).mul hsi).sub ((ht.mul hZ).mul hco) using 1
    ext t
    unfold Wronskian
    ring
  have hm : MonotoneOn (Wronskian q a k) (Icc 0 b) := by
    refine wronskian_mono hc ?_ (fun _ ht => Wronskian_deriv hq ht a k hk') ?_
    · have hf := profile_cont hq.1
      have hg := profileSlope_cont hq
      have hk₁ := slopeMean_cont hq
      unfold sturmResidual
      fun_prop
    intro t ht
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hk'.le ht.1)
      ((mul_le_mul_of_nonneg_left ht.2 hk'.le).trans h.le)
    exact mul_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le ht.1) hs)
      (residual_nonneg hq ha hk ⟨ht.1,ht.2.trans hb⟩)

  have hz : Wronskian q a k 0 = 0 := by simp [Wronskian]
  let f := fun t => exp (a*t^2) * profile q (t^2) / Sturm.normalized z3 (k*t)
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    have ht := hZ.continuousAt (x:=0) |>.tendsto
    have he := (ht.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).div
      (regular_three.limit.comp (scaled_limit hk')) one_ne_zero
    simpa [f,profile_zero hq.1,Function.comp_def] using he
  have hder (t : ℝ) (ht : t ∈ Ioc 0 b) :
      ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d := by
    have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos hk' ht.1)
      ((mul_le_mul_of_nonneg_left ht.2 hk'.le).trans_lt h)
    have hw := hm (left_mem_Icc.mpr hr.le) ⟨ht.1.le,ht.2⟩ ht.1.le
    rw [hz] at hw
    refine ⟨k*Wronskian q a k t / sin (k*t)^2,?_,by positivity⟩
    have hd := (hasDerivAt_id' t).pow 2
    have hd' := (profile_deriv hq (sq_pos_of_pos ht.1)).comp t (h:=fun z => z^2) hd
    have hm' := (hasDerivAt_id' t).const_mul k
    have ht' := mul_pos hk' ht.1
    have hraw : HasDerivAt (fun z => exp (a*z^2)*profile q (z^2)/(sin (k*z)/(k*z)))
        (k*Wronskian q a k t / sin (k*t)^2) t := by
      apply (((hd.const_mul a).exp.mul hd').div
        (hm'.sin.div hm' ht'.ne') (div_pos hs ht').ne').congr_deriv
      simp only [Pi.mul_apply,Pi.pow_apply,Pi.div_apply,Function.comp_apply,Wronskian]
      have ht₀ := ht.1
      field_simp
      ring
    apply hraw.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht.1] with z hz
    simp only [f,Sturm.normalized,if_neg (mul_pos hk' (show 0<z from hz)).ne',z3]
  have hz' : f 0 = 1 := by norm_num [f,profile_zero hq.1,regular_three.origin]
  have hfill : (fun t => if t = 0 then 1 else f t) = f := by
    ext t
    by_cases ht : t = 0
    · rw [ht,if_pos rfl,hz']
    rw [if_neg ht]
  have ans := normalized_ratio hr hlim hder
  rwa [hfill] at ans

private theorem first_angle (hq : q ∈ Ioo (0:ℝ) (1/2))
    (ha : a = (1-5/2*theta q)/4) (hk : k^2 = 6*(1/2-a)) (hk' : 0 < k) :
    π ≤ k * rho q := by
  by_contra! h
  have hr := (first_zero hq).1
  have hm := (first_ratio hq ha hk hk' hr le_rfl h).1
  have hw := hm (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  norm_num [regular_three.origin,profile_zero hq.1,profile_end hq] at hw

theorem first_radius_epsilon (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    π^2 / (3*(2-(1-5/2*theta q))) ≤ rho q ^ 2 / 2 := by
  let a := (1-5/2*theta q)/4
  let k := √(3*(2+5*theta q)/4)
  have ht := (theta_range hq).1
  have he : k^2 = 3*(2+5*theta q)/4 := Real.sq_sqrt (by positivity)
  have hk : k^2 = 6*(1/2-a) := by rw [he]; unfold a; ring
  have hp := first_angle hq rfl hk (by unfold k; positivity)
  have hs := pow_le_pow_left₀ Real.pi_pos.le hp 2
  rw [mul_pow,he] at hs
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem first_radius_pi (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    2*π^2 / (3*(2+5*theta q)) ≤ rho q ^ 2 / 2 := by
  have h := first_radius_epsilon hq
  have ht := (theta_range hq).1
  rw [div_le_iff₀ (by linarith)] at h
  rw [div_le_iff₀ (by positivity)]
  linarith


/-- The weaker rational consequence is used in the later moment integral. -/
theorem first_radius_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    13 / (2 * (2+5*theta q)) ≤ rho q ^ 2 / 2 := by
  have ht := (theta_range hq).1
  apply le_trans _ (first_radius_pi hq)
  field_simp
  nlinarith [pi_gt_d2]

/-- Clearing the positive factor in the Wronskian for r=5/2,
the comparison solution is 3(sin u - u cos u)/u³. -/
private def slopeW (q a k t : ℝ) :=
  exp (a*t^2) * ((3*profileSlope q (t^2) +
    2*t^2*(a*profileSlope q (t^2)-slopeMean q (t^2))) *
    Root.g (k*t) - k^2*t^2*profileSlope q (t^2)*sin (k*t))

private def slopeResidual (q a k t : ℝ) :=
  4*t^2 * slopeNext q (t^2) - (10+8*a*t^2) * slopeMean q (t^2) +
    (10*a + k^2 + 4*a^2*t^2) * profileSlope q (t^2)

set_option maxHeartbeats 1500000 in
private theorem slopeW_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 < x) (a k : ℝ) (hk' : 0 < k) :
    HasDerivAt (slopeW q a k)
      (exp (a*x^2)*x*Root.g (k*x)*slopeResidual q a k x) x := by
  have h := (hasDerivAt_id' x).pow 2
  have h₁ := (profileSlope_deriv hq (sq_pos_of_pos hx)).comp x (h := fun y => y^2) h
  have h₂ := (slopeMean_deriv hq (sq_pos_of_pos hx)).comp x (h := fun y => y^2) h
  have h₃ := (hasDerivAt_id' x).const_mul k
  have h₄ := (h.const_mul a).exp
  have h₅ := (h₁.const_mul 3).add ((h.const_mul 2).mul ((h₁.const_mul a).sub h₂))
  have h₆ := (Root.g_deriv (k*x)).comp x (h := fun t => k*t) h₃
  have hf := (flux5 (mul_pos hk' hx)).comp x (h:=fun t => k*t) h₃
  have h₇ := (h₅.mul h₆).sub (((h.const_mul (k^2)).mul h₁).mul hf)
  apply (h₄.mul h₇).congr_deriv
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Function.comp_apply,
    slopeResidual,Root.g]
  ring

private theorem slopeResidual_nonneg (hq : q ∈ Ioo (0:ℝ) (1/2))
    (ha : a = (1-5/2*theta q)*((1-theta q)/2)/2) (hk : k^2 = 10*((1-theta q)/2-a))
    (hf : ∀ y ∈ Icc (0:ℝ) (x^2), 0 ≤ profileSlope q y) :
    0 ≤ slopeResidual q a k x := by
  have hd := (second_eq hq).star_residual hq (sq_nonneg x) hf ha
  unfold slopeResidual
  rw [hk]
  linarith only [hd]

set_option maxHeartbeats 2500000 in
/-- The second quotient has the same comparison on every common interval.
The numerator need only be positive on the open interval before the endpoint. -/
theorem second_ratio (hq : q ∈ Ioo (0:ℝ) (1/2)) {u : ℝ} (hu : Root.First u)
    (ha : a = (1-5/2*theta q)*((1-theta q)/2)/2) (hk : k^2 = 10*((1-theta q)/2-a))
    (hk' : 0 < k) (hR : 0 < R)
    (hf : ∀ t ∈ Ico 0 R, 0 < profileSlope q t)
    {b : ℝ} (hr : 0 < b) (hb : b ≤ √R) (h : k * b < u) :
    let f := fun t => (exp (a*t^2) * profileSlope q (t^2) * 2) /
      Sturm.normalized z5 (k*t)
    MonotoneOn f (Icc 0 b) ∧ 1 ≤ f b := by
  obtain ⟨hZ,hZ'⟩ := (second_eq hq).star_cont_sq hq a
  have hc : Continuous (slopeW q a k) := by
    have ht : Continuous (fun t : ℝ => sin (k*t)) := by fun_prop
    have hs : Continuous (fun t : ℝ => 2*t^2) := by fun_prop
    have hw : Continuous (fun t : ℝ => k^2*t^2) := by fun_prop
    have hu' : Continuous (fun t : ℝ => Root.g (k*t)) := by unfold Root.g; fun_prop
    have h₃ : Continuous (fun _ : ℝ => (3:ℝ)) := continuous_const
    convert (((h₃.mul hZ).add (hs.mul hZ')).mul hu').sub ((hw.mul hZ).mul ht) using 1
    ext t
    unfold slopeW
    ring
  have hm : MonotoneOn (slopeW q a k) (Icc 0 b) := by
    have hp := profileSlope_cont hq
    refine wronskian_mono hc ?_ (fun _ ht => slopeW_deriv hq ht a k hk') ?_
    · have hg := slopeMean_cont hq
      have hk₁ := (second_eq hq).second_cont hq
      unfold slopeResidual Root.g
      fun_prop
    intro t ht
    have hs : 0 ≤ Root.g (k*t) := by
      rcases ht.1.eq_or_lt with he | hpos
      · simp [← he,Root.g]
      exact (hu.before ⟨mul_pos hk' hpos,(mul_le_mul_of_nonneg_left ht.2 hk'.le).trans_lt h⟩).le
    refine mul_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le ht.1) hs)
      (slopeResidual_nonneg hq ha hk ?_)
    have hp' : Icc 0 R ⊆ {y | 0 ≤ profileSlope q y} := by
      rw [← closure_Ico hR.ne]
      exact closure_minimal (fun y hy => (hf y hy).le) (isClosed_le continuous_const hp)
    intro y hy
    have ht' : t^2 ≤ R := (pow_le_pow_left₀ ht.1 (ht.2.trans hb) 2).trans_eq (sq_sqrt hR.le)
    exact hp' ⟨hy.1,hy.2.trans ht'⟩

  have hz : slopeW q a k 0 = 0 := by simp [slopeW,Root.g]
  let f := fun t => (exp (a*t^2) * profileSlope q (t^2) * 2) /
    Sturm.normalized z5 (k*t)
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    have h₂ : Continuous (fun _ : ℝ => (2:ℝ)) := continuous_const
    have ht := (hZ.mul h₂).continuousAt (x:=0) |>.tendsto
    have he' := (ht.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).div
      (regular_five.limit.comp (scaled_limit hk')) one_ne_zero
    norm_num [f,profileSlope_zero hq,Function.comp_def] at he' ⊢
    exact he'
  have hder (t : ℝ) (ht : t ∈ Ioc 0 b) :
      ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d := by
    have hs := hu.before ⟨mul_pos hk' ht.1,
      (mul_le_mul_of_nonneg_left ht.2 hk'.le).trans_lt h⟩
    have hw := hm (left_mem_Icc.mpr hr.le) ⟨ht.1.le,ht.2⟩ ht.1.le
    rw [hz] at hw
    refine ⟨2*k^3*t^2*slopeW q a k t / (3*Root.g (k*t)^2),?_,by positivity⟩
    have hd := (hasDerivAt_id' t).pow 2
    have hd' := (profileSlope_deriv hq (sq_pos_of_pos ht.1)).comp t (h:=fun z => z^2) hd
    have hm' := (hasDerivAt_id' t).const_mul k
    have hg' := (Root.g_deriv (k*t)).comp t (h:=fun z => k*z) hm'
    have ht' := mul_pos hk' ht.1
    have hden := (hg'.div (hm'.pow 3) (pow_pos ht' 3).ne').mul_const 3
    have hraw : HasDerivAt (fun z => (exp (a*z^2)*profileSlope q (z^2)*2)/
        ((Root.g (k*z)/(k*z)^3)*3)) (2*k^3*t^2*slopeW q a k t / (3*Root.g (k*t)^2)) t := by
      apply ((((hd.const_mul a).exp.mul hd').mul_const 2).div hden
        (mul_pos (div_pos hs (pow_pos ht' 3)) (by norm_num : (0:ℝ)<3)).ne').congr_deriv
      simp only [Pi.mul_apply,Pi.pow_apply,Pi.div_apply,Function.comp_apply,slopeW]
      have ht₀ := ht.1
      field_simp
      ring
    apply hraw.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht.1] with z hz
    simp only [f,Sturm.normalized,if_neg (mul_pos hk' (show 0<z from hz)).ne',z5]
  have hz' : f 0 = 1 := by norm_num [f,profileSlope_zero hq,regular_five.origin]
  have hfill : (fun t => if t = 0 then 1 else f t) = f := by
    ext t
    by_cases ht : t = 0
    · rw [ht,if_pos rfl,hz']
    rw [if_neg ht]
  have ans := normalized_ratio hr hlim hder
  rwa [hfill] at ans

private theorem second_angle (hq : q ∈ Ioo (0:ℝ) (1/2)) {u : ℝ} (hu : Root.First u)
    (ha : a = (1-5/2*theta q)*((1-theta q)/2)/2) (hk : k^2 = 10*((1-theta q)/2-a))
    (hk' : 0 < k) (hR : 0 < R) (he : profileSlope q R = 0)
    (hf : ∀ t ∈ Ico 0 R, 0 < profileSlope q t) :
    u ≤ k * √R := by
  by_contra! h
  have hr := sqrt_pos.mpr hR
  have hm := (second_ratio hq hu ha hk hk' hR hf hr le_rfl h).1
  have hw := hm (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  norm_num [regular_five.origin,profileSlope_zero hq,sq_sqrt hR.le,he] at hw

theorem slope_root_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) {u : ℝ} (hu : Root.First u)
    (hR : 0 < R) (he : profileSlope q R = 0)
    (hf : ∀ t ∈ Ico 0 R, 0 < profileSlope q t) :
    u^2 / (5*(2-(1-5/2*theta q))) ≤ (1-theta q)*(R/2) := by
  let a := (1-5/2*theta q)*((1-theta q)/2)/2
  let k := √(5*(1-theta q)*(2+5*theta q)/4)
  have ht := (theta_range hq).1
  have ht' : 0 < 1-theta q := by linarith [(theta_range hq).2]
  have he' : k^2 = 5*(1-theta q)*(2+5*theta q)/4 := Real.sq_sqrt (by positivity)
  have hk : k^2 = 10*((1-theta q)/2-a) := by rw [he']; unfold a; ring
  have hp := second_angle hq hu rfl hk (by unfold k; positivity) hR he hf
  have hs := pow_le_pow_left₀ hu.pos.le hp 2
  rw [mul_pow,he',sq_sqrt hR.le] at hs
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem slope_first_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hR : 0 < R)
    (he : profileSlope q R = 0)
    (hf : ∀ t ∈ Ico 0 R, 0 < profileSlope q t) :
    16 / ((1-theta q)*(2+5*theta q)) < R := by
  have ht := (theta_range hq).1
  have ht' : 0 < 1-theta q := by linarith [(theta_range hq).2]
  obtain ⟨u,hu⟩ := Root.exists_first
  have h := slope_root_bound hq hu hR he hf
  rw [div_le_iff₀ (by linarith)] at h
  rw [div_lt_iff₀ (by positivity)]
  linarith [hu.square]

theorem slope_radius_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∀ t ∈ Icc 0 (16 / ((1-theta q)*(2+5*theta q))), 0 < profileSlope q t := by
  obtain ⟨R,hR,he,hf,-⟩ := LobeFamily.slope_first hq
  have h := slope_first_bound hq ((sq_nonneg _).trans_lt hR) he hf
  exact fun t ht => hf t ⟨ht.1,ht.2.trans_lt h⟩

theorem zero_bounds (hq : q ∈ Ioo (0:ℝ) (1/2)) : ZeroBounds q where
  first := first_radius_bound hq
  slope := fun _ ht => (slope_radius_bound hq _ ht).le

theorem tail_mgf (hq : q ∈ Ioo (0:ℝ) (1/2)) {u : ℝ} (hu : 0 < u) :
    expectation q (rho q) (fun t => exp (-u * Y (rho q) t)) ≤ mgfBound (theta q) u :=
  (zero_bounds hq).mgf hq hu

def MainConvexity (m : ℕ) (q : ℝ) : Prop :=
  StrictConvexOn ℝ (Icc (coord m (theta q) 1) (coord m (theta q) 0))
    (major q (rho q) (theta q))


end Lp.Arc.Fourier
end

#print axioms Lp.Arc.Fourier.first_radius_pi
#print axioms Lp.Arc.Fourier.slope_root_bound
#print axioms Lp.Arc.Fourier.zero_bounds
