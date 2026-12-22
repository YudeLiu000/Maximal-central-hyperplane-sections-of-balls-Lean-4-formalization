import PairOverlap
import Curvature
import ThreeRaw
import ProductLaw
import Mathlib.Tactic.FinCases

/-! Conditioning on the third coordinate and integration by parts
for the actual rotated three-dimensional section. -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Overlap
open PairOverlap
variable {p t : ℝ}

theorem h_pair (p : ℝ) : h p = pair (1/p) := by
  ext1 x
  unfold h pair PairOverlap.kernel PairOverlap.energy
  simp_rw [one_div_one_div, ← Real.exp_add, neg_add]

theorem h_diff (hp : 2 < p) (x : ℝ) : DifferentiableAt ℝ (h p) x := by
  rw [h_pair]
  exact (pair_deriv_raw (reciprocal hp) x).2.differentiableAt

theorem h_deriv (hp : 2 < p) {x : ℝ} (hx : 0 < x) :
    deriv (h p) x = -(x * mixedSlope (1/p) x) := by
  rw [h_pair]
  exact (pair_deriv (reciprocal hp) hx).deriv

theorem h_layers (hp : 2 < p) {x : ℝ} (hx : 0 ≤ x) :
    h p x = ∫ v in Ioi (0:ℝ), exp (-v) * (v^(1/p) * N (1/p) (x/v^(1/p))) := by
  rw [h_pair]
  exact pair_layers (reciprocal hp) hx

def hMax (p : ℝ) := ∫ y : ℝ, exp (-|y|^p)

theorem h_bound (hp : 2 < p) (x : ℝ) : ‖h p x‖ ≤ hMax p := by
  have hi := base_integrable (reciprocal hp).1
  rw [one_div_one_div] at hi
  unfold h hMax
  refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity)))

theorem h_deriv_bound (hp : 2 < p) (x : ℝ) :
    ‖deriv (h p) x‖ ≤ hMax p * p := by
  have hq := reciprocal hp
  rw [h_pair, (pair_deriv_raw hq x).2.deriv]
  have h := norm_integral_le_of_norm_le ((base_integrable hq.1).mul_const (1/(1/p)))
    (Eventually.of_forall (kernel₁_bound hq x))
  rw [one_div_one_div, integral_mul_const] at h
  exact h

def avgK (p t z : ℝ) := exp (-z^p) * h p (t*z)
def avgD (p t z : ℝ) := z * exp (-z^p) * deriv (h p) (t*z)
def avgP (p t z : ℝ) := z^p * exp (-z^p) * h p (t*z)
def avg (p t : ℝ) := ∫ z in Ioi (0:ℝ), avgK p t z
def avg₁ (p t : ℝ) := ∫ z in Ioi (0:ℝ), avgD p t z

theorem base_x (hp : 2 < p) :
    Integrable (fun z : ℝ => z * exp (-z^p)) Curv.posVol := by
  convert Curv.wt_int (by linarith : 0 < p) one_pos (by norm_num : (-1:ℝ) < 1) using 1
  ext1 z
  simp [Curv.wt]

theorem h_meas (hp : 2 < p) : Measurable (h p) :=
  (continuous_iff_continuousAt.mpr fun x => (h_diff hp x).continuousAt).measurable

theorem mul_h_int (hp : 2 < p) (t : ℝ) {f : ℝ → ℝ} (hf : Integrable f Curv.posVol) :
    Integrable (fun z => f z * h p (t*z)) Curv.posVol := by
  have hm := (h_meas hp).comp (show Measurable (fun z => t*z) by fun_prop)
  apply (hf.norm.mul_const (hMax p)).mono'
    (hf.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  exact Eventually.of_forall fun z => by
    rw [Pi.mul_apply, Function.comp_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (h_bound hp _) (norm_nonneg _)

theorem avgK_int (hp : 2 < p) (t : ℝ) : Integrable (avgK p t) Curv.posVol := by
  apply mul_h_int hp t (f := fun z => exp (-z^p))
  convert Curv.wt_int (by linarith : 0 < p) one_pos neg_one_lt_zero using 1
  ext1 z
  simp [Curv.wt]

theorem avgP_int (hp : 2 < p) (t : ℝ) : Integrable (avgP p t) Curv.posVol := by
  apply mul_h_int hp t (f := fun z => z^p * exp (-z^p))
  convert Curv.wt_int (by linarith : 0 < p) one_pos (by linarith : -1 < p) using 1
  ext1 z
  simp [Curv.wt]

theorem avg_deriv (hp : 2 < p) (t : ℝ) :
    Integrable (avgD p t) Curv.posVol ∧ HasDerivAt (avg p) (avg₁ p t) t := by
  have hm : Measurable (deriv (h p)) := measurable_deriv _
  have hD : AEStronglyMeasurable (avgD p t) Curv.posVol := by
    apply Measurable.aestronglyMeasurable
    unfold avgD
    fun_prop
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := avgK p) (F' := avgD p)
    (show (0:ℝ) < 1 by norm_num)
    (Eventually.of_forall fun r => (avgK_int hp r).aestronglyMeasurable)
    (avgK_int hp t) hD ?_ ((base_x hp).norm.mul_const (hMax p * p)) ?_
  · refine Eventually.of_forall fun z r _ => ?_
    rw [avgD, norm_mul]
    exact mul_le_mul_of_nonneg_left (h_deriv_bound hp _) (norm_nonneg _)
  · refine Eventually.of_forall fun z r _ => ?_
    convert ((h_diff hp (r*z)).hasDerivAt.comp r ((hasDerivAt_id' r).mul_const z)).const_mul
      (exp (-z^p)) using 1
    unfold avgD
    ring

/-- The boundary term vanishes by integrability of the primitive and
of its derivative on the positive half-line. -/
theorem avg_parts (hp : 2 < p) (t : ℝ) :
    avg p t + t * avg₁ p t = p * ∫ z in Ioi (0:ℝ), avgP p t z := by
  let F := fun z : ℝ => z * exp (-z^p) * h p (t*z)
  let F' := fun z => avgK p t z + t * avgD p t z - p * avgP p t z
  have hc₀ : ContinuousAt F 0 := by
    have hm : Continuous (h p) := continuous_iff_continuousAt.mpr fun x => (h_diff hp x).continuousAt
    have hz := (Real.continuous_rpow_const (by linarith : 0 ≤ p))
    exact ((continuous_id.mul hz.neg.rexp).mul (hm.comp (continuous_const.mul continuous_id))).continuousAt
  have hd (z : ℝ) (he : 0 < z) : HasDerivAt F (F' z) z := by
    have hz := ((hasDerivAt_id' z).rpow_const (p := p) (Or.inr (by linarith))).neg.exp
    have hh := (h_diff hp (t*z)).hasDerivAt.comp z ((hasDerivAt_id' z).const_mul t)
    convert ((hasDerivAt_id' z).mul hz).mul hh using 1
    unfold F' avgK avgD avgP
    simp only [Pi.neg_apply, Pi.mul_apply, Function.comp_apply]
    rw [Real.rpow_sub he, Real.rpow_one]
    field_simp
    ring
  have hi : Integrable F Curv.posVol := mul_h_int hp t (base_x hp)
  have ha := avgK_int hp t
  have hb := (avg_deriv hp t).1.const_mul t
  have hc := (avgP_int hp t).const_mul p
  have hi' : Integrable F' Curv.posVol := (ha.add hb).sub hc
  have hl := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun z hz => hd z hz) hi' hi
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    hc₀.continuousWithinAt (fun z hz => hd z hz) hi' hl
  have hsum : Integrable (fun z => avgK p t z + t * avgD p t z) Curv.posVol := ha.add hb
  unfold F' F at he
  rw [integral_sub hsum hc, integral_add ha hb, integral_const_mul, integral_const_mul, zero_mul,
    zero_mul, sub_zero] at he
  exact sub_eq_zero.mp he

theorem pair_section (p t z : ℝ) :
    avgK p t z = 2 * ∫ x in Ioi (0:ℝ), Curv.K p t (x,z) := by
  rw [avgK, h, ← integral_const_mul, ← integral_comp_abs (f := fun x => Curv.K p t (x,z)),
    ← integral_add_right_eq_self _ (t*(z/2))]
  apply integral_congr_ae
  filter_upwards with x
  rw [Curv.K, Curv.B, show t*z-(x+t*(z/2)) = -(x-t*(z/2)) by ring, abs_neg]
  have he : abs (|x| + t*(z/2))^p + abs (|x| - t*(z/2))^p =
      |x+t*(z/2)|^p + |x-t*(z/2)|^p := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    rw [abs_of_nonpos hx, show -x+t*(z/2) = -(x-t*(z/2)) by ring,
      show -x-t*(z/2) = -(x+t*(z/2)) by ring, abs_neg, abs_neg, add_comm]
  rw [he, neg_add, Real.exp_add, mul_comm]

theorem avg_Z (hp : 2 < p) (t : ℝ) : avg p t = 2 * Curv.Z p t := by
  have hi : Integrable (Curv.K p t) (Curv.posVol.prod Curv.posVol) := Curv.K_int hp t
  unfold avg Curv.Z Curv.quad
  rw [integral_prod_symm _ hi, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (pair_section p t))

theorem avg_zero (hp : 2 < p) : avg p 0 = J p * h p 0 := by
  unfold avg avgK J
  simp only [zero_mul]
  rw [integral_mul_const, integral_exp_neg_rpow (by linarith : 0 < p), add_comm]

open Layers in
theorem condition_third_inner (p t y b : ℝ) (hb : 0 < b) :
    (∫ x : ℝ, f p 1 x * f p 1 y * f p b (b*x+(-(t*b))*y)) =
      ((Layers.c p)^3 / b) * avgK p t |y| := by
  have hh : h p (t*|y|) = h p (t*y) := by
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,mul_neg]
    unfold Lp.Overlap.h
    rw [← integral_neg_eq_self]
    apply integral_congr_ae
    filter_upwards with x
    rw [abs_neg,show -(t*y) - -x = -(t*y-x) by ring,abs_neg]
  rw [avgK,hh, Lp.Overlap.h,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he : (b*x + -(t*b)*y)/b = -(t*y-x) := by field_simp; ring
  rw [f,f,f,he,abs_neg]
  simp only [div_one]
  ring

open Layers in
theorem condition_third (hp : 2 < p) (t : ℝ) :
    Layers.factor p 2 * sectionVol p (arc 3 (t^2)) =
      (Layers.c p)^3 * √(2+t^2) * (2*avg p t) := by
  let b := 1 / √(2+t^2)
  let w : Fin 2 → ℝ := ![b,-(t*b)]
  have hb : 0 < b := by unfold b; positivity
  have hw : b^2 + ∑ i, w i ^ 2 = 1 := by
    simp only [w,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,neg_sq,mul_pow]
    unfold b
    rw [div_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have ho : Orbit (arc 3 (t^2)) (prepend b w) := by
    refine ⟨Equiv.refl _,?_⟩
    intro i
    fin_cases i
    · norm_num [arc,prepend,w,b]
    · norm_num [arc,prepend,w,b]
    · change |(arc 3 (t^2)) (2 : Fin 3)| = |-(t*b)|
      norm_num [arc,b,Real.sqrt_sq_eq_abs,abs_div,abs_mul,div_eq_mul_inv]
  obtain ⟨hi,he⟩ := section_density hp hb hw
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  have hm : MeasurePreserving e := volume_preserving_finTwoArrow ℝ
  let G := fun z : ℝ × ℝ =>
    f p 1 z.1 * f p 1 z.2 * f p b (b*z.1+(-(t*b))*z.2)
  have heq : (fun y => tensor p y * f p b (dot w y)) = G ∘ e := by
    funext y
    change _ = f p 1 (y 0) * f p 1 (y 1) * f p b (b*y 0+(-(t*b))*y 1)
    simp [tensor,dot,Fin.prod_univ_two,Fin.sum_univ_two,w]
  rw [heq] at hi he
  have hi' := (hm.integrable_comp_emb e.measurableEmbedding (g := G)).mp hi
  rw [ho.volume_eq p,← he]
  refine (hm.integral_comp' G).trans ?_
  change (∫ z, G z ∂(volume.prod volume)) = _
  change Integrable G (volume.prod volume) at hi'
  rw [integral_prod_symm _ hi']
  have hh : (∫ y : ℝ, ∫ x : ℝ, G (x,y)) = ∫ y : ℝ, (Layers.c p)^3/b * avgK p t |y| :=
    integral_congr_ae (Eventually.of_forall fun y => condition_third_inner p t y b hb)
  rw [hh,integral_const_mul,integral_comp_abs (f := avgK p t)]
  unfold avg b
  rw [div_div_eq_mul_div,div_one]

theorem normalized_avg (hp : 2 < p) :
    Arc.normalized (fun s => sectionVol p (arc 3 s)) =
      fun t => Curv.pref t * avg p t / (J p * h p 0) := by
  ext1 t
  have he := condition_third hp 0
  norm_num at he
  rw [avg_zero hp] at he
  have he' : √(2+t^2) = √2 * Curv.pref t := by
    rw [Curv.pref,← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  unfold Arc.normalized
  dsimp only
  rw [arc_zero,← mul_div_mul_left _ _ (Layers.factor_pos hp 2).ne',he,condition_third hp,he']
  have hc := Layers.c_pos hp
  have hp₀ : 0 < p := by linarith
  have hj : 0 < J p := Real.Gamma_pos_of_pos (by positivity)
  have hh := h_zero_pos (by linarith : 0 < p)
  field_simp

end Lp.Overlap
end

/-! First double integral in Lemma 5.1 for the geometric arc. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace Lp.Overlap
variable {p t : ℝ}

theorem rawN_eq (q t : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    rawN q t u v = u^q * exp (-u) * (exp (-v) * (v^q * N q (t*u^q/v^q))) := by
  rw [rawN, Real.mul_rpow hu.le hv.le, Real.div_rpow hu.le hv.le, sub_eq_add_neg (-u),
    Real.exp_add, ← mul_div_assoc]
  ring

theorem average_N (hp : 2 < p) (ht : 0 < t) :
    p * (∫ z in Ioi (0:ℝ), avgP p t z) =
      ∫ u in Ioi (0:ℝ), ∫ v in Ioi (0:ℝ), rawN (1/p) t u v := by
  have hp₀ : 0 < p := by linarith
  have hq := one_div_pos.mpr hp₀
  rw [← integral_comp_rpow_Ioi_of_pos (g := avgP p t) hq, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu₀ : 0 < u := hu
  rw [smul_eq_mul, avgP, ← Real.rpow_mul hu₀.le, one_div_mul_cancel hp₀.ne', Real.rpow_one,
    Real.rpow_sub hu₀, Real.rpow_one, h_layers hp (by positivity)]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [rawN_eq _ _ hu₀ hv]
  field_simp

theorem h_deriv_layers (hp : 2 < p) {x : ℝ} (hx : 0 ≤ x) :
    deriv (h p) x = -(∫ v in Ioi (0:ℝ), exp (-v) * (v * L (1/p) (x/v^(1/p)))) := by
  rw [h_pair]
  exact (PairOverlap.pair_deriv_layers (reciprocal hp) hx).deriv

theorem average_M (hp : 2 < p) (ht : 0 < t) :
    -(2/t * avg₁ p t) =
      ∫ u in Ioi (0:ℝ), ∫ v in Ioi (0:ℝ), rawM (1/p) t u v := by
  have hp₀ : 0 < p := by linarith
  have hq := one_div_pos.mpr hp₀
  rw [avg₁, ← integral_comp_rpow_Ioi_of_pos (g := avgD p t) hq, ← integral_const_mul,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu₀ : 0 < u := hu
  rw [smul_eq_mul, avgD, ← Real.rpow_mul hu₀.le, one_div_mul_cancel hp₀.ne', Real.rpow_one,
    h_deriv_layers hp (by positivity)]
  rw [← integral_neg, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv₀ : 0 < v := hv
  rw [rawM_eq _ ht hu₀ hv₀, Real.div_rpow hu₀.le hv₀.le, ← mul_div_assoc t,
    show 2*(1/p)-1 = (1/p-1)+1/p by ring, Real.rpow_add hu₀]
  ring

theorem three_raw (hp : 2 < p) (ht : 0 < t) :
    deriv (Arc.normalized (fun s => sectionVol p (arc 3 s))) t =
      t / (2 * J p * h p 0 * √(1+t^2/2)) *
        ((∫ u in Ioi (0:ℝ), ∫ v in Ioi (0:ℝ), rawN (1/p) t u v) -
          (∫ u in Ioi (0:ℝ), ∫ v in Ioi (0:ℝ), rawM (1/p) t u v)) := by
  have hp₀ : 0 < p := by linarith
  have hJ : 0 < J p := Real.Gamma_pos_of_pos (by positivity)
  have hh := h_zero_pos hp₀
  have hd := ((Curv.pref_deriv t).mul (avg_deriv hp t).2).div_const (J p * h p 0)
  simp only [Pi.mul_apply] at hd
  rw [normalized_avg hp, hd.deriv, ← average_N hp ht, ← average_M hp ht, ← avg_parts hp t,
    Curv.pref₁, Curv.pref]
  field_simp
  rw [Real.sq_sqrt (by positivity : 0 ≤ (2+t^2)/2)]
  ring

end Lp.Overlap
end
#print axioms Lp.Overlap.three_raw
