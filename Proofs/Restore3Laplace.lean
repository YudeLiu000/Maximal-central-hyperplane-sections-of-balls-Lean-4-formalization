import SpaceSumLaw
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A two-variable Laplace transform. Expand the exponential in continuous
multilinear forms and integrate its absolutely dominated power series. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace Lp.Space.Joint

abbrev Plane := ℝ × ℝ
abbrev Form := Plane →L[ℝ] ℝ

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

theorem analytic_integral {f : X → ℝ} {L : X → Form} {z : Plane} {r : ℝ}
    (hf : Continuous f) (hl : Continuous L) (hr : 0 < r)
    (hi : Integrable (fun x => ‖f x‖ * Real.exp (L x z + ‖L x‖*r)) μ) :
    AnalyticAt ℝ (fun y => ∫ x, f x * Real.exp (L x y) ∂μ) z := by
  let g := fun x => f x * Real.exp (L x z)
  let H := fun x => ‖f x‖ * Real.exp (L x z + ‖L x‖*r)
  let Q := NormedSpace.expSeries ℝ ℝ
  let C := fun (n : ℕ) (x : X) => g x • Q.compContinuousLinearMap (L x) n
  let P : FormalMultilinearSeries ℝ Plane ℝ := fun n => ∫ x, C n x ∂μ
  let R : ℝ≥0 := ⟨r,hr.le⟩
  have hc (n : ℕ) : Continuous (C n) := by
    have hg : Continuous g := by unfold g;fun_prop
    have h := map_continuous (ContinuousMultilinearMap.compContinuousLinearMapLRight
      (E := fun _ : Fin n => Plane) (Q n))
    exact hg.smul (h.comp (continuous_pi fun _ => hl))
  have hbound (n : ℕ) (x : X) : ‖C n x‖ * r^n ≤ H x := by
    have hq : ‖Q n‖ = (n.factorial:ℝ)⁻¹ := by
      rw [show Q n = (n.factorial:ℝ)⁻¹ • ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ from rfl,
        norm_smul,ContinuousMultilinearMap.norm_mkPiAlgebraFin,mul_one,Real.norm_of_nonneg (by positivity)]
    unfold C
    rw [norm_smul]
    have hh := Q.norm_compContinuousLinearMap_le (L x) n
    rw [hq] at hh
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (norm_nonneg (g x)))
      (pow_nonneg hr.le n)).trans
    have h := Real.pow_div_factorial_le_exp (‖L x‖ * r) (mul_nonneg (norm_nonneg (L x)) hr.le) n
    rw [mul_pow] at h
    unfold H g
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_add]
    exact (by
      rw [show ‖f x‖ * Real.exp (L x z) * ((n.factorial:ℝ)⁻¹ * ‖L x‖ ^ n) * r ^ n =
        ‖f x‖ * (Real.exp (L x z) * (‖L x‖ ^ n * r ^ n / (n.factorial:ℝ))) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) (norm_nonneg _))
  have hcint (n : ℕ) : Integrable (C n) μ := by
    apply (hi.div_const (r^n)).mono' (hc n).aestronglyMeasurable
    exact Eventually.of_forall fun x => (le_div_iff₀ (pow_pos hr n)).mpr (hbound n x)
  have hrad : (R:ℝ≥0∞) ≤ P.radius := by
    apply P.le_radius_of_bound (∫ x, H x ∂μ)
    intro n
    refine (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm (C n))
      (pow_nonneg hr.le n)).trans ?_
    rw [← integral_mul_const]
    exact integral_mono ((hcint n).norm.mul_const _) hi (hbound n)
  apply HasFPowerSeriesOnBall.analyticAt (p := P) (r := (R:ℝ≥0∞))
  refine ⟨hrad,ENNReal.coe_pos.mpr hr,?_⟩
  intro y hy
  have hy' : ‖y‖ < r := by
    rw [EMetric.mem_ball,edist_dist,dist_zero_right,← ENNReal.ofReal_coe_nnreal] at hy
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hy
  let q := ‖y‖/r
  have hq := summable_geometric_of_lt_one (by positivity : 0 ≤ ‖y‖/r) ((div_lt_one hr).mpr hy')
  have hv (n : ℕ) (x : X) : C n x (fun _ => y) = g x * Q n (fun _ => L x y) := rfl
  have he (n : ℕ) : P n (fun _ => y) = ∫ x, C n x (fun _ => y) ∂μ :=
    ContinuousMultilinearMap.integral_apply (hcint n) _
  simp_rw [he]
  apply hasSum_integral_of_dominated_convergence (fun n x => H x * q^n)
  · intro n
    simp_rw [hv]
    have h : Continuous g := by unfold g; fun_prop
    exact (h.mul ((map_continuous (Q n)).comp (continuous_pi fun _ => hl.clm_apply continuous_const))).aestronglyMeasurable
  · intro n
    filter_upwards with x
    have h := (C n x).le_opNorm (fun _ => y)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
    apply h.trans
    unfold q
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hr n),mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hbound n x) (by positivity)
  · exact Eventually.of_forall fun x => hq.mul_left (H x)
  · simp_rw [tsum_mul_left]
    exact hi.mul_const _
  · filter_upwards with x
    simp_rw [hv]
    rw [map_add, Real.exp_add,← mul_assoc,show f x * Real.exp (L x z) = g x from rfl, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (L x y)).mul_left (g x)
end Lp.Space.Joint
end
#print axioms Lp.Space.Joint.analytic_integral

/-! Lines 583–593. Decay of the Euclidean origin density for an arbitrary
additional probability law and positive scales. -/
noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Lp.Space
variable {p a b : ℝ} {ν : Measure (E 3)} [IsProbabilityMeasure ν]

/-- The actual three-dimensional origin density, with Y of law ν. -/
def pairOrigin (p : ℝ) (ν : Measure (E 3)) (a b : ℝ) :=
  average ν (convolve (vector p a) (vector p b)) 0

theorem pair_origin_as_sum (p : ℝ) (ν : Measure (E 3)) (a b : ℝ) :
    pairOrigin p ν a b = sumDensity p ν (Fin.elim0 : Fin 0 → ℝ) a b 0 := by
  simp [sumDensity,block,pairOrigin]

theorem vector_cap (hp : 2 < p) :
    BddAbove (Set.range (vector p 1)) := by
  refine ⟨p * Layers.c p / (2 * π * (1:ℝ)^3),?_⟩
  rintro _ ⟨x,rfl⟩
  exact (le_abs_self _).trans (vector_bound hp one_pos x)

theorem single_cap (hp : 2 < p) (ha : 0 < a) (x : E 3) :
    ‖vector p a x‖ ≤ a⁻¹^3 * sSup (Set.range (vector p 1)) := by
  rw [Real.norm_of_nonneg ((vector_valid hp ha).nn x),inv_pow,le_inv_mul_iff₀ (pow_pos ha 3)]
  have hv := vector_scale hp ha (a⁻¹ • x)
  rw [smul_inv_smul₀ ha.ne'] at hv
  exact hv.trans_le (le_csSup (vector_cap hp) (Set.mem_range_self _))

theorem pair_origin_bound (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) :
    ‖pairOrigin p ν a b‖ ≤ a⁻¹^3 * sSup (Set.range (vector p 1)) := by
  let C := a⁻¹^3 * sSup (Set.range (vector p 1))
  unfold pairOrigin average convolve
  refine (norm_integral_le_of_norm_le (integrable_const (μ := ν) C) ?_).trans_eq (by simp [C])
  filter_upwards with y
  have hi := (vector_valid hp hb).integ
  refine (norm_integral_le_of_norm_le ((hi.comp_sub_left (0-y)).const_mul C) ?_).trans_eq ?_
  · filter_upwards with x
    rw [norm_mul,Real.norm_of_nonneg ((vector_valid hp hb).nn _)]
    exact mul_le_mul_of_nonneg_right (single_cap hp ha x) ((vector_valid hp hb).nn _)
  rw [integral_const_mul,integral_sub_left_eq_self,vector_unit hp hb,mul_one]

theorem pair_origin_decay (hp : 2 < p) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x => pairOrigin p ν x (r/x)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (show (fun x => ‖pairOrigin p ν x (r/x)‖) ≤ᶠ[atTop]
      fun x => x⁻¹^3 * sSup (Set.range (vector p 1)) from ?_) ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact pair_origin_bound hp hx (div_pos hr hx)
  simpa using ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).pow 3).mul_const
    (sSup (Set.range (vector p 1)))

end Lp.Space
end
#print axioms Lp.Space.pair_origin_bound
#print axioms Lp.Space.pair_origin_decay

noncomputable section

open MeasureTheory Real Set Filter Topology
namespace Lp.Space.Joint
variable {p a b : ℝ} {ν : Measure (E 3)} [IsProbabilityMeasure ν]
abbrev Sample := E 3 × E 3

def field (p : ℝ) (w : Sample) : Form :=
  (-(‖w.2‖^p)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
  (-(‖w.2-w.1‖^p)) • ContinuousLinearMap.snd ℝ ℝ ℝ

def mass (p : ℝ) (w : Sample) := (‖w.2‖*‖w.2-w.1‖)^(p-2)

def amplitude (p r : ℝ) := p/(4*π*Overlap.J p*r^3)/r^(p-2)

def transform (p : ℝ) (ν : Measure (E 3)) (z : Plane) :=
  ∫ w, mass p w * Real.exp (field p w z) ∂ν.prod volume

theorem field_apply (p : ℝ) (w : Sample) (z : Plane) :
    field p w z = - (‖w.2‖^p)*z.1 - (‖w.2-w.1‖^p)*z.2 := by
  simp [field,sub_eq_add_neg]

theorem field_norm (p : ℝ) (w : Sample) :
    ‖field p w‖ ≤ ‖w.2‖^p + ‖w.2-w.1‖^p := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [field_apply,add_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_neg,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖w.2‖^p),
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖w.2-w.1‖^p)]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le z) (by positivity))
    (mul_le_mul_of_nonneg_left (norm_snd_le z) (by positivity))

theorem amplitude_pos (hp : 2 < p) (ha : 0 < a) : 0 < amplitude p a := by
  have hp₀ : 0 < p := by linarith
  have h : 0 < Overlap.J p := Real.Gamma_pos_of_pos (by positivity)
  unfold amplitude
  positivity

theorem vector_change (ha : 0 < a) (p : ℝ) (x : E 3) :
    vector p a x = amplitude p a * ‖x‖^(p-2) * Real.exp (-(‖x‖^p)*a^(-p)) := by
  rw [vector_formula, Real.div_rpow (norm_nonneg _) ha.le,
    Real.div_rpow (norm_nonneg _) ha.le, Real.rpow_neg ha.le]
  unfold amplitude
  simp only [div_eq_mul_inv,neg_mul]
  ring_nf

def pair (p a b : ℝ) (w : Sample) := vector p a w.2 * vector p b (w.2-w.1)

theorem pair_eq (ha : 0 < a) (hb : 0 < b) (p : ℝ) (w : Sample) :
    pair p a b w = amplitude p a * amplitude p b *
      (mass p w * Real.exp (field p w (a^(-p),b^(-p)))) := by
  rw [pair, vector_change ha,vector_change hb,field_apply,mass,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _),sub_eq_add_neg _ (_ * _),Real.exp_add]
  simp only [neg_mul]
  ring

theorem pair_int (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) :
    Integrable (pair p a b) (ν.prod volume) := by
  have hf := vector_valid hp ha
  have hg := vector_valid hp hb
  have h₁ := hf.cont
  have h₂ := hg.cont
  obtain ⟨B,hB⟩ := hg.bound
  apply ((integrable_const (μ := ν) B).mul_prod hf.integ.norm).mono'
  · unfold pair;fun_prop
  filter_upwards with w
  rw [pair,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

theorem pair_eq_integral (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) :
    pairOrigin p ν a b = ∫ w, pair p a b w ∂ν.prod volume := by
  rw [integral_prod _ (pair_int hp ha hb)]
  unfold pairOrigin average convolve
  apply integral_congr_ae
  filter_upwards with z
  rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with x
  simp only [pair,vector,norm_neg,show (0:E 3)-z- -x=x-z by abel]

omit [IsProbabilityMeasure ν] in
theorem pair_ae_pos (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ w ∂ν.prod volume, 0 < pair p a b w := by
  have h₁ := (vector_valid hp ha).cont
  have h₂ := (vector_valid hp hb).cont
  have hc : Continuous (pair p a b) := by unfold pair; fun_prop
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const hc.measurable)).mpr
  filter_upwards with x
  have he (x : E 3) : ∀ᵐ t ∂(volume : Measure (E 3)), t ≠ x := by simp [ae_iff]
  filter_upwards [he x,he 0] with t ht ht'
  rw [pair_eq ha hb]
  have h := norm_pos_iff.mpr ht'
  have h' := norm_pos_iff.mpr (sub_ne_zero.mpr ht)
  exact mul_pos (mul_pos (amplitude_pos hp ha) (amplitude_pos hp hb))
    (mul_pos (Real.rpow_pos_of_pos (mul_pos h h') _) (Real.exp_pos _))

theorem pair_origin_pos (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) :
    0 < pairOrigin p ν a b := by
  rw [pair_eq_integral hp ha hb]
  have h := pair_ae_pos (ν := ν) hp ha hb
  apply (integral_pos_iff_support_of_nonneg_ae (h.mono fun _ hx => hx.le)
    (pair_int hp ha hb)).mpr
  have hu : Function.support (pair p a b) =ᵐ[ν.prod volume] univ := by
    filter_upwards [h] with w hw
    exact propext ⟨fun _ => trivial,fun _ => hw.ne'⟩
  rw [measure_congr hu,← univ_prod_univ,Measure.prod_prod,measure_univ,one_mul]
  exact isOpen_univ.measure_pos _ univ_nonempty

theorem pair_transform (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) :
    pairOrigin p ν a b = amplitude p (a*b) * amplitude p 1 *
      transform p ν (a^(-p),b^(-p)) := by
  rw [pair_eq_integral hp ha hb,transform,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [pair_eq ha hb]
  congr 1
  unfold amplitude
  rw [mul_pow,Real.mul_rpow ha.le hb.le,Real.one_rpow,one_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem laplace_integrable (hp : 2 < p) {z : Plane} (hz : 0 < z.1) (hz' : 0 < z.2) :
    Integrable (fun w => mass p w * Real.exp (field p w z)) (ν.prod volume) := by
  let a := z.1 ^ (-p)⁻¹
  let b := z.2 ^ (-p)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have h₀ : -p ≠ 0 := by linarith
  have h₁ : a ^ (-p) = z.1 := by unfold a; rw [← Real.rpow_mul hz.le,inv_mul_cancel₀ h₀,Real.rpow_one]
  have h₂ : b ^ (-p) = z.2 := by unfold b; rw [← Real.rpow_mul hz'.le,inv_mul_cancel₀ h₀,Real.rpow_one]
  apply ((pair_int (ν := ν) hp ha hb).div_const (amplitude p a * amplitude p b)).congr
  filter_upwards with w
  rw [pair_eq ha hb,h₁,h₂,Prod.mk.eta,mul_div_cancel_left₀ _
    (mul_pos (amplitude_pos hp ha) (amplitude_pos hp hb)).ne']

theorem joint_analytic (hp : 2 < p) :
    AnalyticOnNhd ℝ (transform p ν) (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) := by
  intro z hz
  have ha : 0 < z.1 := hz.1
  have hb : 0 < z.2 := hz.2
  let r := min z.1 z.2 / 2
  have hr : 0 < r := half_pos (lt_min ha hb)
  have h₁ : Continuous (mass p) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ p-2)).comp (by fun_prop)
  have h₂ : Continuous (field p) := by
    have hc := Real.continuous_rpow_const (by linarith : 0 ≤ p)
    unfold field
    exact ((hc.comp (by fun_prop)).neg.smul continuous_const).add
      ((hc.comp (by fun_prop)).neg.smul continuous_const)
  apply analytic_integral h₁ h₂ hr
  have hi := laplace_integrable (ν := ν) hp (z := (z.1/2,z.2/2)) (half_pos ha) (half_pos hb)
  apply hi.mono' (by fun_prop)
  filter_upwards with w
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖mass p w‖ * Real.exp (field p w z + ‖field p w‖*r)),
    Real.norm_of_nonneg (show 0 ≤ mass p w by unfold mass;positivity)]
  apply mul_le_mul_of_nonneg_left _ (by unfold mass;positivity)
  rw [Real.exp_le_exp, field_apply,field_apply]
  have hx : r ≤ z.1/2 := by unfold r; linarith [min_le_left z.1 z.2]
  have hy : r ≤ z.2/2 := by unfold r; linarith [min_le_right z.1 z.2]
  nlinarith only [mul_le_mul_of_nonneg_right (field_norm p w) hr.le,
    mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ ‖w.2‖^p),
    mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ ‖w.2-w.1‖^p)]

end Lp.Space.Joint
end
#print axioms Lp.Space.Joint.pair_transform
#print axioms Lp.Space.Joint.joint_analytic

#print axioms Lp.Space.Joint.pair_origin_pos
