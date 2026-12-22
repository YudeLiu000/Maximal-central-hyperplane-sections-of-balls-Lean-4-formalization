import NormalSlice
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The Gaussian concentration limit on a hyperplane for all 0 < p ≤ 2.
The radial majorant is uniform under translation in the orthogonal direction. -/

noncomputable section
open MeasureTheory Set Filter Real Topology
open scoped RealInnerProductSpace
namespace Lp.Cited.Slab
open Density

variable {n m : ℕ} {p c : ℝ} {a : E (n+1)}

/-- Integrability of the radial majorant, including the zero-dimensional case. -/
theorem slab_radial (hp : 0 < p) (m : ℕ) :
    Integrable (fun x : E m => exp (-‖x‖^p)) := by
  have he := homogeneous_integral (u := fun x : E m => ‖x‖^p)
    (one_div_pos.mpr hp) (by fun_prop) (by intro x; positivity) (by
      intro r hr x
      dsimp only
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,one_div_one_div,
        Real.mul_rpow hr.le (norm_nonneg _)])
  have hball : {x : E m | ‖x‖^p ≤ 1} = Metric.closedBall 0 1 := by
    ext x
    rw [mem_setOf_eq,Metric.mem_closedBall,dist_zero_right]
    simpa only [Real.one_rpow] using
      (Real.rpow_le_rpow_iff (norm_nonneg x) zero_le_one hp)
  have hv : 0 < (volume (Metric.closedBall (0 : E m) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ one_pos).ne'
      measure_closedBall_lt_top.ne
  rw [hball] at he
  by_contra h
  exact (mul_pos (Real.Gamma_pos_of_pos (by positivity)) hv).ne'
    (he.symm.trans (integral_undef h))

theorem slab_norm_le (hp : 0 < p) (hp' : p ≤ 2) (z : E m) :
    ‖z‖^p ≤ ∑ i, |z i|^p := by
  by_cases hz : z = 0
  · subst z
    rw [norm_zero,Real.zero_rpow hp.ne']
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hnorm := norm_pos_iff.mpr hz
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hnorm (2-p))
  rw [← Real.rpow_add hnorm,show p+(2-p) = 2 by ring,Real.rpow_two,
    Lp.norm_sq,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hi : |z i| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  calc
    (z i)^2 = |z i|^p * |z i|^(2-p) := by
      rw [← Real.rpow_add' (abs_nonneg _) (by linarith : p+(2-p) ≠ 0),
        show p+(2-p) = 2 by ring,Real.rpow_two,sq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hi (sub_nonneg.mpr hp')) (by positivity)

def slabKernel (p c : ℝ) (a z : E m) :=
  exp (-(1/c^2)*⟪a,z⟫^2) * exp (-c*‖z‖^2) * exp (-(∑ i, |z i|^p))

theorem slab_kernel_int (hp : 0 < p) (hp' : p ≤ 2) (hc : 0 < c) (a : E m) :
    Integrable (slabKernel p c a) := by
  have hm : Continuous (slabKernel p c a) := by
    unfold slabKernel
    apply Continuous.mul _ (Real.continuous_exp.comp (power_cont m hp).neg)
    fun_prop
  apply (slab_radial hp m).mono' hm.aestronglyMeasurable
  filter_upwards with z
  rw [slabKernel,Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ exp (-(∑ i, |z i|^p)) := by
      apply mul_le_of_le_one_left (exp_pos _).le
      rw [← exp_add,exp_le_one_iff]
      exact add_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
    _ ≤ _ := exp_le_exp.mpr (neg_le_neg (slab_norm_le hp hp' z))

variable (e : E n ≃ₗᵢ[ℝ] plane a)

def slabScaled (p c : ℝ) (u : ℝ × E n) :=
  let z := shift e (c*u.1) u.2
  exp (-(1:ℝ)*u.1^2) * exp (-c*‖z‖^2) * exp (-(∑ i, |z i|^p))

theorem slab_cont (hp : 0 < p) :
    Continuous (fun v : ℝ × (ℝ × E n) => slabScaled e p v.1 v.2) := by
  have hs : Continuous (fun v : ℝ × (ℝ × E n) => shift e (v.1*v.2.1) v.2.2) := by
    unfold shift
    exact ((embed e).continuous.comp continuous_snd.snd).add
      ((continuous_fst.mul continuous_snd.fst).smul continuous_const)
  have h₁ : Continuous (fun v : ℝ × (ℝ × E n) => exp (-(1:ℝ)*v.2.1^2)) := by fun_prop
  have h₂ := Real.continuous_exp.comp (continuous_fst.neg.mul (hs.norm.pow 2))
  have h₃ := Real.continuous_exp.comp ((power_cont _ hp).comp hs).neg
  exact (h₁.mul h₂).mul h₃

theorem slab_fixed (hp : 0 < p) (c : ℝ) : Continuous (slabScaled e p c) := by
  have h := (slab_cont e hp).comp
    (show Continuous (fun u : ℝ × E n => (c,u)) from continuous_const.prodMk continuous_id)
  exact h

theorem slab_bound (hp : 0 < p) (hp' : p ≤ 2) (ha : ‖a‖ = 1)
    (hc : 0 < c) (u : ℝ × E n) :
    ‖slabScaled e p c u‖ ≤ exp (-(1:ℝ)*u.1^2)*exp (-‖u.2‖^p) := by
  let z := shift e (c*u.1) u.2
  have hn : ‖u.2‖ ≤ ‖z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),show z = shift e (c*u.1) u.2 from rfl,
      norm_shift_sq e ha]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have ht := (Real.rpow_le_rpow (norm_nonneg _) hn hp.le).trans (slab_norm_le hp hp' z)
  dsimp only [slabScaled]
  rw [Real.norm_of_nonneg (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [← exp_add,exp_le_exp]
  exact (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hc.le) (sq_nonneg _))).trans (neg_le_neg ht)

set_option maxHeartbeats 800000 in
/-- Expand first in normal coordinates, then substitute s = c t. -/
theorem slab_change (hp : 0 < p) (hp' : p ≤ 2) (ha : ‖a‖ = 1) (hc : 0 < c) :
    c⁻¹ * (∫ z, slabKernel p c a z) =
      ∫ u, slabScaled e p c u ∂(volume.prod volume) := by
  have hi : Integrable (slabScaled e p c) (volume.prod volume) := by
    have hm := slab_fixed e hp c
    exact ((integrable_exp_neg_mul_sq one_pos).mul_prod (slab_radial hp n)).mono'
      hm.aestronglyMeasurable (Eventually.of_forall (slab_bound e hp hp' ha hc))
  rw [integral_shift e ha (slab_kernel_int hp hp' hc a),integral_prod _ hi]
  let g (s : ℝ) := ∫ x, slabKernel p c a (shift e s x)
  have he := Measure.integral_comp_mul_left g c
  rw [smul_eq_mul,abs_of_pos (inv_pos.mpr hc)] at he
  change c⁻¹ * (∫ s, g s) = _
  rw [← he]
  apply integral_congr_ae
  filter_upwards with t
  unfold g
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [slabKernel,slabScaled]
  rw [inner_shift e ha,show -(1/c^2)*(c*t)^2 = -(1:ℝ)*t^2 by field_simp]

theorem slab_at_zero (hp : 0 < p) :
    (∫ u, slabScaled e p 0 u ∂(volume.prod volume)) =
      √Real.pi * (Gamma (1+(n:ℝ)*(1/p)) * sectionVol p a) := by
  have he : slabScaled e p 0 =
      fun u => exp (-(1:ℝ)*u.1^2) * K (embed e) (1/p) u.2 := by
    funext u
    simp [slabScaled,K,A]
  rw [he,integral_prod_mul (fun t : ℝ => exp (-(1:ℝ)*t^2)) (K (embed e) (1/p)),
    integral_gaussian,div_one,← Z,Z_section e (one_div_pos.mpr hp),
    one_div_one_div]

set_option maxHeartbeats 800000 in
theorem section_limit (hp : 0 < p) (hp' : p ≤ 2) (ha : ‖a‖ = 1) :
    Tendsto (fun k : ℕ =>
      let c := 1/((k:ℝ)+1)
      c⁻¹ * ∫ z : E (n+1), Real.exp (-(1/c^2)*⟪a,z⟫^2) *
        Real.exp (-c*‖z‖^2) * Real.exp (-(∑ i, |z i|^p))) atTop
      (𝓝 (√Real.pi * (Real.Gamma (1+(n:ℝ)*(1/p)) * sectionVol p a))) := by
  let e := frame a (norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero))
  let d (k : ℕ) := 1/((k:ℝ)+1)
  have hd (k : ℕ) : 0 < d k := by unfold d; positivity
  have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hcont := slab_cont e hp
  have hc (k : ℕ) := slab_fixed e hp (d k)
  have hl (u : ℝ × E n) : Tendsto (fun k => slabScaled e p (d k) u) atTop
      (𝓝 (slabScaled e p 0 u)) := by
    have h := hcont.comp (show Continuous (fun x : ℝ => (x,u)) from
      continuous_id.prodMk continuous_const)
    exact (h.tendsto 0).comp ht
  have h := tendsto_integral_of_dominated_convergence (μ := volume.prod volume)
    (F := fun k => slabScaled e p (d k)) (f := slabScaled e p 0)
    (fun u => exp (-(1:ℝ)*u.1^2) * exp (-‖u.2‖^p))
    (fun k => (hc k).aestronglyMeasurable)
    ((integrable_exp_neg_mul_sq one_pos).mul_prod (slab_radial hp n))
    (fun k => Eventually.of_forall (slab_bound e hp hp' ha (hd k)))
    (Eventually.of_forall hl)
  rw [slab_at_zero e hp] at h
  exact h.congr' (Eventually.of_forall fun k => (slab_change e hp hp' ha (hd k)).symm)

end Lp.Cited.Slab
end

#print axioms Lp.Cited.Slab.section_limit

