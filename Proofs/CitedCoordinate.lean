import CitedTransfer
import CitedGaussian
import CitedSlabLimit
import CitedStatements

/-! Additional independent proofs of the historical statements on lines 104–106. -/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace
namespace Lp.Cited
open Slab Fractional
variable {n : ℕ} {p : ℝ}

theorem coordinate_slab (hp : p ∈ Ioc (0:ℝ) 2) (a : E (n+1)) (ha : ‖a‖ = 1)
    {d : ℝ} (hd : 0 < d) :
    Good (1/d^2) d a (fun z => exp (-(∑ i, |z i|^p))) := by
  have h : (fun z : E (n+1) => exp (-(∑ i, |z i|^p))) =
      (fun z => ∏ i, exp (-|z i|^p)) := by
    ext z
    rw [← exp_sum,Finset.sum_neg_distrib]
  rw [h]
  refine products a (by positivity) hd ?_ (fun _ x => exp (-|x|^p))
    (fun _ => kernel hp.1 hp.2)
  intro r hr
  simp only [Good,gaussian_mass]
  exact gauss_compare a ha (fun i => r i + d) (fun i => add_pos_of_nonneg_of_pos (hr i) hd)
    _ (by positivity)

theorem coordinate_comparison (hp : p ∈ Ioc (0:ℝ) 2) (a : E (n+1)) (ha : ‖a‖ = 1) :
    sectionVol p a ≤ ∑ i, (a i)^2 * sectionVol p (EuclideanSpace.single i (1:ℝ)) := by
  let M := fun k b => (h k)⁻¹ *
    mass (1/(h k)^2) (h k) b (fun z : E (n+1) => exp (-(∑ i, |z i|^p)))
  let C := √Real.pi * Gamma (1+(n:ℝ)*(1/p))
  have ht (b : E (n+1)) (hb : ‖b‖ = 1) :
      Tendsto (fun k => M k b) atTop (𝓝 (C * sectionVol p b)) := by
    rw [show C * sectionVol p b =
      √Real.pi * (Gamma (1+(n:ℝ)*(1/p)) * sectionVol p b) from mul_assoc _ _ _]
    exact Slab.section_limit hp.1 hp.2 hb
  have hu (i : Fin (n+1)) : ‖EuclideanSpace.single i (1:ℝ)‖ = 1 := by simp
  have h₁ := tendsto_finset_sum Finset.univ fun i _ =>
    (ht _ (hu i)).const_mul ((a i)^2)
  have h₂ := le_of_tendsto_of_tendsto (ht a ha) h₁ (Eventually.of_forall fun k => by
    refine (mul_le_mul_of_nonneg_left (coordinate_slab hp a ha (h_pos k))
      (inv_nonneg.mpr (h_pos k).le)).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  have hp₀ := hp.1
  have hc : 0 < C := mul_pos (sqrt_pos.mpr pi_pos) (Gamma_pos_of_pos (by positivity))
  apply le_of_mul_le_mul_left _ hc
  refine h₂.trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem coordinate_maximal (hp : p ∈ Ioc (0:ℝ) 2) : CoordinateSectionsMaximal p := by
  intro n i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine ⟨by simp,fun a ha => (coordinate_comparison hp a ha).trans_eq ?_⟩
    have he (j : Fin (n+1)) : Orbit (EuclideanSpace.single j (1:ℝ))
        (EuclideanSpace.single i (1:ℝ)) := by
      refine ⟨Equiv.swap i j,fun k => ?_⟩
      have hj : Equiv.swap i j k = j ↔ k = i := by
        rw [← Equiv.eq_symm_apply]
        simp
      by_cases hki : k = i
      · subst k; simp
      have hkj : Equiv.swap i j k ≠ j := mt hj.mp hki
      simp [EuclideanSpace.single_apply,hkj,hki]
    have hv (j : Fin (n+1)) := (he j).volume_eq p
    rw [Finset.sum_congr rfl (fun j _ => congrArg (fun v => a j ^ 2 * v) (hv j)),
      ← Finset.sum_mul,← Lp.norm_sq,ha,one_pow,one_mul]

theorem meyer_pajor : MeyerPajor :=
  fun _ hp => coordinate_maximal ⟨zero_lt_one.trans_le hp.1,hp.2.le⟩

theorem caetano_barthe : CaetanoBarthe :=
  fun _ hp => coordinate_maximal ⟨hp.1,hp.2.le.trans (by norm_num)⟩

end Lp.Cited
end
#print axioms Lp.Cited.meyer_pajor
#print axioms Lp.Cited.caetano_barthe
