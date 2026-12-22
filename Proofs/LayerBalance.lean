import ProductLaw
import BalanceCurve

/-!
For an arbitrary pair in a unit normal, express the derivative of the
intrinsic section volume exactly as a positive multiple of the beta
mixture of the gain for the remaining coordinates.
-/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
variable {n : ℕ} {p : ℝ} {a : E (n+2)} {i j : Fin (n+2)}

def pivot (i j : Fin (n+2)) : Equiv.Perm (Fin (n+2)) :=
  (Equiv.swap (Fin.succ 0) (Equiv.swap 0 j i)).trans (Equiv.swap 0 j)

theorem pivot_zero (hij : i ≠ j) : pivot i j 0 = j := by
  have hi : Equiv.swap 0 j i ≠ 0 := by
    intro h
    exact hij ((Equiv.swap 0 j).injective (h.trans (Equiv.swap_apply_right 0 j).symm))
  rw [pivot, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero 0).symm hi.symm,
    Equiv.swap_apply_left]

theorem pivot_one (i j : Fin (n+2)) : pivot i j (Fin.succ 0) = i := by
  simp [pivot]

def tail (a : E (n+2)) (i j : Fin (n+2)) (k : Fin n) := a (pivot i j k.succ.succ)

theorem tail_sq (ha : ‖a‖ = 1) (hij : i ≠ j) :
    a j ^ 2 + (a i ^ 2 + ∑ k, tail a i j k ^ 2) = 1 := by
  have h := (Equiv.sum_comp (pivot i j) (fun k => (a k)^2)).trans (Lp.norm_sq a).symm
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, pivot_zero hij, pivot_one, ha, one_pow] at h
  exact h

theorem tail_orbit (a : E (n+2)) (hij : i ≠ j) (t : ℝ) :
    Orbit (balance a i j t)
      (prepend (√((a j)^2+t)) (Fin.cons (√((a i)^2-t)) (tail a i j))) := by
  refine ⟨pivot i j, fun k => ?_⟩
  refine Fin.cases ?_ (fun m => Fin.cases ?_ (fun l => ?_) m) k
  · simp [pivot_zero hij,balance,prepend,hij.symm]
  · rw [pivot_one]
    simp [balance,prepend]
  · have hi : pivot i j l.succ.succ ≠ i := by
      intro h
      have h' := (pivot i j).injective (h.trans (pivot_one i j).symm)
      exact Fin.succ_ne_zero l (Fin.succ_injective _ h')
    have hj : pivot i j l.succ.succ ≠ j := by
      intro h
      exact Fin.succ_ne_zero _ ((pivot i j).injective (h.trans (pivot_zero hij).symm))
    simp [balance,prepend,tail,hi,hj]

theorem rotated_density (hp : 2 < p) (ha : ‖a‖ = 1) (hij : i ≠ j) {t : ℝ}
    (hα : 0 < (a i)^2 - t) (hβ : 0 < (a j)^2 + t) :
    sectionVol p (balance a i j t) = (factor p (n+1))⁻¹ *
      F p (remainder p (tail a i j)) (√((a i)^2-t)) (√((a j)^2+t)) := by
  rw [(tail_orbit a hij t).volume_eq p]
  apply section_remainder hp (sqrt_pos.mpr hα) (sqrt_pos.mpr hβ)
  rw [sq_sqrt hα.le, sq_sqrt hβ.le]
  linarith only [tail_sq ha hij]

def balanceCoeff (p : ℝ) (n : ℕ) := (factor p (n+1))⁻¹ * (2 * coeff p)⁻¹

theorem balanceCoeff_pos (hp : 2 < p) (n : ℕ) : 0 < balanceCoeff p n :=
  mul_pos (inv_pos.mpr (factor_pos hp _)) (inv_pos.mpr (mul_pos two_pos (coeff_pos hp)))

theorem balancing_deriv (hp : 2 < p) (ha : ‖a‖ = 1) (hij : i ≠ j) {δ : ℝ}
    (hα : 0 < (a i)^2 - δ) (hβ : 0 < (a j)^2 + δ) :
    IntegrableOn (gainAt a i j (K p (remainder p (tail a i j))) δ) (Ioo 0 1) (mix p) ∧
    HasDerivAt (fun t => sectionVol p (balance a i j t))
      (balanceCoeff p n * ∫ v in Ioo (0:ℝ) 1,
        gainAt a i j (K p (remainder p (tail a i j))) δ v ∂mix p) δ := by
  letI := remainder_prob hp (tail a i j)
  obtain ⟨hi,hd⟩ := balanced_F (remainder p (tail a i j)) hp _ _ _ hα hβ
  refine ⟨hi,?_⟩
  rw [balanceCoeff, mul_assoc]
  refine (hd.const_mul (factor p (n+1))⁻¹).congr_of_eventuallyEq ?_
  have hs : ∀ᶠ t in 𝓝 δ, 0 < (a i)^2 - t :=
    (continuous_const.sub continuous_id).continuousAt.eventually (lt_mem_nhds hα)
  have ht : ∀ᶠ t in 𝓝 δ, 0 < (a j)^2 + t :=
    (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds hβ)
  filter_upwards [hs,ht] with t h₁ h₂
  exact rotated_density hp ha hij h₁ h₂

theorem density_of_kernels (hp : 2 < p)
    (hk : ∀ a : E (n+2), ‖a‖ = 1 → (∀ k, 0 ≤ a k) →
      ∀ i j : Fin (n+2), i ≠ j → a j < a i → Split p a (a j) (rest i j) →
        KernelFormulas p (a j) (K p (remainder p (tail a i j)))) :
    DensityInput (n+2) p := by
  intro a ha hpos i j hij hlt hs
  refine ⟨_, mix p, balanceCoeff p n, hk a ha hpos i j hij hlt hs,
    mix_mass hp, balanceCoeff_pos hp n, ?_⟩
  intro δ hδ hβ
  have h := hδ.2
  unfold halfGap at h
  exact balancing_deriv hp ha hij (by linarith) hβ

end Lp.Layers
end
#print axioms Lp.Layers.balancing_deriv
#print axioms Lp.Layers.density_of_kernels
