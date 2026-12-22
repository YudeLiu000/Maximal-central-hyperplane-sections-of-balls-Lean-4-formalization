import SingleWidths
import ActualDensity

/-! Zero scales can be discarded exactly, including when all remaining
coordinates vanish. This closes the complete small-coordinate case. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
open Width
variable {n : ℕ} {p r c₀ : ℝ} {v : Fin n → ℝ}

theorem erase_zero_scales (hp : 2 < p) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ c₀) :
    ∃ (k : ℕ) (w : Fin k → ℝ), (∀ i, 0 < w i ∧ w i ≤ c₀) ∧
      ∀ (F : ℝ → ℝ), Continuous F → ∀ B : ℝ, (∀ x, ‖F x‖ ≤ B) →
        offset (remainder p v) F = offset (remainder p w) F := by
  induction n with
  | zero =>
    exact ⟨0,v,fun i => Fin.elim0 i,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let v' := fun i : Fin n => v i.succ
    obtain ⟨k,w,hw,he⟩ := ih (v := v') (fun i => hv i.succ)
    have hd : v = Fin.cons (v 0) v' := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [v']
    rcases (hv 0).1.eq_or_lt with hz|hz
    · refine ⟨k,w,hw,fun F hc B hb => ?_⟩
      funext x
      rw [hd,offset_cons hp _ _ _ hc.measurable hb,he F hc B hb,← hz,plus]
      simp only [zero_mul,add_zero,integral_mul_const,f_mass hp,one_mul]
    refine ⟨k+1,Fin.cons (v 0) w,?_,fun F hc B hb => ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using And.intro hz (hv 0).2
      · simpa using hw j
    funext x
    rw [hd,offset_cons hp _ _ _ hc.measurable hb,offset_cons hp _ _ _ hc.measurable hb,he F hc B hb,Fin.cons_zero]

theorem small_generated (hp : 2 < p) (hr : 0 < r) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ c₀) :
    Generated p c₀ r (PairKernel.ray (K p (remainder p v)) r) := by
  obtain ⟨k,w,hw,he⟩ := erase_zero_scales hp hv
  have h : K p (remainder p v) = K p (remainder p w) := by
    funext a b
    rw [K,K,he _ (d_cont hp b) _ (d_norm hp b)]
  rw [h]
  exact singles_generated hp hr hw

theorem small_formulas (hp : 2 < p) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ c₀) :
    KernelFormulas p c₀ (K p (remainder p v)) :=
  formulas_of_generated hp (fun i => (hv i).1) (fun _ hr => small_generated hp hr hv)

theorem tail_mem (i j : Fin (n+2)) (hij : i ≠ j) (k : Fin n) :
    pivot i j k.succ.succ ∈ rest i j := by
  have hi : pivot i j k.succ.succ ≠ i := by
    intro h
    have h' := (pivot i j).injective (h.trans (pivot_one i j).symm)
    exact Fin.succ_ne_zero k (Fin.succ_injective _ h')
  have hj : pivot i j k.succ.succ ≠ j := by
    intro h
    exact Fin.succ_ne_zero _ ((pivot i j).injective (h.trans (pivot_zero hij).symm))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj⟩

theorem density_of_large_blocks (hp : 2 < p)
    (h : ∀ a : E (n+2), ‖a‖ = 1 → (∀ k, 0 ≤ a k) →
      ∀ i j : Fin (n+2), i ≠ j → a j < a i → Split p a (a j) (rest i j) →
      (∃ k ∈ rest i j, a j < a k) →
      ∀ r : ℝ, 0 < r → Generated p (a j) r
        (PairKernel.ray (K p (remainder p (tail a i j))) r)) :
    DensityInput (n+2) p := by
  apply density_of_generated hp
  intro a ha hpos i j hij hlt hs r hr
  by_cases hlarge : ∃ k ∈ rest i j, a j < a k
  · exact h a ha hpos i j hij hlt hs hlarge r hr
  exact small_generated hp hr (fun k => ⟨hpos _, le_of_not_gt
    (fun hgt => hlarge ⟨_,tail_mem i j hij k,hgt⟩)⟩)

end Lp.Layers
end
#print axioms Lp.Layers.small_formulas
#print axioms Lp.Layers.density_of_large_blocks
