import SpaceRotation
import SpaceOrigin
import SpaceBlocks

/-! The fixed-product inequality for the actual density in ℝ³.
The first and last factors in the iterated convolution carry coefficients
a and b. The optional extra law is convolved in the final step. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Space
open Layers
variable {ν : Measure (E 3)} [IsProbabilityMeasure ν] {F : E 3 → ℝ}
    {p a b a' b' r : ℝ} {m : ℕ} {v : Fin m → ℝ} {l : List ℝ}

theorem average_mass (ν : Measure (E 3)) [IsProbabilityMeasure ν] (hf : Valid F) :
    (∫ x, average ν F x) = ∫ x, F x := by
  have hc := hf.cont
  have hi : Integrable (fun z : E 3 × E 3 => F (z.2-z.1)) (ν.prod volume) := by
    refine (integrable_prod_iff (by fun_prop)).mpr
      ⟨Eventually.of_forall fun z => hf.integ.comp_sub_right z,?_⟩
    simp only [Real.norm_of_nonneg (hf.nn _),sub_eq_add_neg,integral_add_right_eq_self F]
    exact integrable_const _
  unfold average
  rw [← integral_integral_swap (f := fun z x => F (x-z)) hi]
  simp [sub_eq_add_neg,integral_add_right_eq_self F]

theorem block_last (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (hl : ∀ t ∈ l, 0 < t) :
    marginal (block p (l ++ [b]) a) = sweep p (a::l) (f p b) := by
  induction l generalizing a with
  | nil =>
    simp only [List.nil_append,block,marginal_convolve (vector_valid hp ha) (vector_valid hp hb),
      funext (fun t => (plane_mass hp ha t).2),funext (fun t => (plane_mass hp hb t).2)]
    exact (plus_act p ha (f p b)).symm
  | cons c l ih =>
    rw [List.forall_mem_cons] at hl
    have hc := (block_ok hp hl.1 (l := l ++ [b]) (List.forall_mem_append.mpr ⟨hl.2,by simp [hb]⟩)).1
    rw [List.cons_append,block,marginal_convolve (vector_valid hp ha) hc,
      funext (fun t => (plane_mass hp ha t).2),ih hl.1 hl.2,sweep_cons p a,plus_act p ha]

def sumDensity (p : ℝ) (ν : Measure (E 3)) (v : Fin m → ℝ) (a b : ℝ) :=
  average ν (block p (List.ofFn v ++ [b]) a)

theorem pos_scales (hv : ∀ i, 0 < v i) : ∀ t ∈ List.ofFn v, 0 < t := by
  intro t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  exact hv i

theorem small_pair (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (hv : ∀ i, 0 < v i) :
    Valid (block p (List.ofFn v ++ [b]) a) ∧ (∫ x, block p (List.ofFn v ++ [b]) a x) = 1 ∧
      marginal (block p (List.ofFn v ++ [b]) a) = pairMarginal p (remainder p v) a b := by
  have hl := pos_scales hv
  have hl' : ∀ t ∈ List.ofFn v ++ [b], 0 < t :=
    List.forall_mem_append.mpr ⟨hl,by simp [hb]⟩
  obtain ⟨hi,hu,_⟩ := block_ok hp ha hl'
  refine ⟨hi,hu,?_⟩
  have hc : TestControl (f p b) := ⟨f_cont hp b,_,f_norm hp hb⟩
  rw [block_last hp ha hb hl,sweep_cons,plus_act p ha,sweep_eq hp v hc]
  rfl

omit [IsProbabilityMeasure ν] in
theorem RadialRemainder.rotational (h : RadialRemainder ν) : RotationInvariant ν :=
  fun e _ => h.invariant e

theorem sumDensity_valid (h : RotationInvariant ν) (hp : 2 < p) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ i, 0 < v i) :
    Valid (sumDensity p ν v a b) ∧ (∫ x, sumDensity p ν v a b x) = 1 := by
  obtain ⟨hf,hu,_⟩ := small_pair hp ha hb hv
  exact ⟨average_valid h.spherical hf,(average_mass ν hf).trans hu⟩

theorem sumDensity_marginal (h : RotationInvariant ν) (hp : 2 < p) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ i, 0 < v i) :
    marginal (sumDensity p ν v a b) = pairMarginal p (addLaw (firstCoord ν) (remainder p v)) a b := by
  letI := remainder_prob hp v
  obtain ⟨hf,_,he⟩ := small_pair hp ha hb hv
  rw [sumDensity,average_marginal h.spherical hf,he,add_marginal hp ha hb]

theorem sumDensity_origin (h : RotationInvariant ν) (hp : 2 < p) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ i, 0 < v i) :
    sumDensity p ν v a b 0 = K p (addLaw (firstCoord ν) (remainder p v)) a b / (2*Real.pi) := by
  letI := remainder_prob hp v
  have hm := marginal_second (sumDensity_valid h hp ha hb hv).1
  rw [sumDensity_marginal h hp ha hb hv] at hm
  rw [← originDensity_eq hp ha hb,originDensity,hm]
  have := Real.pi_pos
  field_simp

theorem RadialRemainder.origin_strict (h : RadialRemainder ν) (hp : 2 < p)
    (hv : ∀ i, 0 < v i ∧ v i ≤ a) (hb : 0 < b) (ha : b ≤ a) (hlt : a < a')
    (he : a*b = a'*b') :
    sumDensity p ν v a' b' 0 < sumDensity p ν v a b 0 := by
  have ha₀ := hb.trans_le ha
  have ha' := ha₀.trans hlt
  have hb' : 0 < b' := pos_of_mul_pos_right (he ▸ mul_pos ha₀ hb : 0 < a'*b') ha'.le
  have hv' := fun i => (hv i).1
  rw [sumDensity_origin h.rotational hp ha' hb' hv',sumDensity_origin h.rotational hp ha₀ hb hv']
  apply div_lt_div_of_pos_right _ (by positivity)
  exact h.product hp (fun i => ⟨(hv i).1.le,(hv i).2⟩) hb ha hlt he

theorem RadialRemainder.origin_ray (h : RadialRemainder ν) (hp : 2 < p)
    (hv : ∀ i, 0 < v i) (hr : 0 < r) :
    StrictAntiOn (fun a => sumDensity p ν v a (r/a) 0)
      {a | 0 < a ∧ r/a ≤ a ∧ ∀ i, v i ≤ a} := by
  rintro a ⟨ha,hb,hw⟩ b _ hab
  exact h.origin_strict hp (fun i => ⟨hv i,hw i⟩) (div_pos hr ha) hb hab
    ((mul_div_cancel₀ r ha.ne').trans (mul_div_cancel₀ r (ha.trans hab).ne').symm)

end Lp.Space
end
#print axioms Lp.Space.sumDensity_valid
#print axioms Lp.Space.sumDensity_origin
#print axioms Lp.Space.RadialRemainder.origin_strict
#print axioms Lp.Space.RadialRemainder.origin_ray
