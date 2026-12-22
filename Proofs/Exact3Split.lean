import Exact3Tail
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Restore3Strict
import SpaceRadii
import ChordMoments
import Restore4Core
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Space
open Layers
variable {p a b c₀ : ℝ} {n m : ℕ} {v : Fin m → ℝ} {ν : Measure (E 3)}
    {l : List ℝ} {G : E 3 → ℝ}

/-- The sum of all blocks, as a law in the ambient space. -/
theorem block_law (hp : 2 < p) (hl : Bundle p l) :
    RadialRemainder (listLaw p l) := by
  cases l with
  | nil => exact Or.inl (by rw [listLaw])
  | cons a l =>
    obtain ⟨hlaw,hf,_,hd,_⟩ := blocks_permuted hp ⟨_,List.Perm.refl _,hl⟩
    rw [listLaw_group hp,← hlaw]
    refine Or.inr ⟨_,hf.nn,?_,rfl⟩
    intro x y _ hxy
    rcases hxy.eq_or_lt with e|e
    · exact (hf.rad _ _ e).ge
    exact (hd x y e).le

def etaDensity (p : ℝ) (ν : Measure (E 3)) (v : Fin m → ℝ) (b : ℝ) :=
  average ν (block p (List.ofFn v) b)

/-- The law of Y in the original order, including any zero coefficients,
equals the independent sum of its block and remaining singleton laws. -/
theorem split_tail (hp : 2 < p) {x : E (n+2)} (hx : ∀ k, 0 ≤ x k)
    {i j : Fin (n+2)} (hij : i ≠ j) (hs : Split p x (x j) (rest i j)) :
    ∃ (ν : Measure (E 3)) (m : ℕ) (v : Fin m → ℝ),
      IsProbabilityMeasure ν ∧ RadialRemainder ν ∧ (∀ i, 0 < v i ∧ v i ≤ x j) ∧
      listLaw p (List.ofFn (tail x i j)) = Measure.conv ν (listLaw p (List.ofFn v)) := by
  obtain ⟨l,w,he,hl,hw⟩ := unbundle hx hs
  obtain ⟨m,v,hv,hsmall⟩ := erase_spatial_zeros hp hw
  refine ⟨listLaw p l,m,v,listLaw_probability hp _,block_law hp hl,hv,?_⟩
  rw [listLaw_perm hp ((tail_perm x hij).trans he),listLaw_append hp,hsmall]

/-- A continuous nonnegative density is determined pointwise by its law. -/
theorem eq_of_densityLaw {F G : E 3 → ℝ} (hf : Continuous F) (hg : Continuous G)
    (hn : ∀ z, 0 ≤ F z) (hn' : ∀ z, 0 ≤ G z)
    (h : densityLaw F = densityLaw G) : F = G := by
  apply (Continuous.ae_eq_iff_eq volume hf hg).mp
  have he := (withDensity_eq_iff_of_sigmaFinite (μ := volume)
    hf.measurable.ennreal_ofReal.aemeasurable hg.measurable.ennreal_ofReal.aemeasurable).mp h
  filter_upwards [he] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (hn x) (hn' x)).mp hx

private theorem average_continuous (ν : Measure (E 3)) [IsProbabilityMeasure ν]
    (hf : Valid G) : Continuous (average ν G) := by
  obtain ⟨B,hB⟩ := hf.bound
  have hc := hf.cont
  exact continuous_of_dominated (F := fun x z => G (x-z))
    (fun _ => by fun_prop) (fun _ => Eventually.of_forall fun _ => hB _)
    (integrable_const B) (Eventually.of_forall fun _ => by fun_prop)

theorem eta_law [IsProbabilityMeasure ν] (hp : 2 < p) (hb : 0 < b)
    (hv : ∀ i, 0 < v i) (he : listLaw p l = Measure.conv ν (listLaw p (List.ofFn v))) :
    densityLaw (etaDensity p ν v b) = sumLaw (listLaw p l) (scaledLaw p b) := by
  letI := listLaw_probability hp (List.ofFn v)
  letI := scaledLaw_probability hp b
  have hl := pos_scales hv
  rw [etaDensity,average_law (block_ok hp hb hl).1,groupLaw_eq hp hb hl,
    ← listLaw_group hp,listLaw,he]
  change Measure.conv ν (Measure.conv (scaledLaw p b) (listLaw p (List.ofFn v))) =
    Measure.conv (Measure.conv ν (listLaw p (List.ofFn v))) (scaledLaw p b)
  rw [Measure.conv_comm (scaledLaw p b),Measure.conv_assoc]

theorem eta_average [IsProbabilityMeasure ν] (hp : 2 < p) (hb : 0 < b)
    (hv : ∀ i, 0 < v i) (he : listLaw p l = Measure.conv ν (listLaw p (List.ofFn v))) :
    etaDensity p ν v b = average (listLaw p l) (vector p b) := by
  letI := listLaw_probability hp l
  have hf := (block_ok hp hb (pos_scales hv)).1
  have hg := vector_valid hp hb
  refine eq_of_densityLaw (average_continuous ν hf) (average_continuous (listLaw p l) hg)
    (fun _ => integral_nonneg fun _ => hf.nn _) (fun _ => integral_nonneg fun _ => hg.nn _) ?_
  rw [eta_law hp hb hv he,average_law (vector_valid hp hb),scaledLaw_eq hp hb]

theorem split_spatial (hp : 2 < p) {x : E (n+2)} (hx : ∀ k, 0 ≤ x k)
    {i j : Fin (n+2)} (hij : i ≠ j) (hs : Split p x (x j) (rest i j)) :
    ∃ (ν : Measure (E 3)) (m : ℕ) (v : Fin m → ℝ),
      IsProbabilityMeasure ν ∧ RadialRemainder ν ∧ (∀ i, 0 < v i ∧ v i ≤ x j) ∧
      ∀ b, 0 < b → marginal (etaDensity p ν v b) =
        offset (remainder p (tail x i j)) (f p b) := by
  obtain ⟨ν,m,v,hν,hR,hv,he⟩ := split_tail hp hx hij hs
  letI := hν
  refine ⟨ν,m,v,hν,hR,hv,fun b hb => ?_⟩
  have ht : TestControl (f p b) := ⟨f_cont hp b,_,f_norm hp hb⟩
  have hnn : ∀ t ∈ List.ofFn (tail x i j), 0 ≤ t := by
    intro t h
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp h
    exact hx _
  rw [eta_average hp hb (fun i => (hv i).1) he,
    (average_list_marginal hp hnn (vector_valid hp hb)).2,
    funext (fun t => (plane_mass hp hb t).2),sweep_eq hp _ ht]

variable [IsProbabilityMeasure ν]

theorem eta_valid (hν : RotationInvariant ν) (hp : 2 < p) (hb : 0 < b) (hv : ∀ i, 0 < v i) :
    Valid (etaDensity p ν v b) ∧ (∫ z, etaDensity p ν v b z) = 1 := by
  obtain ⟨hf,hu,_⟩ := block_ok hp hb (pos_scales hv)
  exact ⟨average_valid hν.spherical hf,(average_mass _ hf).trans hu⟩

theorem eta_bound (hp : 2 < p) (hb : 0 < b) (hv : ∀ i, 0 < v i) (z : E 3) :
    ‖etaDensity p ν v b z‖ ≤ b⁻¹^3 * sSup (Set.range (vector p 1)) := by
  let C := b⁻¹^3 * sSup (Set.range (vector p 1))
  suffices h : ∀ t, ‖block p (List.ofFn v) b t‖ ≤ C by
    exact (norm_integral_le_of_norm_le (integrable_const (μ := ν) C)
      (Eventually.of_forall fun y => h (z-y))).trans_eq (by simp [C])
  have hl := pos_scales hv
  generalize List.ofFn v = l' at *
  cases l' with
  | nil => exact single_cap hp hb
  | cons d l' =>
    obtain ⟨hd,hl'⟩ := List.forall_mem_cons.mp hl
    obtain ⟨hf,hu,_⟩ := block_ok hp hd hl'
    intro t
    rw [block,convolve]
    refine (norm_integral_le_of_norm_le ((hf.integ.comp_sub_left t).const_mul C) ?_).trans_eq ?_
    · filter_upwards with y
      rw [norm_mul,Real.norm_of_nonneg (hf.nn _)]
      exact mul_le_mul_of_nonneg_right (single_cap hp hb y) (hf.nn _)
    rw [integral_const_mul,integral_sub_left_eq_self,hu,mul_one]

theorem pair_as_eta (hν : RotationInvariant ν) (hp : 2 < p) (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ i, 0 < v i) :
    sumDensity p ν v a b 0 = convolve (vector p a) (etaDensity p ν v b) 0 := by
  have hl := pos_scales hv
  have hf := vector_valid hp ha
  have hg := (block_ok hp hb hl).1
  have hperm : (a::(List.ofFn v ++ [b])).Perm (a::b::List.ofFn v) :=
    List.Perm.cons a (by simpa only [List.append_nil] using
      (show (List.ofFn v ++ [b]).Perm (b::(List.ofFn v ++ [])) from List.perm_middle))
  have hside : ∀ t ∈ List.ofFn v ++ [b], 0 < t :=
    List.forall_mem_append.mpr ⟨hl,by simp [hb]⟩
  rw [sumDensity,block_perm hp ha hside hperm,block,etaDensity]
  have hleft := average_valid hν.spherical (hf.combine hg)
  have hright := hf.combine (average_valid hν.spherical hg)
  obtain ⟨B,hB⟩ := hg.nice.bound
  have hfu := vector_unit hp ha
  have hgu := (block_ok hp hb hl).2.1
  have hleft₁ := (average_mass ν (hf.combine hg)).trans (hf.unit hg hfu hgu)
  have hright₁ := hf.unit (average_valid hν.spherical hg) hfu ((average_mass ν hg).trans hgu)
  have hm := (second_from_radial hleft.cont hleft.rad hleft₁).deriv
  rw [average_marginal hν.spherical (hf.combine hg),marginal_convolve hf hg,
    offset_act hf.nice.integ hf.nice.cont ⟨hg.nice.cont,B,hB⟩,
    ← average_marginal hν.spherical hg,← marginal_convolve hf (average_valid hν.spherical hg),
    (second_from_radial hright.cont hright.rad hright₁).deriv] at hm
  exact (mul_left_cancel₀ (by have := Real.pi_pos; positivity : (-2:ℝ)*π ≠ 0) hm).symm

theorem fixed_profile (hp : 2 < p) (h : RadialRemainder ν)
    (hv : ∀ i, 0 < v i ∧ v i ≤ c₀) :
    PairKernel.StrictProfile (fun a b => sumDensity p ν v a b 0) c₀ := by
  refine ⟨?_,?_⟩
  · intro a b ha hb
    have hd := (fixed_product hp h (fun i => (hv i).1) (mul_pos ha hb)).1
    obtain ⟨hf,_,hF⟩ := hd a b ha hb
    obtain ⟨hg,_,hG⟩ := hd b a hb ha
    let L := List.ofFn v
    have move (u : ℝ) : (L ++ [u]).Perm (u :: L) :=
      by simpa only [List.append_nil] using
        (show (L ++ [u]).Perm (u :: (L ++ [])) from List.perm_middle)
    have hswap : (a :: (L ++ [b])).Perm (b :: (L ++ [a])) :=
      ((move b).cons a).trans ((List.Perm.swap b a L).trans ((move a).cons b).symm)
    have he : weightedSumLaw p ν v a b = weightedSumLaw p ν v b a := by
      rw [weightedSumLaw,weightedSumLaw,← listLaw_group hp,← listLaw_group hp,listLaw_perm hp hswap]
    exact congrFun (eq_of_densityLaw hf.cont hg.cont hf.nn hg.nn (hF.trans (he.trans hG.symm))) 0
  intro r x y hr hx hc hs hxy
  have hy := hx.trans hxy
  exact (fixed_product hp h (fun i => (hv i).1) hr).2
    (show x ∈ {a : ℝ | 0 < a ∧ r/a ≤ a ∧ ∀ i, v i ≤ a} from
      ⟨hx,(div_le_iff₀ hx).mpr (by nlinarith only [hs]),fun i => (hv i).2.trans hc⟩)
    (show y ∈ {a : ℝ | 0 < a ∧ r/a ≤ a ∧ ∀ i, v i ≤ a} from
      ⟨hy,(div_le_iff₀ hy).mpr (by nlinarith only [hs,pow_le_pow_left₀ hx.le hxy.le 2]),
        fun i => (hv i).2.trans (hc.trans hxy.le)⟩) hxy

end Lp.Space
end
