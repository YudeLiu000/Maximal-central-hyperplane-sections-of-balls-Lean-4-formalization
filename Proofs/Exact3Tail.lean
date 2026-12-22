import SpaceSumLaw
import Mathlib.MeasureTheory.Group.Convolution

/-! The independent spatial sum of a list of scales, including zeros.
The list is permuted and zero scales removed at the level of laws, before
any coordinate projection. -/
noncomputable section
open MeasureTheory Set Filter
namespace Lp.Space
open Layers

variable {p a b c : ℝ} {l w : List ℝ} {F : E 3 → ℝ}

def listLaw (p : ℝ) : List ℝ → Measure (E 3)
  | [] => Measure.dirac 0
  | a :: l => Measure.conv (scaledLaw p a) (listLaw p l)

theorem scaledLaw_probability (hp : 2 < p) (a : ℝ) : IsProbabilityMeasure (scaledLaw p a) := by
  letI := densityLaw_prob (vector_valid hp one_pos) (vector_unit hp one_pos)
  unfold scaledLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem listLaw_probability (hp : 2 < p) (l : List ℝ) : IsProbabilityMeasure (listLaw p l) := by
  induction l with
  | nil => rw [listLaw]; infer_instance
  | cons d l ih =>
    letI := scaledLaw_probability hp d
    rw [listLaw]
    infer_instance

theorem scaledLaw_zero (hp : 2 < p) : scaledLaw p 0 = Measure.dirac 0 := by
  letI := densityLaw_prob (vector_valid hp one_pos) (vector_unit hp one_pos)
  ext s hs
  rw [scaledLaw,Measure.map_apply (by fun_prop) hs,Measure.dirac_apply' _ hs]
  by_cases h : (0 : E 3) ∈ s <;> simp [Set.preimage,h]

theorem listLaw_perm (hp : 2 < p) (hl : l.Perm w) : listLaw p l = listLaw p w := by
  induction hl with
  | nil => rfl
  | cons d _ ih => rw [listLaw,listLaw,ih]
  | swap d e l =>
    letI := scaledLaw_probability hp d
    letI := scaledLaw_probability hp e
    letI := listLaw_probability hp l
    simp only [listLaw]
    rw [← Measure.conv_assoc,Measure.conv_comm (scaledLaw p e),Measure.conv_assoc]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem listLaw_append (hp : 2 < p) (l w : List ℝ) :
    listLaw p (l ++ w) = Measure.conv (listLaw p l) (listLaw p w) := by
  letI := listLaw_probability hp w
  induction l with
  | nil => simp [listLaw]
  | cons d l ih =>
    letI := listLaw_probability hp l
    rw [List.cons_append,listLaw,ih,listLaw,Measure.conv_assoc]

theorem listLaw_group (hp : 2 < p) (a : ℝ) (l : List ℝ) :
    listLaw p (a :: l) = groupLaw p l a := by
  induction l generalizing a with
  | nil =>
    letI := scaledLaw_probability hp a
    simp [listLaw,groupLaw]
  | cons d l ih =>
    rw [listLaw,ih,groupLaw]
    rfl

theorem erase_spatial_zeros (hp : 2 < p) (hw : ∀ t ∈ w, 0 ≤ t ∧ t ≤ c) :
    ∃ (m : ℕ) (v : Fin m → ℝ), (∀ i, 0 < v i ∧ v i ≤ c) ∧
      listLaw p w = listLaw p (List.ofFn v) := by
  induction w with
  | nil => exact ⟨0,Fin.elim0,fun i => Fin.elim0 i,by simp⟩
  | cons d w ih =>
    obtain ⟨hd,hw⟩ := List.forall_mem_cons.mp hw
    obtain ⟨m,v,hv,he⟩ := ih hw
    rcases hd.1.eq_or_lt with hz|hz
    · letI := listLaw_probability hp w
      refine ⟨m,v,hv,?_⟩
      rw [listLaw,← hz,scaledLaw_zero hp,Measure.dirac_zero_conv,he]
    refine ⟨m+1,Fin.cons d v,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using And.intro hz hd.2
      · simpa using hv j
    rw [List.ofFn_cons,listLaw,listLaw,he]

theorem average_of_conv (μ ν : Measure (E 3)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hf : Valid F) :
    average (Measure.conv μ ν) F = average μ (average ν F) := by
  funext x
  obtain ⟨M,hM⟩ := hf.bound
  have hc := hf.cont
  have h : Integrable (fun y : E 3 × E 3 => F (x-(y.1+y.2))) (μ.prod ν) :=
    (integrable_const M).mono' (by fun_prop) (Eventually.of_forall fun _ => hM _)
  unfold average Measure.conv
  rw [integral_map (by fun_prop) ((show Continuous (fun y => F (x-y)) by fun_prop).aestronglyMeasurable),
    integral_prod _ h]
  simp only [sub_add_eq_sub_sub]

theorem average_list_marginal (hp : 2 < p) (hl : ∀ t ∈ l, 0 ≤ t) (hf : Valid F) :
    Valid (average (listLaw p l) F) ∧
    marginal (average (listLaw p l) F) = sweep p l (marginal F) := by
  induction l with
  | nil =>
    rw [listLaw,show average (Measure.dirac 0) F = F by funext x; simp [average]]
    exact ⟨hf,rfl⟩
  | cons d l ih =>
    obtain ⟨hd,hl⟩ := List.forall_mem_cons.mp hl
    obtain ⟨hg,he⟩ := ih hl
    letI := listLaw_probability hp l
    rw [listLaw,sweep_cons]
    rcases hd.eq_or_lt with hz|hz
    · rw [← hz,scaledLaw_zero hp,Measure.dirac_zero_conv]
      refine ⟨hg,?_⟩
      funext x
      rw [he,plus]
      simp only [zero_mul,add_zero,integral_mul_const,f_mass hp,one_mul]
    letI := scaledLaw_probability hp d
    rw [average_of_conv _ _ hf,← scaledLaw_eq hp hz,average_convolve (vector_valid hp hz)]
    refine ⟨(vector_valid hp hz).combine hg,?_⟩
    rw [marginal_convolve (vector_valid hp hz) hg,
      funext (fun t => (plane_mass hp hz t).2),he,plus_act p hz]

theorem average_list_vector (hp : 2 < p) (_hb : 0 < b) (hl : ∀ t ∈ l, 0 < t) :
    average (listLaw p l) (vector p b) = block p l b := by
  cases l with
  | nil => funext x; simp [listLaw,average,block]
  | cons d l =>
    obtain ⟨hd,hl⟩ := List.forall_mem_cons.mp hl
    have h := (block_ok hp hd hl).1
    rw [listLaw_group hp, ← groupLaw_eq hp hd hl,average_convolve h,block]
    funext x
    unfold convolve
    rw [← integral_sub_left_eq_self (fun y => block p l d y * vector p b (x-y)) volume x]
    simp only [sub_sub_cancel,mul_comm]

end Lp.Space
end
#print axioms Lp.Space.average_list_marginal
