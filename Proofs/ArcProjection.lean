import LocalShape
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The continuous projection onto the arc that preserves the largest
sum of two coordinate squares. -/
noncomputable section
open Set Real Filter Topology
namespace Lp
variable {n : ℕ} {a : E n} {s M : ℝ}

def distinctPairs (n : ℕ) := (Finset.univ : Finset (Fin n × Fin n)).filter fun r => r.1 ≠ r.2
theorem pairs_nonempty (hn : 3 ≤ n) : (distinctPairs n).Nonempty := by
  refine ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  simp

def pairValue (r : Fin n × Fin n) (a : E n) := (a r.1)^2 + (a r.2)^2

def maxPair (hn : 3 ≤ n) (a : E n) :=
  (distinctPairs n).sup' (pairs_nonempty hn) (fun r => pairValue r a)

theorem maxPair_cont (hn : 3 ≤ n) : Continuous (maxPair hn) :=
  Continuous.finset_sup'_apply (f := pairValue) (pairs_nonempty hn)
    (fun r _ => by unfold pairValue; fun_prop)

theorem maxPair_level (hn : 3 ≤ n) (ha : ‖a‖ = 1) : a ∈ level n (maxPair hn a) := by
  refine ⟨ha, ?_, ?_⟩
  · intro i j hij
    exact Finset.le_sup' (fun r => pairValue r a)
      (show (i,j) ∈ distinctPairs n from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)
  obtain ⟨r,hr,he⟩ := Finset.exists_mem_eq_sup' (pairs_nonempty hn) (fun r => pairValue r a)
  exact ⟨r.1,r.2,(Finset.mem_filter.mp hr).2,he.symm⟩

theorem level_upper (ha : a ∈ level n M) : M ≤ 1 := by
  obtain ⟨i,j,hij,hM⟩ := ha.2.2
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => (a k)^2) (s := ({i,j} : Finset (Fin n)))
    (Finset.subset_univ _) (fun k _ _ => sq_nonneg (a k))
  rw [Finset.sum_insert (by simp [hij]),Finset.sum_singleton,← norm_sq,ha.1,one_pow,hM] at h
  exact h

theorem level_lower (hn : 3 ≤ n) (ha : a ∈ level n M) : 2/(n:ℝ) ≤ M := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hne (i : Fin (m+1)) : i ≠ finRotate (m+1) i := by
    by_cases h : i = Fin.last m
    · rw [h,finRotate_last]
      intro he
      have h' := congrArg Fin.val he
      simp at h'
      omega
    have h' := coe_finRotate_of_ne_last h
    intro he
    rw [← he] at h'
    omega
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => ha.2.1 i (finRotate (m+1) i) (hne i))
  rw [Finset.sum_add_distrib,Equiv.sum_comp (finRotate (m+1)) (fun i => (a i)^2),
    ← norm_sq,ha.1,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hs
  rw [div_le_iff₀ (by positivity)]
  linarith

def arcParameter (hn : 3 ≤ n) (a : E n) := (2/maxPair hn a - 2) / ((n:ℝ)-2)

theorem maxPair_pos (hn : 3 ≤ n) (ha : ‖a‖ = 1) : 0 < maxPair hn a := by
  have hn' : 0 < n := by omega
  exact lt_of_lt_of_le (by positivity) (level_lower hn (maxPair_level hn ha))

theorem arcParameter_cont (hn : 3 ≤ n) (ha : ‖a‖ = 1) : ContinuousAt (arcParameter hn) a :=
  ((continuousAt_const.div (maxPair_cont hn).continuousAt (maxPair_pos hn ha).ne').sub
    continuousAt_const).div_const _

theorem parameter_mem (hn : 3 ≤ n) (ha : ‖a‖ = 1) : arcParameter hn a ∈ Icc (0:ℝ) 1 := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ)-2 := by linarith
  have hl := maxPair_level hn ha
  have hm := maxPair_pos hn ha
  unfold arcParameter
  constructor
  · apply div_nonneg _ hn₀.le
    rw [sub_nonneg,le_div_iff₀ hm]
    linarith [level_upper hl]
  rw [div_le_iff₀ hn₀,one_mul,sub_le_sub_iff_right,div_le_iff₀ hm]
  have hh := (div_le_iff₀ (show (0:ℝ) < n by linarith)).mp (level_lower hn hl)
  linarith

theorem parameter_level (hn : 3 ≤ n) (ha : ‖a‖ = 1) :
    a ∈ level n (arcM n (arcParameter hn a)) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hm := maxPair_pos hn ha
  have he : arcM n (arcParameter hn a) = maxPair hn a := by
    have hd : 0 < (n:ℝ)-2 := by linarith
    have he : 2 + ((n:ℝ)-2)*arcParameter hn a = 2 / maxPair hn a := by
      unfold arcParameter
      field_simp
      ring
    rw [arcM,he]
    field_simp
  rw [he]
  exact maxPair_level hn ha

/-- The height function on the arc, including both endpoint values. -/
theorem arc_height (hn : 3 ≤ n) :
    (∀ s ∈ Icc (0:ℝ) 1, maxPair hn (arc n s) = arcM n s) ∧
    StrictAntiOn (arcM n) (Icc 0 1) ∧ arcM n 0 = 1 ∧ arcM n 1 = 2/(n:ℝ) := by
  refine ⟨fun _ hs => level_unique (maxPair_level hn (arc_level hn hs).1) (arc_level hn hs),
    ?_,by norm_num [arcM],?_⟩
  · intro s hs t _ hst
    have hnn : (3:ℝ) ≤ n := by exact_mod_cast hn
    exact div_lt_div_of_pos_left two_pos
      (show 0 < 2+((n:ℝ)-2)*s by nlinarith [hs.1])
      (by nlinarith)
  rw [arcM,mul_one,show 2+((n:ℝ)-2) = n by ring]

theorem arc_continuousAt (hn : 3 ≤ n) (hs : s ∈ Icc (0:ℝ) 1) :
    ContinuousAt (arc n) s := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < 2 + ((n:ℝ)-2)*s := by nlinarith [hs.1]
  unfold arc
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).continuousAt.comp
    (f := fun u i => (if i.val < 2 then 1 else √u) / √(2+((n:ℝ)-2)*u)) ?_
  apply continuousAt_pi.mpr
  intro i
  have hu : ContinuousAt (fun t : ℝ => if i.val < 2 then (1:ℝ) else √t) s := by
    by_cases hi : i.val < 2
    · simp only [if_pos hi]; exact continuousAt_const
    · simp only [if_neg hi]; exact continuous_sqrt.continuousAt
  have hv : ContinuousAt (fun t : ℝ => √(2+((n:ℝ)-2)*t)) s := by fun_prop
  exact hu.div hv (Real.sqrt_pos.mpr hd).ne'

/-- Each level has exactly one representative on the arc. -/
theorem parameter_unique (hn : 3 ≤ n) (ha : ‖a‖ = 1) :
    ∃! s : ℝ, s ∈ Icc (0:ℝ) 1 ∧ a ∈ level n (arcM n s) := by
  obtain ⟨hheight,hdec,hzero,hone⟩ := arc_height hn
  have hl := maxPair_level hn ha
  have harc : ContinuousOn (arc n) (Icc (0:ℝ) 1) :=
    fun _ hs => (arc_continuousAt hn hs).continuousWithinAt
  have hc : ContinuousOn (arcM n) (Icc (0:ℝ) 1) :=
    ((maxPair_cont hn).comp_continuousOn harc).congr (fun s hs => (hheight s hs).symm)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' zero_le_one hc
    (show maxPair hn a ∈ Icc (arcM n 1) (arcM n 0) by
      rw [hzero,hone]
      exact ⟨level_lower hn hl,level_upper hl⟩)
  have hlev : a ∈ level n (arcM n s) := by rw [he]; exact hl
  refine ⟨s,⟨hs,hlev⟩,?_⟩
  intro t ht
  exact hdec.injOn ht.1 hs (level_unique ht.2 hlev)

theorem parameter_arc (hn : 3 ≤ n) (hs : s ∈ Icc (0:ℝ) 1) :
    arcParameter hn (arc n s) = s := by
  have ha := (arc_level hn hs).1
  exact arcM_inj hn (parameter_mem hn ha).1 hs.1
    (level_unique (parameter_level hn ha) (arc_level hn hs))

end Lp
end
#print axioms Lp.parameter_unique
#print axioms Lp.parameter_arc
