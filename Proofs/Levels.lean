import Continuity
import Mathlib.Topology.Order.LocalExtr

/-! Proposition 3.2. Geometry and compactness of a fixed pair-sum level. -/
noncomputable section
open Set Real Filter Topology
namespace Lp
variable {n : ℕ} {M : ℝ} {a b : E n} {i j : Fin n}

def level (n : ℕ) (M : ℝ) : Set (E n) :=
  {a | ‖a‖ = 1 ∧
    (∀ i j : Fin n, i ≠ j → (a i)^2 + (a j)^2 ≤ M) ∧
    ∃ i j : Fin n, i ≠ j ∧ (a i)^2 + (a j)^2 = M}

theorem level_sphere : level n M ⊆ Metric.sphere 0 1 := by
  intro a ha
  simpa [Metric.mem_sphere] using ha.1

theorem level_unique {N : ℝ} (ha : a ∈ level n M) (hb : a ∈ level n N) : M = N := by
  obtain ⟨i,j,hij,hij'⟩ := ha.2.2
  obtain ⟨k,l,hkl,hkl'⟩ := hb.2.2
  exact le_antisymm (hij'.ge.trans (hb.2.1 i j hij)) (hkl'.ge.trans (ha.2.1 k l hkl))

theorem level_compact (n : ℕ) (M : ℝ) : IsCompact (level n M) := by
  let I := {ij : Fin n × Fin n // ij.1 ≠ ij.2}
  let val := fun (r : I) (a : E n) => (a r.val.1)^2+(a r.val.2)^2
  have hc (r : I) : Continuous (val r) := by unfold val; fun_prop
  have h : level n M = Metric.sphere 0 1 ∩
      ((⋂ r : I, {a | val r a ≤ M}) ∩ ⋃ r : I, {a | val r a = M}) := by
    ext a
    simp only [level, mem_setOf_eq, mem_inter_iff, Metric.mem_sphere, dist_zero_right,
      mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨ha,hu,i,j,hij,he⟩
      exact ⟨ha, fun r => hu _ _ r.property, ⟨(i,j),hij⟩,he⟩
    · rintro ⟨ha,hu,r,he⟩
      exact ⟨ha,fun i j hij => hu ⟨(i,j),hij⟩,_,_,r.property,he⟩
  rw [h]
  exact (isCompact_sphere _ _).inter_right
    ((isClosed_iInter fun r => isClosed_le (hc r) continuous_const).inter
      (isClosed_iUnion_of_finite fun r => isClosed_eq (hc r) continuous_const))

theorem Orbit.level (h : Orbit a b) (ha : a ∈ Lp.level n M) : b ∈ Lp.level n M := by
  refine ⟨h.norm_eq.symm.trans ha.1, ?_⟩
  obtain ⟨σ,he⟩ := h
  have hs (k : Fin n) : (b k)^2 = (a (σ k))^2 := by rw [← sq_abs, ← he, sq_abs]
  constructor
  · intro i j hij
    rw [hs,hs]
    exact ha.2.1 _ _ (σ.injective.ne hij)
  · obtain ⟨i,j,hij,hij'⟩ := ha.2.2
    refine ⟨σ.symm i, σ.symm j,σ.symm.injective.ne hij,?_⟩
    rw [hs,hs,show σ (σ.symm i) = i from σ.apply_symm_apply i,
      show σ (σ.symm j) = j from σ.apply_symm_apply j,hij']

theorem top_level (ha : ‖a‖ = 1) (hij : i ≠ j) (hle : (a j)^2 ≤ (a i)^2)
    (hb : ∀ k, k ≠ i → (a k)^2 ≤ (a j)^2) :
    a ∈ level n ((a i)^2 + (a j)^2) := by
  refine ⟨ha,?_,i,j,hij,rfl⟩
  intro k l hkl
  by_cases hk : k = i
  · subst k
    exact add_le_add le_rfl (hb l hkl.symm)
  by_cases hl : l = i
  · subst l
    rw [add_comm (a k ^ 2)]
    exact add_le_add le_rfl (hb k hk)
  exact add_le_add ((hb _ hk).trans hle) (hb _ hl)

def arcM (n : ℕ) (s : ℝ) : ℝ := 2/(2+((n:ℝ)-2)*s)

theorem arc_level (hn : 3 ≤ n) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    arc n s ∈ level n (arcM n s) := by
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have hx : x.val = 0 := rfl
  have hy : y.val = 1 := rfl
  have hnn : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < 2+((n:ℝ)-2)*s := by nlinarith [hs.1]
  have ha (k : Fin n) : (arc n s k)^2 =
      (if k.val < 2 then 1 else s) / (2+((n:ℝ)-2)*s) := by
    simp only [arc, PiLp.toLp_apply]
    split <;> simp [div_pow,sq_sqrt hs.1,sq_sqrt hd.le]
  have he : (arc n s x)^2 + (arc n s y)^2 = arcM n s := by
    simp only [ha, hx, hy, arcM, if_pos (show 0 < 2 by decide), if_pos (show 1 < 2 by decide)]
    ring
  rw [← he]
  apply top_level (arc_unit (by omega) hs.1) (show x ≠ y by omega)
  · simp [ha,hx,hy]
  · intro k _
    simp only [ha, hy, if_pos (show 1 < 2 by decide)]
    exact div_le_div_of_nonneg_right (by split <;> linarith [hs.2]) hd.le

theorem arcM_inj (hn : 3 ≤ n) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : arcM n s = arcM n t) : s = t := by
  have hnn : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hds : 0 < 2+((n:ℝ)-2)*s := by nlinarith
  have hdt : 0 < 2+((n:ℝ)-2)*t := by nlinarith
  have he := (div_eq_div_iff hds.ne' hdt.ne').mp h
  apply mul_left_cancel₀ (show (n:ℝ)-2 ≠ 0 by linarith)
  linarith

theorem balance_level (ha : a ∈ level n M) (hpos : ∀ k, 0 ≤ a k)
    (hd : Antitone fun k => a k) (he : Eligible a i j)
    {δ : ℝ} (hδ : δ ∈ Icc (0:ℝ) (halfGap a i j)) : balance a i j δ ∈ level n M := by
  have hij := he.1
  have hne : i ≠ j := by omega
  have hu := hδ.2
  unfold halfGap at hu
  have hl := hδ.1
  have hle : δ ≤ (a i)^2 := by nlinarith [sq_nonneg (a j)]
  have hb := (balance_norm a hne hl hle).trans ha.1
  have hi : (balance a i j δ i)^2 = (a i)^2 - δ := by
    simp [balance,sq_sqrt (sub_nonneg.mpr hle)]
  have hj : (balance a i j δ j)^2 = (a j)^2 + δ := by
    simp [balance,hne.symm,sq_sqrt (add_nonneg (sq_nonneg (a j)) hl)]
  have hk (k : Fin n) (h1 : k ≠ i) (h2 : k ≠ j) :
      (balance a i j δ k)^2 = (a k)^2 := by simp [balance,h1,h2]
  have hm {u v : Fin n} (h : u ≤ v) : (a v)^2 ≤ (a u)^2 :=
    pow_le_pow_left₀ (hpos v) (hd h) 2
  rcases he.2 with ht | ⟨ht,_,_⟩
  · have ht₀ := top_level ha.1 hne (hm (by omega)) (fun k h => hm (by omega))
    have ht₁ := top_level hb hne (show (balance a i j δ j)^2 ≤ (balance a i j δ i)^2 by linarith)
      (by
        intro k hki
        by_cases hkj : k = j
        · rw [hkj]
        rw [hk k hki hkj,hj]
        exact (hm (show j ≤ k by omega)).trans (by linarith))
    rw [level_unique ha ht₀, show (a i)^2+(a j)^2 =
        (balance a i j δ i)^2 + (balance a i j δ j)^2 by linarith]
    exact ht₁
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have hx : x.val = 0 := rfl
  have hy : y.val = 1 := rfl
  have hxy : x ≠ y := by omega
  have hbx := hk x (by omega) (by omega)
  have hby := hk y (by omega) (by omega)
  have ht₀ := top_level ha.1 hxy (hm (by omega)) (fun k h => hm (by omega))
  rw [level_unique ha ht₀, ← hbx, ← hby]
  apply top_level hb hxy
  · rw [hbx,hby]
    exact hm (by omega)
  intro k hkx
  rw [hby]
  have hiy := hm (show y ≤ i by omega)
  by_cases hki : k = i
  · rw [hki,hi]
    linarith
  by_cases hkj : k = j
  · rw [hkj,hj]
    linarith
  rw [hk k hki hkj]
  exact hm (by omega)

end Lp
end
