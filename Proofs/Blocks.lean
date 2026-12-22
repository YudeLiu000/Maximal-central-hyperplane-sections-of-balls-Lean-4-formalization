import MaximalSections
/-! The full block hypothesis of Lemma 3.1, expressed using the indices
of the unbalanced coordinates. Every constructor consumes distinct indices. -/
noncomputable section
open Real Set
namespace Lp
variable {n : ℕ} {p : ℝ} {a : E n} {i j : Fin n}

def Triangle (p x y z : ℝ) : Prop :=
  let r := p/(p-1)
  x^r ≤ y^r+z^r ∧ y^r ≤ x^r+z^r ∧ z^r ≤ x^r+y^r

inductive Split (p : ℝ) (a : E n) (c : ℝ) : Finset (Fin n) → Prop
| nil : Split p a c ∅
| small {s : Finset (Fin n)} {x : Fin n} :
    x ∉ s → a x ≤ c → Split p a c s → Split p a c (insert x s)
| pair {s : Finset (Fin n)} {x y : Fin n} :
    x ∉ s → y ∉ s → x ≠ y → 0 < a x → a x = a y → Split p a c s →
    Split p a c (insert x (insert y s))
| triple {s : Finset (Fin n)} {x y z : Fin n} :
    x ∉ s → y ∉ s → z ∉ s → x ≠ y → y ≠ z → x ≠ z →
    0 < a x → 0 < a y → 0 < a z → Triangle p (a x) (a y) (a z) →
    Split p a c s → Split p a c (insert x (insert y (insert z s)))

def rest (i j : Fin n) : Finset (Fin n) := Finset.univ.filter fun k => k ≠ i ∧ k ≠ j
def indexPrefix (n r : ℕ) : Finset (Fin n) := Finset.univ.filter fun k => k.val < r

theorem Split.fill {s t : Finset (Fin n)} {c : ℝ} (h : Split p a c s) (hst : s ⊆ t)
    (hle : ∀ k ∈ t, k ∉ s → a k ≤ c) : Split p a c t := by
  suffices aux : ∀ d : Finset (Fin n), (∀ k ∈ d, k ∉ s ∧ a k ≤ c) → Split p a c (d ∪ s) by
    rw [← Finset.sdiff_union_of_subset hst]
    exact aux _ fun k hk => ⟨(Finset.mem_sdiff.mp hk).2, hle k
      (Finset.mem_sdiff.mp hk).1 (Finset.mem_sdiff.mp hk).2⟩
  intro d
  induction d using Finset.induction_on with
  | empty => simp [h]
  | @insert x d hx ih =>
    intro hd
    have hh := hd x (Finset.mem_insert_self _ _)
    rw [Finset.insert_union]
    exact .small (by simpa using And.intro hx hh.1) hh.2
      (ih fun k hk => hd k (Finset.mem_insert_of_mem hk))

theorem Triangle.of_equal (hp : 2 < p) {x y : ℝ} (hy : 0 < y) (hx : y ≤ x) :
    Triangle p x x y := by
  have hy' := Real.rpow_nonneg hy.le (p/(p-1))
  have hxy := Real.rpow_le_rpow hy.le hx (show 0 ≤ p/(p-1) from
    div_nonneg (by linarith) (by linarith))
  unfold Triangle
  dsimp
  exact ⟨by linarith,by linarith,by linarith⟩

theorem split_prefix (hp : 2 < p) (hd : Antitone fun k => a k)
    (_hi : 2 ≤ i.val) (hi' : 0 < a i)
    (ht : ∀ k l : Fin n, k.val < 2 → l.val < 2 → a k = a l)
    (he : ∀ k : Fin n, 2 ≤ k.val → k.val ≤ i.val → a k = a i)
    (c : ℝ) (r : ℕ) (hr : 2 ≤ r) (hri : r ≤ i.val) :
    Split p a c (indexPrefix n r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    let x : Fin n := ⟨0, by omega⟩
    let y : Fin n := ⟨1, by omega⟩
    have hx : x.val = 0 := rfl
    have hy : y.val = 1 := rfl
    have hxy := ht x y (by omega) (by omega)
    have hpos := hi'.trans_le (hd (show x ≤ i by omega))
    by_cases hr2 : r = 2
    · have e : indexPrefix n r = {x,y} := by
        ext k
        simp [indexPrefix]
        omega
      rw [e]
      exact .pair (by simp) (by simp) (by omega) hpos hxy .nil
    by_cases hr3 : r = 3
    · let z : Fin n := ⟨2, by omega⟩
      have hz : z.val = 2 := rfl
      have e : indexPrefix n r = {x,y,z} := by
        ext k
        simp [indexPrefix]
        omega
      have hz' := hi'.trans_le (hd (show z ≤ i by omega))
      rw [e]
      exact .triple (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)
        hpos (hxy ▸ hpos) hz' (by rw [← hxy]; exact Triangle.of_equal hp hz' (hd (show x ≤ z by omega))) .nil
    let u : Fin n := ⟨r-2, by omega⟩
    let v : Fin n := ⟨r-1, by omega⟩
    have hu : u.val = r-2 := rfl
    have hv : v.val = r-1 := rfl
    have e : indexPrefix n r = insert u (insert v (indexPrefix n (r-2))) := by
      ext k
      simp [indexPrefix]
      omega
    rw [e]
    exact .pair (by simp [indexPrefix,hu]) (by simp [indexPrefix,hv]; omega) (by omega)
      (hi'.trans_le (hd (show u ≤ i by omega)))
      ((he u (by omega) (by omega)).trans (he v (by omega) (by omega)).symm)
      (ih (r-2) (by omega) (by omega) (by omega))

theorem Eligible.split (h : Eligible a i j) (hp : 2 < p)
    (ha : ∀ k, 0 ≤ a k) (hd : Antitone fun k => a k) (hlt : a j < a i) :
    Split p a (a j) (rest i j) := by
  obtain ⟨hij,h⟩ := h
  have hs : Split p a (a j) (indexPrefix n i.val) := by
    rcases h with hi|⟨hi,ht,he⟩
    · rw [hi, show indexPrefix n 0 = ∅ by ext; simp [indexPrefix]]
      exact .nil
    exact split_prefix hp hd hi ((ha j).trans_lt hlt) ht he _ _ hi le_rfl
  apply hs.fill
  · intro k hk
    simp [indexPrefix] at hk
    simp [rest]
    omega
  intro k hk hki
  simp [indexPrefix] at hki
  simp [rest] at hk
  exact hd (show j ≤ k by omega)

end Lp
end
