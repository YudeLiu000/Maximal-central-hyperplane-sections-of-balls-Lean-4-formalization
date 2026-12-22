import Balance

/-! Corollary 3.3. The path has n large coordinates and one small coordinate.
We parametrize it by the small square t, so the velocity in the squared
coordinates is constant. -/
noncomputable section
open Set Real
namespace Lp
variable {n : ℕ} {p t : ℝ}

def roots (x : Fin n → ℝ) : E n := WithLp.toLp 2 fun i => √(x i)

def along (n : ℕ) (t : ℝ) (i : Fin (n+1)) : ℝ :=
  if i = Fin.last n then t else (1-t)/n

def uniformPath (n : ℕ) (t : ℝ) := roots (along n t)

def stopAt (n : ℕ) := 1/((n:ℝ)+1)

theorem stopAt_pos (n : ℕ) : 0 < stopAt n := by unfold stopAt; positivity

theorem small_bound (hn : 3 ≤ n) (ht : t ≤ stopAt n) : t ≤ (1-t)/(n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold stopAt at ht
  rw [le_div_iff₀ hn']
  linarith [(le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp ht]

theorem along_pos (hn : 3 ≤ n) (ht : t ∈ Icc (0:ℝ) (stopAt n)) (i : Fin (n+1)) :
    0 ≤ along n t i := by
  unfold along
  split
  · exact ht.1
  exact ht.1.trans (small_bound hn ht.2)

theorem uniform_norm (hn : 3 ≤ n) (ht : t ∈ Icc (0:ℝ) (stopAt n)) :
    ‖uniformPath n t‖ = 1 := by
  have hs : ‖uniformPath n t‖ ^ 2 = 1 := by
    rw [norm_sq,Fin.sum_univ_castSucc]
    simp only [uniformPath,roots,PiLp.toLp_apply,Real.sq_sqrt (along_pos hn ht _)]
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp [along]
    field_simp
    ring
  nlinarith [norm_nonneg (uniformPath n t)]

theorem uniform_cont (n : ℕ) : Continuous (uniformPath n) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp
    (f := fun t i => √(along n t i)) ?_
  apply continuous_pi
  intro i
  unfold along
  split <;> fun_prop

theorem uniform_start (n : ℕ) : uniformPath n 0 = diag (n+1) n := by
  ext i
  have hl : (Fin.last n).val = n := rfl
  by_cases h : i = Fin.last n
  · subst i
    simp [uniformPath,roots,along,diag]
  simp [uniformPath,roots,along,diag,h,show i.val < n by omega]

theorem uniform_end (hn : 3 ≤ n) : uniformPath n (stopAt n) = diag (n+1) (n+1) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have eq : (1-stopAt n) / (n:ℝ) = stopAt n := by
    unfold stopAt
    field_simp
    ring
  ext i
  simp [uniformPath,roots,along,diag,eq]
  simp [stopAt]

def dropDirection (i j : Fin n) (k : Fin n) : ℝ :=
  if k = i then -1 else if k = j then 1 else 0

def uniformSlope (n : ℕ) : Fin (n+1) → ℝ :=
  (n:ℝ)⁻¹ • ∑ i : Fin n, dropDirection i.castSucc (Fin.last n)

theorem along_affine (hn : 3 ≤ n) (t s : ℝ) :
    along n s = along n t + (s-t) • uniformSlope n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp [along,uniformSlope,Finset.sum_apply,dropDirection,Ne.symm (Fin.castSucc_ne_last _)]
    field_simp
    ring
  · simp [along,uniformSlope,Finset.sum_apply,dropDirection]
    field_simp
    ring

theorem roots_drop {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (i j : Fin n) (δ : ℝ) :
    roots (x + δ • dropDirection i j) = balance (roots x) i j δ := by
  ext k
  by_cases hi : k = i
  · subst k
    simp [roots,dropDirection,balance,sq_sqrt (hx i),sub_eq_add_neg]
  by_cases hj : k = j
  · subst k
    simp [roots,dropDirection,balance,hi,sq_sqrt (hx j)]
  simp [roots,dropDirection,balance,hi,hj]

end Lp
end
