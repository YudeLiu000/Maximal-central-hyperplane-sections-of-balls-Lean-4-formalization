import ShapeBounds

/-! Uniformly bounded approximation of a decreasing convex profile by
positive sums of ramps. Every ramp is a three-dimensional ball marginal
when evaluated at x². -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Ramps
variable {G : ℝ → ℝ} {h : ℝ}

def ramp (a y : ℝ) := max (a-y) 0
def change (G : ℝ → ℝ) (h : ℝ) (j : ℕ) :=
  (G ((j:ℝ)*h) - G (((j:ℝ)+1)*h)) / h

def part (G : ℝ → ℝ) (h : ℝ) (j : ℕ) (y : ℝ) :=
  change G h j * (ramp (((j:ℝ)+1)*h) y - ramp ((j:ℝ)*h) y)
def poly (G : ℝ → ℝ) (h : ℝ) (N : ℕ) (y : ℝ) :=
  ∑ j ∈ Finset.range N, part G h j y

theorem change_nonneg (ha : AntitoneOn G (Ici 0)) (hh : 0 < h) (j : ℕ) :
    0 ≤ change G h j := by
  have hl : (j:ℝ)*h ≤ ((j:ℝ)+1)*h := by linarith
  exact div_nonneg (sub_nonneg.mpr (ha (mem_Ici.mpr (by positivity))
    (mem_Ici.mpr (by positivity)) hl)) hh.le

theorem change_anti (hc : ConvexOn ℝ (Ici 0) G) (hh : 0 < h) (j : ℕ) :
    change G h (j+1) ≤ change G h j := by
  have hl : (j:ℝ)*h ∈ Ici (0:ℝ) := mem_Ici.mpr (by positivity)
  have hr : ((j:ℝ)+1+1)*h ∈ Ici (0:ℝ) := mem_Ici.mpr (by positivity)
  have he := hc.2 hl hr (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at he
  rw [show 1/2*((j:ℝ)*h) + 1/2*(((j:ℝ)+1+1)*h) = ((j:ℝ)+1)*h by ring] at he
  unfold change
  rw [Nat.cast_succ]
  exact div_le_div_of_nonneg_right (by linarith) hh.le

theorem poly_ramps (G : ℝ → ℝ) (h : ℝ) (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    poly G h (N+1) y =
      (∑ j ∈ Finset.range N, (change G h j - change G h (j+1)) * ramp (((j:ℝ)+1)*h) y) +
        change G h N * ramp (((N:ℝ)+1)*h) y := by
  induction N with
  | zero => simp [poly,part,ramp,max_eq_right (neg_nonpos.mpr hy)]
  | succ N ih =>
    rw [poly,Finset.sum_range_succ]
    change poly G h (N+1) y + part G h (N+1) y = _
    rw [ih]
    rw [Finset.sum_range_succ,part, Nat.cast_succ]
    ring

theorem poly_anti (ha : AntitoneOn G (Ici 0)) (hh : 0 < h) (N : ℕ) :
    Antitone (poly G h N) := by
  intro x y hxy
  apply Finset.sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (change_nonneg ha hh j)
  have hl : (j:ℝ)*h ≤ ((j:ℝ)+1)*h := by linarith
  unfold ramp
  grind

theorem poly_nonneg (ha : AntitoneOn G (Ici 0)) (hh : 0 < h) (N : ℕ) (y : ℝ) :
    0 ≤ poly G h N y := by
  apply Finset.sum_nonneg
  intro j _
  have hl : (j:ℝ)*h ≤ ((j:ℝ)+1)*h := by linarith
  exact mul_nonneg (change_nonneg ha hh j) (sub_nonneg.mpr (max_le_max (sub_le_sub_right hl _) le_rfl))

theorem poly_top (G : ℝ → ℝ) (hh : 0 < h) {N : ℕ} {y : ℝ} (hy : (N:ℝ)*h ≤ y) :
    poly G h N y = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have h₁ : (j:ℝ)+1 ≤ N := by exact_mod_cast Finset.mem_range.mp hj
  have h₂ := (mul_le_mul_of_nonneg_right h₁ hh.le).trans hy
  rw [part,ramp,ramp,max_eq_right (sub_nonpos.mpr h₂),
    max_eq_right (sub_nonpos.mpr (by linarith : (j:ℝ)*h ≤ y))]
  ring

theorem poly_grid (G : ℝ → ℝ) (hh : 0 < h) (N k : ℕ) (hk : k ≤ N) :
    poly G h N ((k:ℝ)*h) = G ((k:ℝ)*h) - G ((N:ℝ)*h) := by
  induction N with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp [poly]
  | succ N ih =>
    rcases eq_or_lt_of_le hk with he|hl
    · subst k
      rw [poly_top G hh le_rfl,sub_self]
    have hkn : k ≤ N := by omega
    have h₀ := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ N by exact_mod_cast hkn) hh.le
    rw [poly,Finset.sum_range_succ]
    change poly G h N ((k:ℝ)*h) + part G h N ((k:ℝ)*h) = _
    rw [ih hkn,part,change,ramp,ramp,max_eq_left (sub_nonneg.mpr (by linarith)),
      max_eq_left (sub_nonneg.mpr h₀),Nat.cast_succ]
    field_simp
    ring

end Lp.Ramps
end
