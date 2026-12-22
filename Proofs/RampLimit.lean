import RampGrid
noncomputable section
open Set Real Filter Topology
namespace Lp.Ramps
variable {G : ℝ → ℝ} {h : ℝ}

theorem poly_sandwich (ha : AntitoneOn G (Ici 0)) (hh : 0 < h) {N : ℕ} {y : ℝ}
    (hy : 0 ≤ y) (hy' : y < (N:ℝ)*h) :
    G (y+h) - G ((N:ℝ)*h) ≤ poly G h N y ∧
      poly G h N y ≤ G (max (y-h) 0) - G ((N:ℝ)*h) := by
  let k := ⌊y/h⌋₊
  have hl : (k:ℝ)*h ≤ y := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hy hh.le))
  have hr : y < ((k:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
  have hk : k < N := by
    exact_mod_cast (lt_of_mul_lt_mul_right (hl.trans_lt hy') hh.le)
  have h₁ := poly_anti ha hh N hl
  have h₂ := poly_anti ha hh N
    (show y ≤ ((k+1:ℕ):ℝ)*h from by rw [Nat.cast_succ]; exact hr.le)
  rw [poly_grid G hh _ _ hk.le] at h₁
  rw [poly_grid G hh _ _ hk, Nat.cast_succ] at h₂
  refine ⟨le_trans (sub_le_sub_right ?_ _) h₂,
    h₁.trans (sub_le_sub_right ?_ _)⟩
  · exact ha (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity)) (by linarith)
  exact ha (mem_Ici.mpr (le_max_right _ _)) (mem_Ici.mpr (by positivity))
    (max_le (by linarith) (by positivity))

def mesh (n : ℕ) := 1 / ((n:ℝ)+1)
def count (n : ℕ) := (n+1)^2
theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity
theorem edge (n : ℕ) : (count n:ℝ) * mesh n = (n:ℝ)+1 := by
  unfold count mesh
  push_cast
  field_simp

theorem poly_bound (ha : AntitoneOn G (Ici 0)) (h₀ : ∀ z, 0 ≤ z → 0 ≤ G z)
    (hh : 0 < h) (N : ℕ) {y : ℝ} (hy : 0 ≤ y) : ‖poly G h N y‖ ≤ G 0 := by
  rw [Real.norm_of_nonneg (poly_nonneg ha hh N y)]
  apply (poly_anti ha hh N hy).trans
  have he := poly_grid G hh N 0 (Nat.zero_le _)
  simp only [Nat.cast_zero, zero_mul] at he
  rw [he]
  exact sub_le_self _ (h₀ _ (by positivity))

theorem poly_limit (ha : AntitoneOn G (Ici 0)) (hc : Continuous G)
    (hlim : Tendsto G atTop (𝓝 0)) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun n => poly G (mesh n) (count n) y) atTop (𝓝 (G y)) := by
  have hm : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Tendsto (fun n => (count n:ℝ)*mesh n) atTop atTop := by
    simp_rw [edge]
    exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hz := hlim.comp he
  have hl := (hc.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := y)).add hm)).sub hz
  have hr := (hc.continuousAt.tendsto.comp
    (((tendsto_const_nhds (x := y)).sub hm).max (tendsto_const_nhds (x := (0:ℝ))))).sub hz
  rw [add_zero,sub_zero] at hl
  simp only [sub_zero,max_eq_left hy] at hr
  have hs := (he.eventually (eventually_gt_atTop y)).mono fun n h =>
    poly_sandwich ha (mesh_pos n) hy h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr
    (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)

end Lp.Ramps
end
#print axioms Lp.Ramps.poly_limit
