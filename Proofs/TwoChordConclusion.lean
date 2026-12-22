import AreaDef
import FullChord

noncomputable section
open Set Real MeasureTheory
namespace Lp.Arc.Fourier
variable {m : ℕ} {q s : ℝ}

/-- A prescribed convex coordinate uniquely fixes both chord weights. -/
theorem weight_unique (hq : q ∈ Ioo (0:ℝ) (1/2)) (hm : 2 ≤ m)
    (hs : s ∈ Ioo (0:ℝ) 1) {a : ℝ}
    (he : (1-a)*coord m (theta q) 1 + a*coord m (theta q) 0 = coord m (theta q) s) :
    a = weight m (theta q) s := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h := (weight_spec hm' (theta_range hq) hs).2
  have hlt := coord_strictAnti hm' (theta_range hq)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  apply mul_right_cancel₀ (sub_pos.mpr hlt).ne'
  linarith only [he,h]

theorem interpolate_given (hq : q ∈ Ioo (0:ℝ) (1/2)) (hm : 2 ≤ m)
    (hs : s ∈ Ioo (0:ℝ) 1) (hc : m = 2 ∨ s ≤ 1/2) {a : ℝ}
    (he : (1-a)*coord m (theta q) 1 + a*coord m (theta q) 0 = coord m (theta q) s) :
    let p := P m q (rho q)
    let r := R m q (rho q)
    a ∈ Ioo (0:ℝ) 1 ∧ p s < (1-a)*p 1 + a*p 0 ∧ r s < (1-a)*r 1 + a*r 0 := by
  have h := manuscript_estimates hq hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hw := weight_unique hq hm hs he
  have ha : a ∈ Ioo (0:ℝ) 1 := hw.symm ▸ (weight_spec hm' h.moment hs).1
  have hlt := coord_strictAnti hm' h.moment
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  have hcv := h.convex.2 (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.ne
    (sub_pos.mpr ha.2) ha.1 (sub_add_cancel 1 _)
  simp only [smul_eq_mul,he,h.left,h.right] at hcv
  refine ⟨ha,(h.majorant s hs).trans_lt hcv,tail_chord (n := m+2) (s := s)
    (J := J m q (rho q) (theta q) s) ha.1 h.tail_pos ?_⟩
  rw [hw]
  exact h.tail s hs (hc.imp_left (by omega))

theorem interpolate (hq : q ∈ Ioo (0:ℝ) (1/2)) (hm : 2 ≤ m)
    (hs : s ∈ Ioo (0:ℝ) 1) (hc : m = 2 ∨ s ≤ 1/2) :
    let a := weight m (theta q) s
    let z := coord m (theta q)
    let p := P m q (rho q)
    let r := R m q (rho q)
    a ∈ Ioo (0:ℝ) 1 ∧ (1-a)*z 1 + a*z 0 = z s ∧
    p s < (1-a)*p 1 + a*p 0 ∧ r s < (1-a)*r 1 + a*r 0 := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have he := (weight_spec hm' (theta_range hq) hs).2
  obtain ⟨ha,hp,hr⟩ := interpolate_given hq hm hs hc he
  exact ⟨ha,he,hp,hr⟩

/-- The inequality for the actual section volume, retaining the prescribed
coefficient and the two strict comparisons rather than choosing a new weight. -/
theorem interpolate_section (hq : q ∈ Ioo (0:ℝ) (1/2)) (hm : 2 ≤ m)
    (hs : s ∈ Ioo (0:ℝ) 1) (hc : m = 2 ∨ s ≤ 1/2) :
    let a := weight m (theta q) s
    let F := fun t => sectionVol (1/q) (arc (m+2) t)
    a ∈ Ioo (0:ℝ) 1 ∧ F s < (1-a)*F 1 + a*F 0 := by
  obtain ⟨ha,_,hp,hr⟩ := interpolate hq hm hs hc
  have h := manuscript_estimates hq hm
  refine ⟨ha, ?_⟩
  apply lt_of_mul_lt_mul_left _ h.norm_pos.le
  rw [h.split s (Ioo_subset_Icc_self hs),mul_add,
    mul_left_comm (C m q) (1-weight m (theta q) s),
    mul_left_comm (C m q) (weight m (theta q) s),
    h.split 1 (right_mem_Icc.mpr zero_le_one), h.split 0 (left_mem_Icc.mpr zero_le_one)]
  linarith only [hp,hr]

theorem interpolate_area (hp : 2 < q) (hm : 2 ≤ m)
    (hs : s ∈ Ioo (0:ℝ) 1) (hc : m = 2 ∨ s ≤ 1/2) :
    let a := weight m (theta (1/q)) s
    let F := Introduction.A q (n:=m+2)
    a ∈ Ioo (0:ℝ) 1 ∧ F (arc (m+2) s) <
      (1-a)*F (diag (m+2) (m+2)) + a*F (diag (m+2) 2) := by
  have hq : 1/q ∈ Ioo (0:ℝ) (1/2) :=
    ⟨one_div_pos.mpr (by linarith),one_div_lt_one_div_of_lt two_pos hp⟩
  obtain ⟨ha,hi⟩ := interpolate_section hq hm hs hc
  dsimp only at hi
  rw [one_div_one_div,arc_one,arc_zero] at hi
  refine ⟨ha,?_⟩
  simp only [Introduction.A, ← mul_div_assoc, ← add_div]
  exact (div_lt_div_iff_of_pos_right (ballVolume_pos _ (by linarith : 0 < q))).mpr hi

theorem section_interior {p : ℝ} (hp : 2 < p) (hm : 2 ≤ m)
    (hs : s ∈ Ioo (0:ℝ) 1) (hc : m = 2 ∨ s ≤ 1/2) :
    sectionVol p (arc (m+2) s) <
      max (sectionVol p (arc (m+2) 0)) (sectionVol p (arc (m+2) 1)) := by
  obtain ⟨ha,hi⟩ := interpolate_area hp hm hs hc
  simp only [Introduction.A,← mul_div_assoc,← add_div] at hi
  have hh := (div_lt_div_iff_of_pos_right (ballVolume_pos _ (by linarith : 0 < p))).mp hi
  rw [arc_zero,arc_one]
  refine hh.trans_le ?_
  have hl := mul_le_mul_of_nonneg_left (le_max_left
    (sectionVol p (diag (m+2) 2)) (sectionVol p (diag (m+2) (m+2)))) ha.1.le
  have hr := mul_le_mul_of_nonneg_left (le_max_right
    (sectionVol p (diag (m+2) 2)) (sectionVol p (diag (m+2) (m+2)))) (sub_nonneg.mpr ha.2.le)
  linarith only [hl,hr]

/-- With just one small coordinate the positive correction retains a pole. -/
theorem one_uncancelled {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) (2/5))
    (hs : s ∈ Ioo (0:ℝ) 1) :
    invWeight 1 θ s * (1-s) =
      1-s + (1+k θ)*(2-s/2)*s/(1-s) ∧
    0 < (1+k θ)*(2-s/2)*s := by
  have hk : 0 < k θ := lt_trans (by norm_num) (k_range hθ).1
  have ht := sub_pos.mpr hs.2
  constructor
  · simp only [invWeight,Nat.cast_one]
    field_simp
    ring
  exact mul_pos (mul_pos (by positivity) (by linarith [hs.2])) hs.1

end Lp.Arc.Fourier
end
#print axioms Lp.Arc.Fourier.interpolate
#print axioms Lp.Arc.Fourier.tailuniform
#print axioms Lp.Arc.Fourier.tailsmall
