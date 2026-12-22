import Planar

/-! # Longest planar chords, without a centering assumption

Both endpoints may be chosen anywhere in the closed ball. Strict convexity
bounds their Euclidean radii, and the parallelogram identity determines
when a pair realizes the diameter. -/

noncomputable section
open Real Set
namespace Lp.Planar
variable {p : ℝ} {x y : E 2}

private theorem chord_power (hp : 2 < p) : ((2:ℝ)^(-1/p))^p = 1/2 := by
  have hp' : p ≠ 0 := by linarith
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),div_mul_cancel₀ _ hp',
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_one,one_div]

/-- The sharp Euclidean radius, with both diagonal coordinates specified. -/
theorem endpoint_radius_sq (hp : 2 < p) (hx : x ∈ ballP 2 p) :
    ‖x‖^2 ≤ 2*((2:ℝ)^(-1/p))^2 ∧
    (‖x‖^2 = 2*((2:ℝ)^(-1/p))^2 ↔
      |x 0| = (2:ℝ)^(-1/p) ∧ |x 1| = (2:ℝ)^(-1/p)) := by
  have hc : 0 < (2:ℝ)^(-1/p) := by positivity
  have hp' : 0 < p/2 := by linarith
  change (∑ i, |x i|^p) ≤ 1 at hx
  rw [Fin.sum_univ_two] at hx
  rw [Lp.norm_sq,Fin.sum_univ_two]
  have h : (1/2)*(x 0)^2 + (1/2)*(x 1)^2 ≤ ((2:ℝ)^(-1/p))^2 ∧
      ((1/2)*(x 0)^2 + (1/2)*(x 1)^2 = ((2:ℝ)^(-1/p))^2 → (x 0)^2 = (x 1)^2) := by
    by_cases he : (x 0)^2 = (x 1)^2
    · refine ⟨?_,fun _ => he⟩
      have hb : (x 0)^2 ≤ ((2:ℝ)^(-1/p))^2 := by
        apply (rpow_le_rpow_iff (sq_nonneg _) (sq_nonneg _) hp').mp
        rw [square_rpow ((2:ℝ)^(-1/p)),abs_of_pos hc,chord_power hp]
        rw [← square_rpow,← square_rpow,← he] at hx
        linarith only [hx]
      linarith only [hb,he]
    have hs := (strictConvexOn_rpow (by linarith : 1 < p/2)).2
      (show (x 0)^2 ∈ Ici (0:ℝ) from sq_nonneg (x 0))
      (show (x 1)^2 ∈ Ici (0:ℝ) from sq_nonneg (x 1)) he
      (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    simp only [smul_eq_mul,square_rpow] at hs
    have ht : (1/2)*(x 0)^2 + (1/2)*(x 1)^2 < ((2:ℝ)^(-1/p))^2 := by
      apply (rpow_lt_rpow_iff (by positivity) (sq_nonneg _) hp').mp
      rw [square_rpow ((2:ℝ)^(-1/p)),abs_of_pos hc,chord_power hp]
      linarith only [hx,hs]
    exact ⟨ht.le,fun h => (ht.ne h).elim⟩
  refine ⟨by linarith only [h.1],?_,?_⟩
  · intro he
    have hb := h.2 (by linarith only [he])
    constructor
    · apply (sq_eq_sq₀ (abs_nonneg _) hc.le).mp
      rw [sq_abs]
      linarith only [hb,he]
    apply (sq_eq_sq₀ (abs_nonneg _) hc.le).mp
    rw [sq_abs]
    linarith only [hb,he]
  rintro ⟨h₀,h₁⟩
  rw [← sq_abs (x 0),← sq_abs (x 1),h₀,h₁,two_mul]

/-- The longest chords are precisely the two diagonals. No hypothesis
requires that the chord be central, or that either endpoint be on the boundary. -/
theorem longest_chord (hp : 2 < p) (hx : x ∈ ballP 2 p) (hy : y ∈ ballP 2 p) :
    ‖x-y‖ ≤ 2*√2/(2:ℝ)^(1/p) ∧
    (‖x-y‖ = 2*√2/(2:ℝ)^(1/p) ↔
      y = -x ∧ |x 0| = (2:ℝ)^(-1/p) ∧ |x 1| = (2:ℝ)^(-1/p)) := by
  obtain ⟨hr,he⟩ := endpoint_radius_sq hp hx
  have hs := (endpoint_radius_sq hp hy).1
  have hd : (2*√2/(2:ℝ)^(1/p))^2 = 8*((2:ℝ)^(-1/p))^2 := by
    rw [neg_div,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_pow,mul_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have ha : ‖x-y‖^2 + ‖x+y‖^2 = 2*(‖x‖^2+‖y‖^2) := by
    simp [Lp.norm_sq,Fin.sum_univ_two]
    ring
  have h₀ := sq_nonneg ‖x+y‖
  have hd' : 0 ≤ 2*√2/(2:ℝ)^(1/p) := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hd',← sq_eq_sq₀ (norm_nonneg _) hd',hd]
  refine ⟨by linarith only [ha,hr,hs,h₀],?_,?_⟩
  · intro h
    have hz : x+y = 0 := by
      apply norm_eq_zero.mp
      apply (sq_eq_sq₀ (norm_nonneg _) (le_refl 0)).mp
      linarith only [ha,hr,hs,h,h₀]
    refine ⟨?_,he.mp (by linarith only [ha,h,hr,hs,h₀])⟩
    calc
      y = -x+(x+y) := by rw [← add_assoc,neg_add_cancel,zero_add]
      _ = -x := by rw [hz,add_zero]
  rintro ⟨rfl,h⟩
  rw [sub_neg_eq_add,← two_smul ℝ x,norm_smul,Real.norm_of_nonneg two_pos.le,
    mul_pow,he.mpr h]
  ring

/-- One explicit maximizing pair is given by the two opposite constant vectors. -/
theorem longest_chord_attained (hp : 2 < p) :
    ∃ x ∈ ballP 2 p, -x ∈ ballP 2 p ∧
      (∀ i, x i = (2:ℝ)^(-1/p)) ∧ ‖x-(-x)‖ = 2*√2/(2:ℝ)^(1/p) := by
  let x : E 2 := WithLp.toLp 2 (fun _ : Fin 2 => (2:ℝ)^(-1/p))
  have hc : 0 < (2:ℝ)^(-1/p) := by positivity
  have hx : x ∈ ballP 2 p := by
    norm_num [ballP,x,Fin.sum_univ_two,abs_of_pos hc,chord_power hp]
  have hy : -x ∈ ballP 2 p := by
    norm_num [ballP,x,Fin.sum_univ_two,abs_of_pos hc,chord_power hp]
  exact ⟨x,hx,hy,fun _ => rfl,
    (longest_chord hp hx hy).2.mpr ⟨rfl,abs_of_pos hc,abs_of_pos hc⟩⟩

end Lp.Planar
end

#print axioms Lp.Planar.longest_chord
#print axioms Lp.Planar.longest_chord_attained
