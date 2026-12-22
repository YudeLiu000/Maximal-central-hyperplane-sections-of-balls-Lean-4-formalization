import LogDerivative
noncomputable section
open Set Real
namespace Lp.Low
variable {x y u : ℝ}

def avg (x y : ℝ) := (|x+y|^3 + |x-y|^3)/2

theorem avg_comm (x y : ℝ) : avg x y = avg y x := by
  rw [avg,avg,add_comm x y,abs_sub_comm]

theorem avg_abs (x y : ℝ) : avg |x| |y| = avg x y := by
  have h (x y : ℝ) : avg |x| y = avg x y := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    rw [abs_of_nonpos hx,avg,avg,show -x+y=-(x-y) by ring,show -x-y=-(x+y) by ring,
      abs_neg,abs_neg,add_comm]
  rw [h,avg_comm,h,avg_comm]

theorem avg_high (hy : 0 ≤ y) (hx : y ≤ x) : avg x y = x^3+3*x*y^2 := by
  rw [avg,abs_of_nonneg (by linarith : 0 ≤ x+y),abs_of_nonneg (by linarith : 0 ≤ x-y)]
  ring

theorem avg_minor (hx : 0 ≤ x) (hy : 0 ≤ y) : y^3+3*y*x^2 ≤ avg x y := by
  rcases le_total x y with h|h
  · rw [avg_comm,avg_high hx h]
  rw [avg_high hy h]
  linarith only [pow_nonneg (sub_nonneg.mpr h) 3]

theorem tangent_high (hy : 0 ≤ y) (hu : y ≤ u) (hx : y ≤ x) :
    3*(u^2+y^2)*(x^2-u^2) ≤ 2*u*(avg x y-avg u y) := by
  rw [avg_high hy hx,avg_high hy hu]
  have he : 0 ≤ 2*u*x+u^2-3*y^2 := by
    nlinarith [mul_le_mul hu hx hy (hy.trans hu)]
  linarith only [mul_nonneg (sq_nonneg (x-u)) he]

theorem tangent_pos (hy : 0 ≤ y) (hu : 0 < u) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ x : ℝ, 0 ≤ x → avg u y + s*(x^2-u^2) ≤ avg x y := by
  rcases le_total u y with h|h
  · refine ⟨3*y,by positivity,fun x hx => ?_⟩
    rw [avg_comm u y,avg_high hu.le h]
    linarith only [avg_minor hx hy]
  refine ⟨3*(u^2+y^2)/(2*u),by positivity,fun x hx => ?_⟩
  rw [← le_sub_iff_add_le',div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (2*u)]
  rcases le_total y x with he|he
  · exact tangent_high hy h he
  have h' := tangent_high hy h (le_refl y)
  rw [avg_comm x y,avg_high hx he]
  rw [avg_high hy le_rfl] at h'
  linarith only [h',mul_nonneg (sq_nonneg (u-y))
    (sub_nonneg.mpr (pow_le_pow_left₀ hx he 2))]

theorem tangent (y : ℝ) (hu : 0 < u) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ x : ℝ, avg u y + s*(x^2-u^2) ≤ avg x y := by
  obtain ⟨s,hs,h⟩ := tangent_pos (abs_nonneg y) hu
  refine ⟨s,hs,fun x => ?_⟩
  have he := h |x| (abs_nonneg x)
  rw [sq_abs,avg_abs,show avg u |y| = avg u y from
    (by simpa only [abs_of_pos hu] using avg_abs u y)] at he
  exact he

end Lp.Low
end
