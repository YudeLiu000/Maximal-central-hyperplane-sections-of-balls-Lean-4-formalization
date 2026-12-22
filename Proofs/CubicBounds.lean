import CubicTangent
import CubicTools

noncomputable section
open Set Real
namespace Lp.Low.Cubic
open Overlap (J)
variable {p u : ℝ}

def cube (x : ℝ) := |x|^3

theorem shift_lower (hp : 2 < p) (hu : 0 < u) (he : u^2 ≤ 2*v p * J p^2) (t : ℝ) :
    avg u t ≤ signed p 1 1 cube t := by
  obtain ⟨s,hs,h⟩ := tangent t hu
  let F := fun x => cube (t+x)
  have hf : Growth F := shift_growth cube_growth t
  let G := (fun _ : ℝ => avg u t - s*u^2) + s • (fun x : ℝ => x^2)
  have hg := (const_growth (avg u t - s*u^2)).add ((pow_growth 2 (by decide)).scale s)
  have hle : (2:ℝ) • G ≤ F + (fun x => F (-x)) := by
    intro x
    have hx := h x
    rw [avg_comm x t] at hx
    conv_rhs at hx => rw [avg]
    simp only [Pi.smul_apply,Pi.add_apply,G,F,cube,smul_eq_mul,← sub_eq_add_neg]
    linarith only [hx]
  have hh := signed_le hp (hg.scale 2) (hf.add hf.flip) hle 1 1 0
  rw [signed_scalar,signed_add hp hf hf.flip,signed_flip hp hf,Pi.add_apply,neg_zero,
    show signed p 1 1 F 0 = signed p 1 1 cube t from signed_shift p cube t,signed_add hp (const_growth _) ((pow_growth 2 (by decide)).scale s),
    signed_scalar,signed_const hp] at hh
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,signed_11_2 hp] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left he hs]

theorem lower (hp : 2 < p) (hu : 0 < u) (he : u^2 ≤ 2*v p) :
    4*u^3 ≤ V3 p := by
  have hj := Jpos hp
  let t := u*J p
  have ht : 0 < t := mul_pos hu hj
  have ht' : t^2 ≤ 2*v p * J p^2 := by
    rw [show t^2 = u^2*J p^2 by unfold t;ring]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  let F := fun x => cube (t+x)
  have hf : Growth F := shift_growth cube_growth t
  have hle : F + (fun x => F (-x)) ≤ (2:ℝ) • signed p 1 1 cube := by
    intro x
    have hh := shift_lower hp ht ht' x
    rw [avg] at hh
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,F,cube,← sub_eq_add_neg]
    exact (div_le_iff₀' two_pos).mp hh
  have h := signed_le hp (hf.add hf.flip) ((signed_growth hp (show Growth cube from cube_growth) 1 1).scale 2) hle 1 1 0
  have hs : signed p 1 1 (signed p 1 1 cube) = signed p 2 2 cube := by
    change move p 1 (move p (-1) (signed p 1 1 cube)) = _
    rw [move_neg hp (show Growth cube from cube_growth),move_pos]
  rw [signed_add hp hf hf.flip,signed_flip hp hf,Pi.add_apply,neg_zero,
    show signed p 1 1 F 0 = signed p 1 1 cube t from signed_shift p cube t,signed_scalar,Pi.smul_apply,smul_eq_mul,hs] at h
  have hh := shift_lower hp ht ht' t
  rw [avg_high ht.le le_rfl] at hh
  rw [V3,le_div_iff₀ (by positivity)]
  change _ ≤ signed p 2 2 cube 0
  unfold t at hh h
  linarith only [hh,h]

theorem upper (hp : 2 < p) (s : ℝ) :
    2*s*V3 p ≤ 4*v p*s^2 + 4*d p + 36*(v p)^2 := by
  have hj := Jpos hp
  let z := s * J p
  have hle : (2*z) • cube ≤ z^2 • (fun x : ℝ => x^2) + (fun x : ℝ => x^4) := by
    intro x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,cube]
    have h : 0 ≤ |x|^2*(z-|x|)^2 := by positivity
    have h₂ := sq_abs x
    rw [show x^4 = (x^2)^2 by ring,← h₂]
    linarith only [h]
  have hh := signed_le hp (cube_growth.scale (2*z))
    (((pow_growth 2 (by decide)).scale (z^2)).add (pow_growth 4 (by decide))) hle 2 2 0
  rw [signed_scalar,signed_add hp ((pow_growth 2 (by decide)).scale _) (pow_growth 4 (by decide)),
    signed_scalar,Pi.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    signed_22_2 hp,signed_22_4 hp] at hh
  unfold z at hh
  rw [V3,← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hj
  linarith only [hh]

end Lp.Low.Cubic
end
#print axioms Lp.Low.Cubic.lower
#print axioms Lp.Low.Cubic.upper
