import LowScale
import LowWeight

/-! Three negative radii. The product of their ratios is at most one
on the integration simplex, hence a polynomial majorant suffices. -/
noncomputable section
open MeasureTheory Filter Set Real
namespace Lp.Low
open Overlap (J)
variable {p r t x y z : ℝ} {i h : ℕ}

theorem prod_le_one (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x+y+z ≤ 2) : x*y*z ≤ 1 := by
  have h : x*y ≤ 1 := by nlinarith [sq_nonneg (x-y)]
  rcases le_total z 1 with hz'|hz'
  · exact mul_le_one₀ h hz hz'
  have h' : x*y ≤ 1/2 := by nlinarith [sq_nonneg (x-y)]
  exact (mul_le_mul h' (show z ≤ 2 by linarith) hz (by norm_num)).trans_eq (by norm_num)

def tmon (i h : ℕ) (t : ℝ) (x : ℝ × ℝ × ℝ) :=
  x.1^i*x.2.1^i*x.2.2^i*cut h (t-x.1-x.2.1-x.2.2)

theorem tmon_int (i h : ℕ) (t : ℝ) : Integrable (tmon i h t) (cube t) :=
  cube_int (by unfold tmon cut; fun_prop) _

theorem tmon_val (ht : 0 ≤ t) (i : ℕ) (hh : h ≠ 0) :
    (∫ x, tmon i h t x ∂cube t) = tetCoeff i i i h * t^(i+(i+(i+h+1)+1)+1) := by
  have hi := tmon_int i h t
  rw [cube,integral_prod _ hi]
  have he := tet_beta (le_refl t) i i i h hh
  have he' : cut (i+(i+(i+h+1)+1)+1) t = t^(i+(i+(i+h+1)+1)+1) := by rw [cut,max_eq_left ht]
  rw [he'] at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards with x
  have hs : Integrable (fun yz : ℝ × ℝ => tmon i h t (x,yz)) (plane t) :=
    plane_int (by unfold tmon cut; fun_prop) _
  exact integral_prod _ hs

theorem tet_mono (hr : 0 < r) (ht : t ≤ 2) (hi : (i:ℝ) ≤ p-1) (hh : h ≠ 0)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    tet p r t h (x,y,z) ≤ tmon i h t (x,y,z) := by
  unfold tet tmon
  dsimp only
  rcases le_total (x+y+z) t with hs|hs
  · apply mul_le_mul_of_nonneg_right _ (by unfold cut; positivity)
    have hxy := mul_le_mul (kernel_le p hr hx) (kernel_le p hr hy)
      (kernel_nonneg p r hy) (by positivity)
    apply (mul_le_mul hxy (kernel_le p hr hz) (kernel_nonneg _ _ hz) (by positivity)).trans
    rw [← Real.mul_rpow hx hy,← Real.mul_rpow (by positivity) hz,← mul_pow,← mul_pow,
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' (by positivity) (prod_le_one hx hy hz (hs.trans ht))
      (by positivity) hi
  rw [cut,max_eq_right (by linarith),zero_pow hh,mul_zero,mul_zero]

theorem tet_bound (hp : 2 < p) (hr : 0 < r) (ht : t ∈ Icc (0:ℝ) 2)
    (hi : (i:ℝ) ≤ p-1) (hh : h ≠ 0) :
    signed p 0 3 (cut h) (t*r) ≤
      (tetCoeff i i i h*t^(i+(i+(i+h+1)+1)+1))*polyWeight p h 3 r := by
  have hp₀ : 0 < p := by linarith
  rw [mul_comm t r,scale_three hp hr ht.1 hh,polyWeight,mul_comm (tetCoeff _ _ _ _ * _),
    ← tmon_val ht.1 i hh]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine integral_mono_ae (cube_int (tet_cont hp _ _ _) _) (tmon_int _ _ _) ?_
  filter_upwards [cube_pos t] with x hx
  exact tet_mono hr ht.2 hi hh hx.1 hx.2.1 hx.2.2

theorem tet_integral (hp : 2 < p) (ht : t ∈ Icc (0:ℝ) 2)
    (hi : (i:ℝ) ≤ p-1) (hh : h ∈ Icc 1 4) :
    (∫ r, signed p 0 3 (cut h) (t*r) ∂radii p) / J p^h ≤
      (tetCoeff i i i h*t^(i+(i+(i+h+1)+1)+1))*pref p h 3*m p h := by
  have h₀ : h ≠ 0 := by have := hh.1; omega
  have hq : Integrable (fun r => signed p 0 3 (cut h) (t*r)) (radii p) := by
    simpa only [zero_add] using (signed_growth hp (cut_grows h hh.2) 0 3).int hp t 0
  have he := integral_mono_ae hq ((weight_int hp h 3).const_mul
    (tetCoeff i i i h*t^(i+(i+(i+h+1)+1)+1)))
    ((radii_pos hp).mono fun _ hr => tet_bound hp hr ht hi h₀)
  rw [div_le_iff₀ (pow_pos (Jpos hp) _)]
  rw [integral_const_mul,weight_moment hp h 3] at he
  exact he.trans_eq (by ring)

end Lp.Low
end
