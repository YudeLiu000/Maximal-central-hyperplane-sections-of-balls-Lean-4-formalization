import LowBeta
import LowFormulas

/-! Dividing each negative radius by the first positive radius.
All integrals after this substitution have compact support. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Low
variable {p r t : ℝ} {i h : ℕ}

def kernel (p r x : ℝ) := x^(p-1) * exp (-(r^p*x^p))

theorem kernel_cont (hp : 2 < p) (r : ℝ) : Continuous (kernel p r) := by
  unfold kernel
  have hp₁ := continuous_rpow_const (by linarith : 0 ≤ p-1)
  have hp₂ := continuous_rpow_const (by linarith : 0 ≤ p)
  exact hp₁.mul (continuous_const.mul hp₂).neg.rexp

theorem kernel_nonneg (p r : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ kernel p r x := by
  unfold kernel; positivity

theorem kernel_le (p : ℝ) (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    kernel p r x ≤ x^(p-1) := by
  unfold kernel
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity)))

-- E = t x^p. The r-dimensional Jacobian is the product of these
-- coordinate derivatives (t is held fixed at the first exponential).
theorem ratio_deriv (p t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z : ℝ => t*z^p) (p*t*x^(p-1)) x := by
  convert (Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx.ne')).const_mul t using 1
  ring

theorem ratio_jacobian (p t : ℝ) {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    (∏ i, deriv (fun z : ℝ => t*z^p) (x i)) = (p*t)^n * ∏ i, (x i)^(p-1) := by
  simp_rw [fun i => (ratio_deriv p t (hx i)).deriv,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]

theorem ratio_sub (hp : 2 < p) (ht : 0 < t) (g : ℝ → ℝ) :
    (∫ e, g e ∂exponential) = ∫ x in Ioi (0:ℝ),
      deriv (fun z : ℝ => t*z^p) x * (exp (-(t*x^p)) * g (t*x^p)) := by
  have hp₀ : 0 < p := by linarith
  have hd : (∫ e, g e ∂exponential) =
      ∫ u in Ioi (0:ℝ), t*(exp (-(t*u)) * g (t*u)) := by
    let f := fun u : ℝ => exp (-u) * g u
    rw [exp_integral,integral_const_mul]
    change (∫ u in Ioi (0:ℝ), f u) = t * ∫ u in Ioi (0:ℝ), f (t*u)
    rw [integral_comp_mul_left_Ioi f 0 ht,mul_zero,smul_eq_mul,mul_inv_cancel_left₀ ht.ne']
  rw [hd,← integral_comp_rpow_Ioi_of_pos hp₀]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [smul_eq_mul,(ratio_deriv p t hx).deriv]
  ring

theorem scale_sub (hp : 2 < p) (hr : 0 < r) (_ht : 0 ≤ t) (g : ℝ → ℝ)
    (hz : ∀ x, t ≤ x → g (r*x) = 0) :
    (∫ x, g x ∂radii p) = p*r^p * (∫ x, kernel p r x * g (r*x) ∂slab t) := by
  have hp₀ : 0 < p := by linarith
  rw [exponential_radii hp,ratio_sub hp (by positivity : 0 < r^p)]
  have he : (∫ x, kernel p r x * g (r*x) ∂slab t) =
      ∫ x in Ioi (0:ℝ), kernel p r x * g (r*x) := by
    rw [slab,integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with x
    rcases le_total x t with h|h
    · simp [indicator,h]
    simp [indicator,hz _ h]
  rw [he]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  have hd := (ratio_deriv p (r^p) hx').deriv
  have he : (r^p*x^p)^(1/p) = r*x := by
    rw [← Real.mul_rpow hr.le hx'.le,← Real.rpow_mul (mul_pos hr hx').le,
      mul_one_div_cancel hp₀.ne',Real.rpow_one]
  rw [hd,he,kernel]
  ring

theorem scale_neg (hp : 2 < p) (hr : 0 < r) (ht : 0 ≤ t) (hh : h ≠ 0)
    {u : ℝ} (hu : u ≤ t) (i : ℕ) :
    signed p 0 (i+1) (cut h) (r*u) =
      p*r^p * ∫ x, kernel p r x * signed p 0 i (cut h) (r*(u-x)) ∂slab t := by
  have he : signed p 0 (i+1) (cut h) = move p (-1) (signed p 0 i (cut h)) := by
    simp [signed,Function.iterate_succ_apply']
  rw [he,move,scale_sub hp hr ht]
  · simp_rw [show ∀ x, r*u+ -1*(r*x) = r*(u-x) by intro x; ring]
  intro x hx
  exact negative_zero hp hh i _ (by nlinarith)

theorem cut_scale (hr : 0 < r) (h : ℕ) (u : ℝ) :
    signed p 0 0 (cut h) (r*u) = r^h * cut h u := by
  change cut h (r*u) = _
  rw [cut,cut,← mul_pow,mul_max_of_nonneg _ _ hr.le,mul_zero]

def tri (p r t : ℝ) (h : ℕ) (x : ℝ × ℝ) :=
  kernel p r x.1 * kernel p r x.2 * cut h (t-x.1-x.2)
def tet (p r t : ℝ) (h : ℕ) (x : ℝ × ℝ × ℝ) :=
  kernel p r x.1 * kernel p r x.2.1 * kernel p r x.2.2 * cut h (t-x.1-x.2.1-x.2.2)

theorem tri_cont (hp : 2 < p) (r t : ℝ) (h : ℕ) : Continuous (tri p r t h) := by
  have := kernel_cont hp r
  unfold tri cut; fun_prop

theorem tet_cont (hp : 2 < p) (r t : ℝ) (h : ℕ) : Continuous (tet p r t h) := by
  have := kernel_cont hp r
  unfold tet cut; fun_prop

theorem scale_two (hp : 2 < p) (hr : 0 < r) (ht : 0 ≤ t) (hh : h ≠ 0) :
    signed p 0 2 (cut h) (r*t) =
      (p*r^p)^2 * r^h * ∫ x, tri p r t h x ∂plane t := by
  have hi := plane_int (tri_cont hp r t h) t
  rw [scale_neg hp hr ht hh le_rfl 1,plane,integral_prod _ hi,
    ← integral_const_mul ((p*r^p)^2*r^h),← integral_const_mul (p*r^p)]
  apply integral_congr_ae
  filter_upwards [slab_pos t] with x hx
  rw [scale_neg hp hr ht hh (show t-x ≤ t by linarith) 0]
  simp_rw [cut_scale hr]
  simp only [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold tri
  ring

theorem scale_three (hp : 2 < p) (hr : 0 < r) (ht : 0 ≤ t) (hh : h ≠ 0) :
    signed p 0 3 (cut h) (r*t) =
      (p*r^p)^3 * r^h * ∫ x, tet p r t h x ∂cube t := by
  have hi := cube_int (tet_cont hp r t h) t
  rw [scale_neg hp hr ht hh le_rfl 2,cube,integral_prod _ hi,
    ← integral_const_mul ((p*r^p)^3*r^h),← integral_const_mul (p*r^p)]
  apply integral_congr_ae
  rw [cube] at hi
  filter_upwards [slab_pos t,hi.prod_right_ae] with x hx hx'
  rw [scale_neg hp hr ht hh (show t-x ≤ t by linarith) 1,
    plane,integral_prod _ hx']
  simp only [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [slab_pos t] with y hy
  rw [scale_neg hp hr ht hh (show t-x-y ≤ t by linarith) 0]
  simp_rw [cut_scale hr]
  simp only [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold tet
  ring

end Lp.Low
end
