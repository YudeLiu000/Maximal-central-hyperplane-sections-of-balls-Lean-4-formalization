import LowJensen
import LowTetra

/-! Appendix 1887–1894. Drop the denominator after the radial integration. -/
noncomputable section
open MeasureTheory Real Set Filter
namespace Lp.Low
open AllDim
variable {p x y z t M : ℝ} {h i : ℕ}

theorem product_simplex (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z ≤ t) (ht : t ≤ 2) :
    x*y*z ≤ (t/3)^3 ∧ (t/3)^3 < 1 := by
  have hh : 0 ≤ x+y+z := by positivity
  have hv := mul_nonneg (sq_nonneg (x+y-2*z)) (by positivity : 0 ≤ 4*x+4*y+z)
  have hw := mul_nonneg (sq_nonneg (x-y)) hz
  constructor
  · linarith only [hv,hw,pow_le_pow_left₀ hh hs 3]
  exact pow_lt_one₀ (by linarith : 0 ≤ t/3) (by linarith) (by decide)

def simplexThree (p t : ℝ) (h : ℕ) (M : ℝ) (a : ℝ × ℝ × ℝ) :=
  |a.1|^(p-1)*|a.2.1|^(p-1)*|a.2.2|^(p-1)*cut h (t-a.1-a.2.1-a.2.2) /
    (1+(|a.1|^p+|a.2.1|^p+|a.2.2|^p))^M

theorem simplexThree_cont (hp : 2 < p) (t : ℝ) (h : ℕ) (M : ℝ) :
    Continuous (simplexThree p t h M) := by
  have hp' : 0 ≤ p-1 := by linarith
  have hp₀ : 0 ≤ p := by linarith
  unfold simplexThree cut
  apply Continuous.div
  · fun_prop (disch := first | exact hp' | exact Or.inr hp')
  · apply Continuous.rpow_const
    · fun_prop (disch := first | exact hp₀ | exact Or.inr hp₀)
    exact fun _ => Or.inl (by positivity)
  exact fun _ => (Real.rpow_pos_of_pos (by positivity) _).ne'

theorem simplexThree_formula (hp : 2 < p) (t : ℝ) (h : ℕ) (M : ℝ) :
    simplex p t h M 3 0 t = ∫ a, simplexThree p t h M a ∂cube t := by
  have hc := simplexThree_cont hp t h M
  rw [cube,integral_prod _ (cube_int hc t)]
  simp only [simplex]
  apply integral_congr_ae
  filter_upwards [slab_pos t] with x hx
  have hi : Integrable (fun yz : ℝ × ℝ => simplexThree p t h M (x,yz)) (plane t) :=
    plane_int (hc.comp (continuous_const.prodMk continuous_id)) _
  rw [plane,integral_prod _ hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [slab_pos t] with y hy
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [slab_pos t] with z hz
  simp only [simplexThree,abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg hz,zero_add]
  ring

theorem simplexThree_le (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : t ≤ 2)
    (hi : (i:ℝ) ≤ p-1) (hh : h ≠ 0) (hm : 0 ≤ M) :
    simplexThree p t h M (x,y,z) ≤ tmon i h t (x,y,z) := by
  simp only [simplexThree,tmon,abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg hz]
  rcases le_total (x+y+z) t with hs|hs
  · apply le_trans (div_le_self (by unfold cut; positivity) (Real.one_le_rpow
      (by exact le_add_of_nonneg_right (by positivity)) hm))
    apply mul_le_mul_of_nonneg_right _ (by unfold cut; positivity)
    have hprod := product_simplex hx hy hz hs ht
    rw [← Real.mul_rpow hx hy,← Real.mul_rpow (by positivity) hz,← mul_pow,← mul_pow,
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' (by positivity) (hprod.1.trans hprod.2.le)
      (by positivity) hi
  rw [cut,max_eq_right (by linarith),zero_pow hh,mul_zero,zero_div,mul_zero]

theorem simplex_dirichlet (hp : 2 < p) (ht : t ∈ Icc (0:ℝ) 2)
    (hi : (i:ℝ) ≤ p-1) (hh : h ≠ 0) (hm : 0 ≤ M) :
    simplex p t h M 3 0 t ≤ tetCoeff i i i h * t^(i+(i+(i+h+1)+1)+1) := by
  rw [simplexThree_formula hp,← tmon_val ht.1 i hh]
  apply integral_mono_ae (cube_int (simplexThree_cont hp _ _ _) _) (tmon_int _ _ _)
  filter_upwards [cube_pos t] with a ha
  exact simplexThree_le ha.1 ha.2.1 ha.2.2 ht.2 hi hh hm

theorem tetra_moment (hp : 2 < p) {n j : ℕ} (hj : 1 ≤ j)
    (hj' : j ≤ 2) (hn : n-j = 3) (hh : n-1 = h) (hi : (i:ℝ) ≤ p-1) :
    L p n j ≤ m p h * pref p h 3 *
      (tetCoeff i i i h * (j:ℝ)^(i+(i+(i+h+1)+1)+1)) := by
  have h₁ := (L_ratio (n:=n) (j:=j) hp hj (by omega)).1
  unfold ratioBound at h₁
  dsimp only at h₁
  rw [hh,hn,← pref_product] at h₁
  have hm₀ := m_pos hp h
  have hp₀ : 0 < p := by linarith
  have ht : (j:ℝ) ∈ Icc (0:ℝ) 2 := ⟨by positivity,by exact_mod_cast hj'⟩
  have h₂ := simplex_dirichlet hp ht hi (by omega : h ≠ 0)
    (by positivity : 0 ≤ 1+(h:ℝ)/p+(↑(3:ℕ):ℝ))
  have hpref : 0 ≤ pref p h 3 := by norm_num [pref]; positivity
  have h₃ := (div_le_iff₀ hm₀).mp (h₁.trans (mul_le_mul_of_nonneg_left h₂ hpref))
  rwa [mul_comm _ (m p h),← mul_assoc] at h₃

theorem tetra_bound (hp : 2 < p) (hp' : p ≤ 10) {n j : ℕ} (hj : 1 ≤ j)
    (hj' : j ≤ 2) (hn : n-j = 3) (hh : n-1 = h) (hi : (i:ℝ) ≤ p-1)
    (hm : m p h < 6/5) :
    L p n j ≤ 6/5 * pref 10 h 3 * (tetCoeff i i i h * (j:ℝ)^(i+(i+(i+h+1)+1)+1)) := by
  have hp₀ : 0 < p := by linarith
  have hpref : 0 ≤ pref p h 3 := by norm_num [pref]; positivity
  have hpref' : pref p h 3 ≤ pref 10 h 3 := by
    norm_num [pref]
    apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hc : 0 ≤ tetCoeff i i i h * (j:ℝ)^(i+(i+(i+h+1)+1)+1) := by
    unfold tetCoeff triCoeff coeff; positivity
  refine (tetra_moment hp hj hj' hn hh hi).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul hm.le hpref' hpref (by norm_num)) hc

theorem tetra_factorial (hp : 2 < p) {n j : ℕ} (hj : 1 ≤ j)
    (hj' : j ≤ 2) (hn : n-j = 3) (hh : n-1 = h) (hi : 2*(h:ℝ) ≤ p-1) :
    L p n j ≤ m p h * ((h+p)*(h+2*p)*(h+3*p)) *
      ((j:ℝ)^(7*h+3) * h.factorial * ((2*h).factorial:ℝ)^3 / (7*h+3).factorial) := by
  refine (tetra_moment hp hj hj' hn hh (i:=2*h) (by simpa using hi)).trans_eq ?_
  unfold tetCoeff triCoeff coeff
  rw [show 2*h+(2*h+(2*h+h+1)+1)+1 = 7*h+3 by omega]
  norm_num [pref]
  field_simp
  ring_nf
  simp

theorem tetra_factorial_lt (hp : 2 < p) (hp' : p < 10) {n j : ℕ} (hj : 1 ≤ j)
    (hj' : j ≤ 2) (hn : n-j = 3) (hh : n-1 = h) (hi : 2*(h:ℝ) ≤ p-1)
    (hm : m p h < 6/5) :
    L p n j ≤ 6/5 * (((h:ℝ)+10)*(h+2*10)*(h+3*10)) *
      ((j:ℝ)^(7*h+3) * h.factorial * ((2*h).factorial:ℝ)^3 / (7*h+3).factorial) := by
  refine (tetra_factorial hp hj hj' hn hh hi).trans ?_
  have hp₀ : 0 < p := by linarith
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul hm.le _ (by positivity) (by norm_num)
  apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

set_option maxHeartbeats 1200000 in
theorem L4_dirichlet (hm : m (15/2) 3 < 6/5) :
    L (15/2) 4 1 < 1/100000 := by
  refine (tetra_factorial_lt (by norm_num : (2:ℝ) < 15/2) (by norm_num) (h:=3) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) hm).trans_lt ?_
  norm_num [Nat.factorial]

set_option maxHeartbeats 1200000 in
theorem L5_dirichlet (hm : m (9048/1000) 4 < 6/5) :
    L (9048/1000) 5 2 < 1/100000 := by
  refine (tetra_factorial_lt (by norm_num : (2:ℝ) < 9048/1000) (by norm_num) (h:=4) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) hm).trans_lt ?_
  norm_num [Nat.factorial]

end Lp.Low
end
#print axioms Lp.Low.L4_dirichlet
#print axioms Lp.Low.L5_dirichlet
