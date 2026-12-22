import MaximalSections

/-!
## Parameter differentiation of the exponential kernel on a linear slice

L is any ℝ-linear isometric embedding, not necessarily the inclusion of
a coordinate plane. Use the same Gaussian majorant locally in q = 1/p.
-/
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Lp.Density

variable {n m : ℕ} (L : E n →ₗᵢ[ℝ] E m)

/-- The power sum on the slice. -/
def A (q : ℝ) (x : E n) := ∑ i, |L x i| ^ (1/q)

/-- The logarithmically weighted power sum. -/
def D (q : ℝ) (x : E n) := ∑ i, |L x i| ^ (1/q) * log |L x i|

def K (q : ℝ) (x : E n) := exp (-A L q x)
def K₁ (q : ℝ) (x : E n) := D L q x / q^2 * K L q x

theorem A_nonneg (q : ℝ) (x : E n) : 0 ≤ A L q x :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

theorem A_smul (q : ℝ) (r : ℝ) (hr : 0 < r) (x : E n) :
    A L q (r • x) = r ^ (1/q) * A L q x := by
  rw [A, A, map_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change |r * L x i| ^ (1/q) = _
  rw [abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _)]

theorem coord_meas (i : Fin m) : Measurable (fun x => |L x i|) :=
  ((EuclideanSpace.proj i).continuous.comp L.continuous).abs.measurable

theorem A_meas (q : ℝ) : Measurable (A L q) := by
  unfold A
  exact Finset.measurable_fun_sum _ fun i _ => (coord_meas L i).pow_const _

theorem D_meas (q : ℝ) : Measurable (D L q) := by
  unfold D
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((coord_meas L i).pow_const _).mul (coord_meas L i).log

theorem K_meas (q : ℝ) : AEStronglyMeasurable (K L q) volume :=
  (A_meas L q).neg.exp.aestronglyMeasurable

theorem K₁_meas (q : ℝ) : AEStronglyMeasurable (K₁ L q) volume :=
  (((D_meas L q).div measurable_const).mul (A_meas L q).neg.exp).aestronglyMeasurable

theorem coord_deriv (x : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun t => |x| ^ (1/t)) (-(|x| ^ (1/q) * log |x|) / q^2) q := by
  by_cases hx : x = 0
  · subst x
    simp only [abs_zero, Real.log_zero, mul_zero, neg_zero, zero_div]
    apply (hasDerivAt_const q (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hq] with t ht
    exact Real.zero_rpow (by positivity : 1/t ≠ 0)
  simp only [one_div]
  convert (hasDerivAt_const q |x|).rpow ((hasDerivAt_id' q).inv hq.ne')
    (abs_pos.mpr hx) using 1
  simp only [Pi.inv_apply]
  ring

theorem K_deriv {q : ℝ} (hq : 0 < q) (x : E n) :
    HasDerivAt (fun s => K L s x) (K₁ L q x) q := by
  have hA : HasDerivAt (fun s => A L s x) (-D L q x / q^2) q := by
    rw [D, ← Finset.sum_neg_distrib, Finset.sum_div]
    exact HasDerivAt.fun_sum (A := fun i s => |L x i| ^ (1/s))
      fun i _ => coord_deriv (L x i) hq
  convert hA.neg.exp using 1
  unfold K₁ K
  simp only [Pi.neg_apply]
  ring

theorem log_power_bound (x : ℝ) {p : ℝ} (hp : 2 < p) :
    abs (|x| ^ p * log |x|) ≤ 1 + (|x| ^ p)^2 := by
  by_cases hx : x = 0
  · simp [hx]
    positivity
  have hx' := abs_pos.mpr hx
  have hx₀ := Real.rpow_pos_of_pos hx' p
  rw [abs_mul, abs_of_pos hx₀]
  rcases le_total 1 |x| with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    have hl : log |x| ≤ |x| ^ p := by
      have he := Real.rpow_le_rpow_of_exponent_le h (show (1:ℝ) ≤ p by linarith)
      rw [Real.rpow_one] at he
      linarith [Real.log_le_sub_one_of_pos hx']
    nlinarith [mul_le_mul_of_nonneg_left hl hx₀.le]
  · rw [abs_of_nonpos (Real.log_nonpos hx'.le h), ← Real.log_inv]
    have hl : log |x|⁻¹ ≤ |x|⁻¹ := by linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hx')]
    have he := Real.rpow_le_rpow_of_exponent_ge hx' h (show (1:ℝ) ≤ p by linarith)
    rw [Real.rpow_one] at he
    have hb := mul_le_mul_of_nonneg_right he (inv_pos.mpr hx').le
    rw [mul_inv_cancel₀ hx'.ne'] at hb
    nlinarith [mul_le_mul_of_nonneg_left hl hx₀.le, sq_nonneg (|x| ^ p)]

theorem norm_bound {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : E n) :
    ‖x‖^2 ≤ (m:ℝ) + A L q x := by
  have h₁ : ∑ _ : Fin m, (1:ℝ) = (m:ℝ) := by simp
  rw [← L.norm_map x, Lp.norm_sq, ← h₁, A, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← sq_abs]
  rcases le_total 1 |L x i| with h | h
  · have he := Real.rpow_le_rpow_of_exponent_le h (q_domain hq).le
    rw [Real.rpow_two] at he
    linarith
  · have he := Real.rpow_nonneg (abs_nonneg (L x i)) (1/q)
    nlinarith [abs_nonneg (L x i)]

theorem D_bound {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : E n) :
    |D L q x| ≤ (m:ℝ) * (1 + (A L q x)^2) := by
  calc
    _ ≤ ∑ i, abs (|L x i| ^ (1/q) * log |L x i|) := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, (1 + (A L q x)^2) := by
      apply Finset.sum_le_sum
      intro i hi
      refine (log_power_bound _ (q_domain hq)).trans ?_
      have hn : ∀ j ∈ Finset.univ, 0 ≤ |L x j| ^ (1/q) :=
        fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
      exact add_le_add_left (pow_le_pow_left₀ (hn _ hi) (Finset.single_le_sum hn hi) 2) _
    _ = _ := by simp [mul_add]

theorem quadratic_bound {t : ℝ} (h : 0 ≤ t) : 1 + t^2 ≤ 17 * exp (t/2) := by
  rw [show t/2 = t/4+t/4 by ring, Real.exp_add]
  nlinarith [Real.add_one_le_exp (t/4), Real.exp_pos (t/4),
    sq_nonneg (exp (t/4) - (t/4+1))]

theorem decay_bound {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : E n) :
    exp (A L q x / 2) * K L q x ≤ exp ((m:ℝ)/2) * exp (-(‖x‖^2 / 2)) := by
  rw [K, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith [norm_bound L hq x]

theorem K_bound {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : E n) :
    ‖K L q x‖ ≤ exp ((m:ℝ)/2) * exp (-(‖x‖^2 / 2)) := by
  have hk : 0 < K L q x := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_of_pos hk]
  apply le_trans _ (decay_bound L hq x)
  exact le_mul_of_one_le_left hk.le (Real.one_le_exp (by linarith [A_nonneg L q x]))

theorem K₁_bound {b q : ℝ} (hb : 0 < b) (hq : q ∈ Ioo b (1/2)) (x : E n) :
    ‖K₁ L q x‖ ≤ ((m:ℝ)*17 / b^2 * exp ((m:ℝ)/2)) * exp (-(‖x‖^2 / 2)) := by
  have hq' : q ∈ Ioo (0:ℝ) (1/2) := ⟨hb.trans hq.1, hq.2⟩
  have hk : 0 < K L q x := Real.exp_pos _
  rw [K₁, Real.norm_eq_abs, abs_mul, abs_of_pos hk, abs_div, abs_of_nonneg (sq_nonneg q)]
  calc
    _ ≤ (m:ℝ) * (17 * exp (A L q x / 2)) / b^2 * K L q x := by
      refine mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) ?_
        (by positivity) (pow_le_pow_left₀ hb.le hq.1.le 2)) hk.le
      exact (D_bound L hq' x).trans (mul_le_mul_of_nonneg_left
        (quadratic_bound (A_nonneg L q x)) (by positivity))
    _ = (m:ℝ)*17 / b^2 * (exp (A L q x / 2) * K L q x) := by ring
    _ ≤ _ := by
      rw [mul_assoc ((m:ℝ)*17 / b^2)]
      exact mul_le_mul_of_nonneg_left (decay_bound L hq' x) (by positivity)

end Lp.Density
end
