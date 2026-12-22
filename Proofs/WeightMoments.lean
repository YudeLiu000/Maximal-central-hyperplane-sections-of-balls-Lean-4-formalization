import StandardDensity
import CurvModel

/-! Apply dominated differentiation to the unscaled moments. All
majorants here are independent of the exponent in a neighborhood. -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Diagonal
open Curv LogDerivative
variable {q x : ℝ} {j : ℕ}

def moment (j : ℕ) (q x : ℝ) := x^j * Real.exp (-(x^(1/q)))
def momentD (j : ℕ) (q x : ℝ) :=
  moment j q x * (x^(1/q) * Real.log (x^(1/q))) / q

theorem moment_int (hq : 0 < q) (j : ℕ) : Integrable (moment j q) posVol := by
  rw [show moment j q = wt (1/q) 1 (j:ℝ) by funext x; simp [moment,wt]]
  exact wt_int
    (one_div_pos.mpr hq) (show (0:ℝ) < 1 by norm_num) (show -1 < (j:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) j])

theorem moment_value (hq : 0 < q) (j : ℕ) :
    (∫ x, moment j q x ∂posVol) = q * Gamma (((j:ℝ)+1)*q) := by
  simpa [moment,wt,Real.rpow_natCast,div_eq_mul_inv] using wt_integral
    (one_div_pos.mpr hq) (show (0:ℝ) < 1 by norm_num) (show -1 < (j:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) j])

theorem momentD_at (hq : 0 < q) (hx : 0 < x) (j : ℕ) :
    HasDerivAt (fun r => moment j r x) (momentD j q x) q := by
  have hd := ((((hasDerivAt_const q (1:ℝ)).div (hasDerivAt_id' q) hq.ne').const_mul
    (Real.log x)).exp.neg.exp).const_mul (x^j)
  simp only [Pi.div_apply,Pi.neg_apply] at hd
  unfold momentD moment
  simp only [Real.rpow_def_of_pos hx,Real.log_exp]
  convert hd using 1
  field_simp
  ring

theorem mul_log_est {t : ℝ} (ht : 0 < t) : |t*Real.log t| ≤ 1+t^2 := by
  have hu := Real.log_le_sub_one_of_pos ht
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at hl
  have he := mul_le_mul_of_nonneg_left hl ht.le
  rw [mul_sub,mul_inv_cancel₀ ht.ne'] at he
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem uniform_log_est {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) * |t * Real.log t| ≤ 17 * Real.exp (-(t/2)) := by
  have hquad : 1+t^2 ≤ 17 * Real.exp (t/2) := by
    rw [show t/2 = t/4+t/4 by ring, Real.exp_add]
    nlinarith [Real.add_one_le_exp (t/4), Real.exp_pos (t/4),
      sq_nonneg (Real.exp (t/4) - (t/4+1))]
  refine (mul_le_mul_of_nonneg_left ((mul_log_est ht).trans hquad) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,show -t+t/2 = -(t/2) by ring]

def major (j : ℕ) (b x : ℝ) :=
  (17 * Real.exp (1/2) / b) * wt 1 (1/2) (j:ℝ) x

theorem major_int (b : ℝ) (j : ℕ) : Integrable (major j b) posVol :=
  (wt_int zero_lt_one (by norm_num : (0:ℝ) < 1/2)
    (by linarith [Nat.cast_nonneg (α := ℝ) j] : -1 < (j:ℝ))).const_mul _

theorem major_bound {b : ℝ} (hb : 0 < b) (hq : q ∈ Ioo b (1/2)) (hx : 0 < x) (j : ℕ) :
    ‖momentD j q x‖ ≤ major j b x := by
  have h₀ := hb.trans hq.1
  let t := x^(1/q)
  have ht : 0 < t := Real.rpow_pos_of_pos hx _
  have hl : x - 1 ≤ t := by
    rcases le_total x 1 with h|h
    · linarith
    have he := Real.rpow_le_rpow_of_exponent_le h
      (show 1 ≤ 1/q from (one_le_div h₀).mpr (by linarith [hq.2]))
    rw [Real.rpow_one] at he
    exact (sub_le_self _ zero_le_one).trans he
  have he : Real.exp (-(t/2)) ≤ Real.exp (1/2) * Real.exp (-(1/2)*x) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  unfold momentD moment major wt
  rw [Real.norm_eq_abs,abs_div,abs_of_pos h₀,abs_mul,abs_of_pos (by positivity :
    0 < x^j * Real.exp (-(x^(1/q)))),Real.rpow_one, Real.rpow_natCast, mul_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (uniform_log_est ht)
    (pow_nonneg hx.le j)) h₀.le).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 17)) (pow_nonneg hx.le j)) h₀.le).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) hb hq.1.le).trans_eq ?_
  ring

theorem moment_diff (hq : q ∈ Ioo (0:ℝ) (1/2)) (j : ℕ) :
    Integrable (momentD j q) posVol ∧
      HasDerivAt (fun r => ∫ x, moment j r x ∂posVol) (∫ x, momentD j q x ∂posVol) q := by
  have hb : 0 < q/2 := half_pos hq.1
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp
    (Ioo_mem_nhds (half_lt_self hq.1) hq.2)
  have hpos : ∀ᵐ x ∂posVol, 0 < x := ae_restrict_mem measurableSet_Ioi
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := moment j) (F' := momentD j)
    (bound := major j (q/2)) hε _ (moment_int hq.1 j) _ _ (major_int _ _) _
  · exact Eventually.of_forall fun r => by
      apply Measurable.aestronglyMeasurable
      unfold moment
      fun_prop
  · apply Measurable.aestronglyMeasurable
    unfold momentD moment
    fun_prop
  · filter_upwards [hpos] with x hx
    exact fun _ hr => major_bound hb (hε' hr) hx j
  · filter_upwards [hpos] with x hx
    exact fun _ hr => momentD_at (hb.trans (hε' hr).1) hx j

end Lp.Diagonal
end
