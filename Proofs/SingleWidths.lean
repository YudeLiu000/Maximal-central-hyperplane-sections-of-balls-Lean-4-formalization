import SignedKernel
import GaussianShape

/-! Shrinking an independent Gaussian to the origin. The proof only
uses a finite remainder law. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
open Width
variable (ν : Measure ℝ) [IsProbabilityMeasure ν] {p a b M t r : ℝ} {F : ℝ → ℝ}

theorem line_rev {g h : ℝ → ℝ} (hg : Integrable g) (hgm : Measurable g)
    (hm : Measurable h) (hb : ∀ x, ‖h x‖ ≤ M) (z : ℝ) :
    Integrable (fun q : ℝ × ℝ => g q.1 * h (z-q.1+q.2)) (volume.prod ν) := by
  have ht : Measurable (fun q : ℝ × ℝ => g q.1 * h (z-q.1+q.2)) := by fun_prop
  apply (hg.norm.mul_prod (integrable_const M)).mono' ht.aestronglyMeasurable
  filter_upwards with q
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

theorem signed_move (hp : 2 < p) (ha : 0 < a) (hi : Integrable F)
    (hm : Measurable F) (hb : ∀ x, ‖F x‖ ≤ M) (z : ℝ) :
    signed p a (offset ν F) z = ∫ y, F y * offset ν (d p a) (z-y) := by
  have h₁ := line_rev ν (d_int hp ha) (d_cont hp a).measurable hm hb z
  have h₂ := line_rev ν hi hm (d_cont hp a).measurable (d_norm hp a) z
  unfold signed offset
  simp_rw [← integral_const_mul]
  rw [← integral_prod _ h₁, ← integral_prod _ h₂, integral_prod_symm _ h₁,
    integral_prod_symm _ h₂]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_sub_left_eq_self (fun w => d p a w * F (z-w+y)) volume (z+y)]
  apply integral_congr_ae
  filter_upwards with w
  rw [show z-(z+y-w)+y = w by ring,show z+y-w = z-w+y by ring,mul_comm]

def smoothed (p a : ℝ) (ν : Measure ℝ) (t z : ℝ) :=
  ∫ u, bell u * offset ν (d p a) (z-t*u)

theorem signed_mollifier (hp : 2 < p) (ha : 0 < a) (ht : 0 < t) (z : ℝ) :
    signed p a (offset ν (mollifier t)) z = smoothed p a ν t z := by
  have hi : Integrable (mollifier t) := by
    simpa only [mollifier,div_eq_mul_inv] using
      (bell_int.comp_mul_right' (inv_ne_zero ht.ne')).div_const t
  have hb (x : ℝ) : ‖mollifier t x‖ ≤ 1 / √Real.pi / t := by
    rw [mollifier,Real.norm_of_nonneg (div_pos (bell_pos _) ht).le,bell]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x/t)]))
        (by positivity)) ht.le
  rw [signed_move ν hp ha hi (by unfold mollifier bell; fun_prop) hb]
  have he (u : ℝ) : bell u * offset ν (d p a) (z-t*u) =
      t * (mollifier t (t*u) * offset ν (d p a) (z-t*u)) := by
    rw [mollifier,mul_div_cancel_left₀ u ht.ne']
    field_simp
  unfold smoothed
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun y => mollifier t y * offset ν (d p a) (z-y)) t, abs_of_pos (inv_pos.mpr ht),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht.ne',one_mul]

theorem smoothed_bound (hp : 2 < p) (a t z : ℝ) :
    ‖smoothed p a ν t z‖ ≤ c p / a^2 * p := by
  refine (norm_integral_le_of_norm_le (bell_int.mul_const (c p / a^2 * p))
    (Eventually.of_forall fun u => ?_)).trans_eq ?_
  · rw [norm_mul,Real.norm_of_nonneg (bell_pos _).le]
    exact mul_le_mul_of_nonneg_left (offset_bound ν (d_norm hp a) _) (bell_pos _).le
  rw [integral_mul_const,bell_total,one_mul]

omit [IsProbabilityMeasure ν] in
theorem smoothed_zero (p a z : ℝ) : smoothed p a ν 0 z = offset ν (d p a) z := by
  simp [smoothed,integral_mul_const,bell_total]

theorem smoothed_cont (hp : 2 < p) (a : ℝ) :
    Continuous (fun q : ℝ × ℝ => smoothed p a ν q.1 q.2) := by
  have hc := offset_cont ν (d_cont hp a) (d_norm hp a)
  have hbell : Continuous bell := by unfold bell; fun_prop
  unfold smoothed
  apply continuous_of_dominated (bound := fun u => bell u * (c p / a^2 * p))
  · intro q
    exact (hbell.mul (hc.comp (continuous_const.sub
      (continuous_const.mul continuous_id)))).aestronglyMeasurable
  · intro q
    filter_upwards with u
    rw [norm_mul,Real.norm_of_nonneg (bell_pos _).le]
    exact mul_le_mul_of_nonneg_left (offset_bound ν (d_norm hp a) _) (bell_pos _).le
  · exact bell_int.mul_const _
  filter_upwards with u
  exact continuous_const.mul (hc.comp (continuous_snd.sub (continuous_fst.mul continuous_const)))

theorem mollified_cont (hp : 2 < p) (a : ℝ) (hb : 0 < b) :
    Continuous (fun t => ∫ z, d p b z * smoothed p a ν t z) := by
  have hc := smoothed_cont ν hp a
  apply continuous_of_dominated (bound := fun z => ‖d p b z‖ * (c p / a^2 * p))
  · intro t
    exact ((d_cont hp b).mul (hc.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · intro t
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (smoothed_bound ν hp a t z) (norm_nonneg _)
  · exact (d_int hp hb).norm.mul_const _
  filter_upwards with z
  exact continuous_const.mul (hc.comp (continuous_id.prodMk continuous_const))

theorem K_limit (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ => inserted p ν (mollifier (1/((n:ℝ)+1))) a b) atTop (𝓝 (K p ν a b)) := by
  have h₀ : (∫ z, d p b z * smoothed p a ν 0 z) = K p ν a b := by
    simp_rw [smoothed_zero]
    exact K_swap ν hp hb ha
  rw [← h₀]
  apply (((mollified_cont ν hp a hb).tendsto 0).comp
    tendsto_one_div_add_atTop_nhds_zero_nat).congr'
  filter_upwards with n
  unfold inserted
  simp only [Function.comp_apply,signed_mollifier ν hp ha (by positivity : 0 < 1/((n:ℝ)+1))]

theorem singles_generated (hp : 2 < p) (hr : 0 < r) {m : ℕ} {v : Fin m → ℝ} {c₀ : ℝ}
    (hv : ∀ i, 0 < v i ∧ v i ≤ c₀) :
    Generated p c₀ r (PairKernel.ray (K p (remainder p v)) r) := by
  letI := remainder_prob hp v
  refine .limit (fs := fun n => PairKernel.ray
    (inserted p (remainder p v) (mollifier (1/((n:ℝ)+1)))) r) ?_ ?_
  · intro n
    dsimp only
    rw [gaussian_shape (by positivity : 0 < 1/((n:ℝ)+1))]
    exact inserted_generated hp hr hv (by positivity) (by positivity) (le_refl 2) even_two
  intro x hx
  exact K_limit _ hp hx (div_pos hr hx)

end Lp.Layers
end
#print axioms Lp.Layers.singles_generated
