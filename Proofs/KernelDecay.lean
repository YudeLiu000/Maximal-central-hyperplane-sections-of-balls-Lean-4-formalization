import OffsetKernel

/-! Quantitative decay of the physical second derivative along every
fixed-product ray, uniformly over the independent remainder. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
variable {p a b : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]

theorem d_mass (hp : 2 < p) (ha : 0 < a) : (∫ x, ‖d p a x‖) = 2 * (c p / a) := by
  have hp₀ : 0 < p := by linarith
  simp_rw [Real.norm_eq_abs, d_abs hp ha]
  rw [integral_comp_abs, f_tail hp ha]
  simp [f, Real.zero_rpow hp₀.ne']

theorem K_bound (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) :
    ‖K p ν a b‖ ≤ 2 * (c p / b) * (c p / a^2 * p) := by
  rw [K_swap ν hp ha hb]
  unfold K
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← d_mass hp hb, ← integral_mul_const]
  have hi := (d_int hp hb).norm.mul_const (c p / a^2 * p)
  have hm := ((d_cont hp b).mul (offset_cont ν (d_cont hp a) (d_norm hp a))).norm
  have h (x : ℝ) : ‖d p b x * offset ν (d p a) x‖ ≤ ‖d p b x‖ * (c p / a^2 * p) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (offset_bound ν (d_norm hp a) x) (norm_nonneg _)
  apply integral_mono _ hi h
  exact hi.mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [norm_norm]; exact h x)

theorem K_decay (hp : 2 < p) {r : ℝ} (hr : 0 < r) :
    Tendsto (PairKernel.ray (K p ν) r) atTop (𝓝 0) := by
  have ht : Tendsto (fun a : ℝ => (2 * c p ^ 2 * p / r) / a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ ht
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  refine (K_bound ν hp ha (div_pos hr ha)).trans (le_of_eq ?_)
  field_simp

end Lp.Layers
end
#print axioms Lp.Layers.K_decay
