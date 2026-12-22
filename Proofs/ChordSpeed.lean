import ChordStrict

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}


/-! Endpoint derivatives of the inverse and the square of the norm. -/

theorem speed_zero (hq : q ∈ Ioo (0:ℝ) (1/2)) : speed q 0 = 2 := by
  rw [speed,invLobe_zero hq,hazard,profileSlope_zero hq,profile_zero hq.1]
  norm_num

theorem curvature_zero (hq : q ∈ Ioo (0:ℝ) (1/2)) : curvature q 0 = theta q := by
  have h := profileSlope_zero hq
  rw [profileSlope] at h
  simp only [mul_zero,profile_zero hq.1] at h
  rw [curvature,speed_zero hq,invLobe_zero hq,slopeRate,profileSlope_zero hq,slopeMean]
  simp only [slopeTerm,mul_zero,profileSlope_zero hq]
  rw [integral_mul_const,mix_second hq]
  linarith only [h,congrArg (fun x => theta q * x) h]

theorem speed_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    speed q t ≤ 2 := by
  rw [← speed_zero hq,← phi_sq hq,← phi_sq hq]
  exact pow_le_pow_left₀ (phiLobe_pos hq _).le ((phiLobe_anti hq).antitoneOn
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht.le) _

theorem speed_mvt (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    ∃ u ∈ Ioo (0:ℝ) t, -curvature q u * speed q u = (speed q t-2)/t := by
  simpa only [speed_zero hq,sub_zero] using exists_hasDerivAt_eq_slope (speed q)
    (fun u => -curvature q u * speed q u) ht (speed_cont hq).continuousOn
    (fun _ hu => speed_deriv hq hu.1)

theorem speed_slope_le (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    ‖(speed q t - 2) / t‖ ≤ 2 := by
  obtain ⟨u,hu,he⟩ := speed_mvt hq ht
  rw [← he,norm_mul,norm_neg,Real.norm_of_nonneg (curvature_pos hq u).le,
    Real.norm_of_nonneg (speed_pos hq u).le]
  exact (mul_le_of_le_one_left (speed_pos hq _).le (curvature_range hq _).2).trans
    (speed_bound hq hu.1)

theorem speed_slope_tendsto (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Tendsto (fun t => (speed q t - 2)/t) (𝓝[>] 0) (𝓝 (-theta q * 2)) := by
  have hc : Continuous (fun u => -curvature q u * speed q u) :=
    (curvature_cont hq).neg.mul (speed_cont hq)
  have hd : Tendsto (fun u => -curvature q u * speed q u) (𝓝 (0:ℝ))
      (𝓝 (-theta q * 2)) := by
    rw [← curvature_zero hq,← speed_zero hq]
    exact hc.continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd₀,hd'⟩ := Metric.mem_nhds_iff.mp ((Metric.tendsto_nhds.mp hd) ε hε)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds hd₀)] with t ht ht'
  obtain ⟨u,hu,he⟩ := speed_mvt hq (show 0 < t from ht)
  have hu' : u ∈ Metric.ball (0:ℝ) d := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hu.1]
    exact hu.2.trans ht'
  rw [← he]
  exact hd' hu'

def velocityDiff (q y t : ℝ) := (speed q (y*t) - 2) / y

theorem velocity_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (ht : 0 < t) :
    ‖velocityDiff q y t‖ ≤ 2*t := by
  rw [velocityDiff,show (speed q (y*t)-2)/y = (speed q (y*t)-2)/(y*t)*t by field_simp,
    norm_mul,Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_right (speed_slope_le hq (mul_pos hy ht)) ht.le

theorem velocity_limit (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    Tendsto (fun y => velocityDiff q y t) (𝓝[>] 0) (𝓝 (-theta q*2*t)) := by
  have hh : Tendsto (fun y : ℝ => y*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have he : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using he.mul_const t
    filter_upwards [self_mem_nhdsWithin] with y hy using
      mem_Ioi.mpr (mul_pos (show 0 < y from hy) ht)
  apply (((speed_slope_tendsto hq).comp hh).mul_const t).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : 0 < y := hy
  simp only [Function.comp_apply,velocityDiff]
  field_simp

def normSqDiff (q y u : ℝ) := ((lens q y u)^2 - 2*u)/y

theorem velocity_integral (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (hu : 0 < u) :
    (∫ t in Ioo (0:ℝ) u, velocityDiff q y t) = normSqDiff q y u := by
  have h₀ : IntegrableOn (fun _ : ℝ => (2:ℝ)) (Ioo (0:ℝ) u) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  unfold velocityDiff normSqDiff
  simp_rw [← phi_sq hq]
  rw [integral_div,integral_sub (phi_square_int hq y u).integrable h₀.integrable,
    lens_norm hq hy hu,setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioo,
    sub_zero,ENNReal.toReal_ofReal hu.le,mul_comm u]

theorem first_integral (u c : ℝ) (hu : 0 < u) :
    (∫ t in Ioo (0:ℝ) u, c*t) = c*(u^2/2) := by
  rw [integral_const_mul,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hu.le,integral_id]
  norm_num

theorem velocity_meas (hq : q ∈ Ioo (0:ℝ) (1/2)) (y : ℝ) : Measurable (velocityDiff q y) := by
  have hc := speed_cont hq
  unfold velocityDiff
  fun_prop

theorem normSq_limit (hq : q ∈ Ioo (0:ℝ) (1/2)) (hu : 0 < u) :
    Tendsto (fun y => normSqDiff q y u) (𝓝[>] 0) (𝓝 (-theta q*u^2)) := by
  have hi : IntegrableOn (fun t : ℝ => 2*t) (Ioo (0:ℝ) u) :=
    (continuous_const.mul continuous_id').integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hh : Tendsto (fun y => ∫ t in Ioo (0:ℝ) u, velocityDiff q y t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioo (0:ℝ) u, -theta q*2*t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => 2*t)
      (Eventually.of_forall (fun y => (velocity_meas hq y).aestronglyMeasurable)) ?_ hi.integrable ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact velocity_bound hq hy ht.1
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact velocity_limit hq ht.1
  rw [first_integral _ _ hu,show -theta q*2*(u^2/2) = -theta q*u^2 by ring] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact velocity_integral hq hy hu

theorem normSq_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (hu : 0 < u) :
    ‖normSqDiff q y u‖ ≤ u^2 := by
  have hi : IntegrableOn (fun t : ℝ => 2*t) (Ioo (0:ℝ) u) :=
    (continuous_const.mul continuous_id').integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hb : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) u), ‖velocityDiff q y t‖ ≤ 2*t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact velocity_bound hq hy ht.1
  have hj := hi.integrable.mono' (velocity_meas hq y).aestronglyMeasurable hb
  rw [← velocity_integral hq hy hu]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hj.norm hi.integrable hb).trans_eq
      ((first_integral _ _ hu).trans (by ring)))

end Lp.Arc.Fourier
end

