import Restore4Bounds

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}



open ClosedLayer in
theorem layerDiff_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (hu : 0 < u) :
    ‖layerDiff q y u‖ ≤ Mixing.gammaWeight (5/2) u := by
  let f := fun t => N q t u
  have hc : ContinuousOn f (Icc 0 y) := by
    intro t ht
    rcases ht.1.eq_or_lt with he|he
    · subst t
      exact (N_right hq hu).continuousWithinAt.mono (fun _ hz => hz.1)
    exact (N_diff hq he hu).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope f (fun z => deriv f z) hy hc
    (fun z hz => (N_diff hq hz.1 hu).hasDerivAt)
  have hb := N_bound hq ht.1.le hu
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)] at hb
  change |deriv f t| ≤ _ at hb
  rw [hd,sub_zero] at hb
  have he : layerDiff q y u = exp (-u) * (√2 * ((f y-f 0)/y)) := by
    have h₂ : 0 < √(2:ℝ) := by positivity
    rw [layerDiff]
    unfold f N closedLens
    rw [if_neg hy.ne',if_pos rfl]
    field_simp
  rw [he,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (exp_pos _),
    abs_of_nonneg (sqrt_nonneg _),Mixing.gammaWeight,show (5:ℝ)/2-1=3/2 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hb (sqrt_nonneg _)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by norm_num)) (by positivity)

theorem comparisonExt_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivWithinAt (comparisonExt q) (-(3*√π*theta q/16)) (Ici 0) 0 := by
  have hd := ClosedLayer.I_deriv hq le_rfl
  apply hd.congr_deriv
  have he : (∫ u in Ioi (0:ℝ), exp (-u) *
      derivWithin (fun t => ClosedLayer.N q t u) (Ici 0) 0) =
      ∫ u in Ioi (0:ℝ), (-theta q/4) * Mixing.gammaWeight (5/2) u := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp only
    rw [(ClosedLayer.N_right hq hu).derivWithin (uniqueDiffOn_Ici _ _ left_mem_Ici),
      Mixing.gammaWeight,show (5:ℝ)/2-1=3/2 by norm_num]
    ring
  rw [he,integral_const_mul,show (∫ u in Ioi (0:ℝ), Mixing.gammaWeight (5/2) u) =
    Gamma (5/2) from (Gamma_eq_integral (by norm_num : (0:ℝ) < 5/2)).symm,
    show (5:ℝ)/2 = 3/2+1 by norm_num, Gamma_add_one (by norm_num : (3:ℝ)/2 ≠ 0),
    show (3:ℝ)/2 = 1/2+1 by norm_num, Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
    Gamma_one_half_eq]
  ring


def chart (γ z : ℝ) := (1-1/z)/γ
def curve (q γ z : ℝ) := comparisonExt q (chart γ z)

variable {γ : ℝ}

theorem chart_nonneg (hγ : 0 < γ) (hz : 1 ≤ z) : 0 ≤ chart γ z :=
  div_nonneg (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hz)).mpr hz)) hγ.le

theorem chart_pos (hγ : 0 < γ) (hz : 1 < z) : 0 < chart γ z :=
  div_pos (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hz)).mpr hz)) hγ

theorem chart_one (γ : ℝ) : chart γ 1 = 0 := by simp [chart]

theorem curve_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hγ : 0 < γ) :
    HasDerivWithinAt (curve q γ) (-(3*√π*theta q/16)*(1/γ)) (Ici 1) 1 := by
  have hd : HasDerivAt (chart γ) (1/γ) 1 := by
    apply ((((hasDerivAt_const (1:ℝ) (1:ℝ)).fun_div
      (hasDerivAt_id' 1) one_ne_zero).const_sub 1).div_const γ).congr_deriv
    norm_num
  exact (comparisonExt_deriv hq).comp_of_eq (1:ℝ) hd.hasDerivWithinAt
    (fun _ hz => chart_nonneg hγ hz) (chart_one γ).symm

theorem strict_endpoint {f : ℝ → ℝ} (hc : ContinuousWithinAt f (Ici 1) 1)
    (hf : StrictConvexOn ℝ (Ioi 1) f) : StrictConvexOn ℝ (Ici 1) f := by
  apply strictConvexOn_of_slope_strict_mono_adjacent (convex_Ici _)
  intro x y z hx _ hxy hyz
  have hy := (show 1 ≤ x from hx).trans_lt hxy
  have hz := hy.trans hyz
  rcases (show 1 ≤ x from hx).eq_or_lt with rfl|h
  · obtain ⟨t,ht,ht'⟩ := exists_between hy
    have hh : (f t - f 1)/(t-1) ≤ (f y-f t)/(y-t) := by
      have hl := hc.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
      have hi : Tendsto (fun u : ℝ => u) (𝓝[>] 1) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      apply le_of_tendsto ((tendsto_const_nhds.sub hl).div
        (tendsto_const_nhds.sub hi) (sub_pos.mpr ht).ne')
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds ht)] with u hu hu'
      exact (hf.slope_strict_mono_adjacent hu (mem_Ioi.mpr hy) hu' ht').le
    refine lt_of_le_of_lt ?_ (hf.slope_strict_mono_adjacent
      (mem_Ioi.mpr ht) (mem_Ioi.mpr hz) ht' hyz)
    rw [div_le_div_iff₀ (sub_pos.mpr ht) (sub_pos.mpr ht')] at hh
    rw [div_le_div_iff₀ (sub_pos.mpr hy) (sub_pos.mpr ht')]
    linarith only [hh]
  exact hf.slope_strict_mono_adjacent (mem_Ioi.mpr h) (mem_Ioi.mpr hz) hxy hyz

theorem curve_base (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictConvexOn ℝ (Ici 1) (curve q (gammaLobe q)) := by
  apply strict_endpoint (curve_deriv hq (gamma_pos hq)).continuousWithinAt
  have he (z : ℝ) (hz : 1 < z) : curve q (gammaLobe q) z = major q (rho q) (theta q) z :=
    comparisonExt_pos _ (chart_pos (gamma_pos hq) hz)
  apply strictConvexOn_of_slope_strict_mono_adjacent (convex_Ioi _)
  intro x y z hx hz hxy hyz
  have hx' : 1 < x := hx
  rw [he x hx',he y (hx'.trans hxy),he z hz]
  exact (major_strict hq).slope_strict_mono_adjacent hx hz hxy hyz

end Lp.Arc.Fourier
end


