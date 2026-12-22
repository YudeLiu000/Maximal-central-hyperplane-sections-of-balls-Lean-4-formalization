import ExactVariance
import MomentConvexity

/-! Exact two-coordinate formula and the right-hand limit in §6. -/
noncomputable section
open Set Real Filter Topology
namespace Lp
variable {q : ℝ}

theorem C_origin (hq : 0 < q) :
    Moments.C q = 2 * FourierTail.standard q 0 ∧
      2 * FourierTail.standard q 0 = sigma q / Overlap.J (1/q) := by
  refine ⟨?_,FourierTail.origin_density hq⟩
  rw [FourierTail.origin_density hq,Moments.C_eq hq,Overlap.J,one_div_one_div]

theorem pair_explicit (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    W 2 q = √π * (2:ℝ)^(-q) * Moments.C q := by
  have hp := q_domain hq
  have hq₀ := hq.1
  have hσ : 0 < sigma q := by
    unfold sigma
    exact Real.sqrt_pos.mpr (div_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos hq₀))
  have hΓ := Gamma_pos_of_pos (by positivity : 0 < 1+q)
  rw [W,planar_pair hp,factor,G,(C_origin hq₀).1,(C_origin hq₀).2,Overlap.J,one_div_one_div,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
  field_simp

theorem pair_origin_exact : Tendsto (W 2) (𝓝[>] 0) (𝓝 (√(π/3))) := by
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo (0:ℝ) (1/2) := by
    filter_upwards [eventually_mem_nhdsWithin, (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num) :
      ∀ᶠ q in 𝓝 (0:ℝ), q < 1/2).filter_mono nhdsWithin_le_nhds] with q hq hq'
    exact ⟨hq,hq'⟩
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝[Icc (0:ℝ) (1/2)] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,he.mono (fun _ h => Ioo_subset_Icc_self h)⟩
  have hc : Tendsto (fun r => log (Moments.C r)) (𝓝[>] 0) (𝓝 (log (Moments.C 0))) :=
    (Moments.log_cont 0 (by norm_num)).tendsto.comp ht
  have hp : Continuous (fun r : ℝ => (2:ℝ)^(-r)) :=
    (Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).comp continuous_neg
  have hv := ((hp.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto.const_mul √π).mul hc.rexp
  rw [Real.exp_log (Moments.C_pos le_rfl), Moments.endpoints.1, neg_zero, Real.rpow_zero,
    mul_one, mul_one_div, ← Real.sqrt_div (by positivity)] at hv
  apply hv.congr'
  filter_upwards [he] with r hr
  rw [Real.exp_log (Moments.C_pos hr.1.le),pair_explicit hr]

theorem pair_origin_strict : ∃ c : ℝ, 1 < c ∧ Tendsto (W 2) (𝓝[>] 0) (𝓝 c) := by
  refine ⟨_,?_,pair_origin_exact⟩
  exact (Real.lt_sqrt zero_le_one).mpr (by linarith [Real.pi_gt_three])

end Lp
end
#print axioms Lp.pair_explicit
#print axioms Lp.pair_origin_exact
