import StandardDensity
import FourierTail

noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Diagonal

theorem normal_const_eq {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Real.exp (logNormal q) = sigma q / (2 * Gamma (q+1)) := by
  have ht := hq.1
  have hσ := sigma_pos ht
  have hΓ := Real.Gamma_pos_of_pos (show 0 < q+1 by positivity)
  have hp := Real.pi_pos
  rw [logNormal,Real.exp_sub,Real.exp_add,Real.exp_log (W_two_positive hq),
    Real.exp_log (by positivity : 0 < 2*√Real.pi),mul_comm q,← Real.rpow_def_of_pos
      (by norm_num : (0:ℝ) < 2)]
  unfold W
  rw [planar_pair (q_domain hq),factor,G,show 1/(1/q) = q by simp,add_comm 1 q,
    Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
  field_simp

theorem standard_eq {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) : g q = FourierTail.standard q := by
  funext x
  rw [g,sub_eq_add_neg,Real.exp_add,normal_const_eq hq,FourierTail.standard,powerCoord,
    abs_mul,abs_of_pos (sigma_pos hq.1),Real.sqrt_sq_eq_abs]

theorem standard_deriv {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    deriv (fun r => FourierTail.standard r x) q = dg q x := by
  unfold dg
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds hq.1 hq.2] with r hr
  exact (congrFun (standard_eq hr) x).symm

end Lp.Diagonal
end
