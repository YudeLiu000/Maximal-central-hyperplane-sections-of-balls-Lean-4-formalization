import RatioStirling

noncomputable section
open Set Real Filter Topology
namespace Lp.Numerical
open LogDerivative
variable {x y a b : ℝ}

theorem S_diff_limit (a b : ℝ) :
    Tendsto (fun x : ℝ => S (x+a)-S (x+b)) atTop (𝓝 0) := by
  have h1 (a : ℝ) : Tendsto (fun x : ℝ => x+a) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k-a)] with x hx
    linarith
  have hr : Tendsto (fun x : ℝ => (x+a)/(x+b)) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x:=a-b)).div_atTop (h1 b)).const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [(h1 b).eventually (eventually_gt_atTop (0:ℝ))] with x hx
    have hx' : 0 < x+b := hx
    field_simp
    ring
  have h2 (a : ℝ) : Tendsto (fun x : ℝ => 1/(2*(x+a))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((h1 a).const_mul_atTop two_pos)
  have h3 (a : ℝ) : Tendsto (fun x : ℝ => 1/(12*(x+a)^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (h1 a)).const_mul_atTop (by norm_num : (0:ℝ) < 12))
  have h := ((((hr.log one_ne_zero).sub (h2 a)).sub (h3 a)).add (h2 b)).add (h3 b)
  simp only [Real.log_one,sub_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [(h1 b).eventually (eventually_gt_atTop (0:ℝ)),
    (h1 a).eventually (eventually_gt_atTop (0:ℝ))] with x hb ha
  have hx : 0 < x+b := hb
  have hy : 0 < x+a := ha
  rw [Real.log_div hy.ne' hx.ne',S,S]
  ring

theorem H_diff_limit (hab : b < a) (hab' : a-b ≤ 1) :
    Tendsto (fun x : ℝ => H (x+a)-H (x+b)) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x+b) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k-b)] with x hx
    linarith
  have h : Tendsto (fun x : ℝ => psi (x+a)-psi (x+b)) atTop (𝓝 0) := by
    have hu := hi.inv_tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_gt_atTop (-b)] with x hx
      exact sub_nonneg.mpr (psi_mono (show 0 < x+b by linarith)
        (show 0 < x+a by linarith) (by linarith))
    filter_upwards [eventually_gt_atTop (-b)] with x hx
    have hp : 0 < x+b := by linarith
    have he := psi_mono (show 0 < x+a by linarith)
      (show 0 < x+b+1 by linarith) (by linarith)
    rw [psi_succ hp] at he
    change _ ≤ (x+b)⁻¹
    linarith
  have hh := (S_diff_limit a b).sub h
  rw [sub_zero] at hh
  exact hh.congr' (Eventually.of_forall fun x => by simp only [H];ring)

end Lp.Numerical
end
