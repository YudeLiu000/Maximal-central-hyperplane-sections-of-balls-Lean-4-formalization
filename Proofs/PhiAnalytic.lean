import PhiStrictBounds
import OverlapGain

/-! # Analyticity over the full interval and the endpoint limits of δ -/
noncomputable section
open Real Set Filter Topology
namespace Lp.Overlap
variable {q r x : ℝ}

private theorem analytic_log_pos (hx : 0 < x) : AnalyticAt ℝ log x := by
  obtain ⟨g,hg,_,_,hr⟩ := analytic_inverse_exists (x := log x) analyticAt_rexp
    (Real.hasDerivAt_exp _) (exp_pos _).ne'
  rw [exp_log hx] at hg hr
  apply hg.congr
  filter_upwards [hr] with y hy
  exact (log_exp _).symm.trans (congrArg log hy)

private theorem analytic_power {f : ℝ → ℝ} (hf : AnalyticAt ℝ f x)
    (h : 0 < f x) (a : ℝ) : AnalyticAt ℝ (fun y => (f y)^a) x := by
  have ht := (((analytic_log_pos h).comp hf).mul (analyticAt_const (v := a))).rexp
  apply ht.congr
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h)] with y hy
  exact (Real.rpow_def_of_pos hy a).symm

theorem L_analytic (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    AnalyticAt ℝ (L q) r := by
  have hz := L_inside hq hr
  have hz' : L q r ∈ Ioo (-1:ℝ) 1 := ⟨neg_one_lt_zero.trans hz.1,hz.2⟩
  have ha : AnalyticAt ℝ (minus q) (L q r) :=
    (analyticAt_const (v := (2:ℝ)^(-q))).mul
      ((analytic_power (x := L q r) (f := fun t => 1+t) (by fun_prop) (by linarith [hz.1]) q).sub
        (analytic_power (x := L q r) (f := fun t => 1-t) (by fun_prop) (by linarith [hz.2]) q))
  obtain ⟨g,hg,_,hl,_⟩ := analytic_inverse_exists ha (Dminus_deriv q hz') (Dminus_pos hq hz').ne'
  rw [(lower hq.1 (Ioo_subset_Icc_self hr)).2.1] at hg
  apply hg.congr
  filter_upwards [Ioo_mem_nhds hr.1 hr.2, (L_cont hq.1 (by linarith [hq.2])).continuousAt.eventually hl]
    with v hv he
  rw [(lower hq.1 (Ioo_subset_Icc_self hv)).2.1] at he
  exact he

theorem phi_analytic_inside (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1) :
    AnalyticAt ℝ (Phi q) x := by
  have hr := sqrt_inside hx
  have hl := L_analytic hq hr
  have hs : AnalyticAt ℝ Real.sqrt x := by
    have h := analytic_power (x := x) (f := fun t => t) analyticAt_id hx.1 (1/2)
    exact h.congr (Eventually.of_forall fun _ => (Real.sqrt_eq_rpow _).symm)
  have hd : AnalyticAt ℝ (delta q) (√x) :=
    analyticAt_const.sub ((analyticAt_id.mul hl.deriv).div hl (L_pos_unit hq hr).ne')
  apply (analyticAt_id.div (hd.comp hs) (delta_range hq hr).1.ne').congr
  filter_upwards [lt_mem_nhds hx.1] with y hy
  exact (if_neg (show y ≠ 0 from ne_of_gt hy)).symm

theorem phi_analytic_extension (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ F : ℝ → ℝ, AnalyticOnNhd ℝ F (Ico 0 1) ∧ F 0 = phi0 q ∧
      HasDerivAt F (slope0 q) 0 ∧ EqOn F (Phi q) (Ici 0) := by
  obtain ⟨F,hf,h₀,hd,he⟩ := phi_extension hq
  refine ⟨F,?_,h₀,hd,he⟩
  intro x hx
  rcases hx.1.eq_or_lt with h|h
  · exact h ▸ hf
  apply (phi_analytic_inside hq ⟨h,hx.2⟩).congr
  filter_upwards [lt_mem_nhds h] with y hy
  exact (he (show 0 < y from hy).le).symm

theorem phi_right_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivWithinAt (Phi q) (slope0 q) (Ici 0) 0 := by
  obtain ⟨F,_,_,hd,he⟩ := phi_extension hq
  exact hd.hasDerivWithinAt.congr (fun _ hx => (he hx).symm) (he left_mem_Ici).symm

theorem delta_zero_limit (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Tendsto (delta q) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨F,ha,hf,_,he⟩ := phi_extension hq
  have hp : 0 < F 0 := by
    rw [hf,phi0_id hq]
    exact div_pos (sq_pos_of_pos (Dminus_pos hq (by constructor <;> norm_num))) (Acoef_pos hq)
  have hs : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuousAt_id (x := (0:ℝ))).pow 2).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
  have ht := hs.div (ha.continuousAt.tendsto.comp hs) hp.ne'
  rw [zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  change r^2/F (r^2) = delta q r
  rw [he (show r^2 ∈ Ici (0:ℝ) from mem_Ici.mpr (sq_nonneg r)),Phi,if_neg (pow_pos hr' 2).ne',
    Real.sqrt_sq hr'.le,div_div_eq_mul_div]
  field_simp

theorem delta_endpoints (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictMonoOn (delta q) (Ioo 0 1) ∧
    Tendsto (delta q) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (delta q) (𝓝[<] 1) (𝓝 1) :=
  ⟨delta_strictMono hq,delta_zero_limit hq,delta_tendsto hq⟩

end Lp.Overlap
end
#print axioms Lp.Overlap.phi_analytic_extension
#print axioms Lp.Overlap.phi_right_deriv
#print axioms Lp.Overlap.delta_endpoints
