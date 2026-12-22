import FourierInversion
import DerivativeTest

/-! Initial manuscript, lines 1553–1566. Differentiate the convolution
recursion at every spatial point. The differentiated factors agree after
Fubini, so there are n identical contributions to the n-fold convolution. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Density
open Diagonal
variable {q : ℝ}

def convD : ℕ → ℝ → ℝ → ℝ
  | 0, q, x => dg q x
  | n+1, q, x => ((n:ℝ)+2) * ∫ t, dg q t * profile n q (x-t)

theorem prof_cont (n : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) : Continuous (profile n q) :=
  (test_continuous n hq).comp (continuous_id.pow 2)

theorem convD_cont (n : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) : Continuous (convD n q) := by
  cases n with
  | zero => exact dg_cont hq
  | succ n =>
    change Continuous (fun x => ((n:ℝ)+2) * ∫ t, dg q t * profile n q (x-t))
    apply continuous_const.mul
    have hc := prof_cont n hq
    have hd := dg_cont hq
    apply continuous_of_dominated (bound := fun t => ‖dg q t‖ * exp (logNormal q))
      (fun x => Continuous.aestronglyMeasurable (by fun_prop)) _
      ((dg_moment_zero hq).1.norm.mul_const _)
    · exact Eventually.of_forall fun _ => by fun_prop
    intro x
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (test_bounded n hq _) (norm_nonneg _)

theorem local_conv_bound (n : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ H : ℝ → ℝ, Integrable H ∧ ∀ᶠ r in 𝓝 q, r ∈ Ioo (0:ℝ) (1/2) ∧
      ∀ x t : ℝ, ‖dg r t * profile n r (x-t)‖ + ‖g r t * convD n r (x-t)‖ ≤ H t := by
  obtain ⟨b,B,hb,hB,hu⟩ := local_bounds hq
  let A := B * exp (1/2)
  let K := B * 17 / (q/2) * B * exp (1/2)
  let V := fun t : ℝ => exp (-(b^2/2) * t^2)
  have hi : Integrable V := by
    simpa only [Real.rpow_natCast,pow_zero,one_mul] using
      integrable_rpow_mul_exp_neg_mul_sq (by positivity : 0 < b^2/2)
        (by norm_num : (-1:ℝ) < ((0:ℕ):ℝ))
  let M := K + ((n:ℝ)+2) * ((∫ t, K * V t) * B)
  have hq₀ := hq.1
  have hk : 0 < K := by unfold K; positivity
  have hv : 0 ≤ ∫ t, K * V t := integral_nonneg fun t => mul_nonneg hk.le (exp_pos _).le
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨_, ((hi.const_mul K).mul_const B).add ((hi.const_mul A).mul_const M),?_⟩
  filter_upwards [hu] with r hr
  obtain ⟨hr,hs,h₂,h₁,h₃⟩ := hr
  have hbnd := local_gaussian hb hB hq.1 hr hs h₂ h₁ h₃
  have hh (m : ℕ) (u : ℝ) : ‖profile m r u‖ ≤ B := (test_bounded m hr _).trans h₃
  refine ⟨hr,fun x t => ?_⟩
  have hd (u : ℝ) : ‖convD n r u‖ ≤ M := by
    unfold M
    cases n with
    | zero =>
      rw [convD]
      apply (hbnd u).2.trans
      have hV : exp (-(b^2/2)*u^2) ≤ 1 := exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
      exact (mul_le_of_le_one_right hk.le hV).trans (le_add_of_nonneg_right (by positivity))
    | succ n =>
      rw [convD,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)+2)]
      apply le_add_of_nonneg_of_le hk.le
      refine mul_le_mul (by push_cast; linarith) ?_ (norm_nonneg _) (by positivity)
      rw [← integral_mul_const]
      apply norm_integral_le_of_norm_le ((hi.const_mul K).mul_const B)
      filter_upwards with y
      rw [norm_mul]
      exact mul_le_mul (hbnd y).2 (hh _ _) (norm_nonneg _) (by unfold V; positivity)
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul (hbnd t).2 (hh _ _) (norm_nonneg _) (by positivity))
    (mul_le_mul (hbnd t).1 (hd _) (norm_nonneg _) (by positivity))

theorem convD_shift (n : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    (∫ u, g q u * convD n q (x-u)) =
     ((n:ℝ)+1) * ∫ t, dg q t * profile n q (x-t) := by
  cases n with
  | zero =>
    rw [← integral_sub_left_eq_self _ volume x]
    simp only [convD,profile_zero hq,sub_sub_cancel,Nat.cast_zero,zero_add,one_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  | succ n =>
    let F := fun u t => g q u * (dg q t * profile n q (x-u-t))
    have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
      have hg := (g_density hq).cont
      have hd := dg_cont hq
      have hc := prof_cont n hq
      apply ((((g_density hq).integrable.norm.mul_prod (dg_moment_zero hq).1.norm).mul_const
        (exp (logNormal q)))).mono'
      · apply Continuous.aestronglyMeasurable
        unfold Function.uncurry F
        fun_prop
      filter_upwards with p
      dsimp only [Function.uncurry,F]
      rw [norm_mul,norm_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (test_bounded n hq _) (by positivity)
    simp only [convD,Nat.cast_succ,show (n:ℝ)+1+1=n+2 by ring]
    simp_rw [mul_left_comm (g q _) ((n:ℝ)+2),integral_const_mul]
    congr 1
    refine Eq.trans ?_ ((integral_integral_swap (f := F) hi).trans ?_)
    · apply integral_congr_ae
      filter_upwards with u
      rw [← integral_const_mul]
    · apply integral_congr_ae
      filter_upwards with t
      rw [profile_succ n hq,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      unfold F
      rw [sub_right_comm x u t,mul_left_comm]

theorem profile_hasDerivAt (n : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    HasDerivAt (fun r => profile n r x) (convD n q x) q := by
  have hd (r t : ℝ) (hr : r ∈ Ioo (0:ℝ) (1/2)) :
      HasDerivAt (fun s => g s t) (dg r t) r := by
    have h : DifferentiableAt ℝ (fun s => g s t) r :=
      ((normal_derivative hr).sub (power_derivative hr.1 (sq_nonneg t))).exp.differentiableAt
    exact h.hasDerivAt
  induction n generalizing q x with
  | zero =>
    apply (hd q x hq).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with r hr
    exact profile_zero hr x
  | succ n ih =>
    obtain ⟨H,hH,hu⟩ := local_conv_bound n hq
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hu
    have hg := (g_density hq).cont
    have hc := prof_cont n hq
    have hm := dg_cont hq
    have hk := convD_cont n hq
    have hi : Integrable (fun t => g q t * profile n q (x-t)) := by
      refine ((g_density hq).integrable.norm.mul_const (exp (logNormal q))).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with t
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (test_bounded n hq _) (norm_nonneg _)
    have h₁ : Integrable (fun t => dg q t * profile n q (x-t)) := by
      refine hH.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with t
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hu.self_of_nhds.2 x t)
    have h₂ : Integrable (fun t => g q t * convD n q (x-t)) := by
      refine hH.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with t
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hu.self_of_nhds.2 x t)
    have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r t => g r t * profile n r (x-t))
      (F' := fun r t => dg r t * profile n r (x-t) + g r t * convD n r (x-t))
      hε (by
        filter_upwards [hu] with r hr
        have := (g_density hr.1).cont
        have := prof_cont n hr.1
        exact Continuous.aestronglyMeasurable (by fun_prop))
      hi (h₁.add h₂).aestronglyMeasurable
      (Eventually.of_forall fun t r hr => (norm_add_le _ _).trans ((he hr).2 x t)) hH
      (Eventually.of_forall fun t r hr => (hd r t (he hr).1).mul (ih (he hr).1 (x-t)))).2
    rw [integral_add h₁ h₂,convD_shift n hq] at hdiff
    apply HasDerivAt.congr_of_eventuallyEq (hdiff.congr_deriv (by rw [convD]; ring))
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with r hr
    exact profile_succ n hr x

theorem W_convolution_deriv (n : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    deriv (W (n+2)) q = ((n:ℝ)+2)*√(2*Real.pi*((n:ℝ)+2)) *
      ∫ x, test n q (x^2) * dg q x := by
  have hd := (profile_hasDerivAt (n+1) hq 0).const_mul (√(2*Real.pi*((n:ℝ)+2)))
  have he : W (n+2) =ᶠ[𝓝 q] fun r => √(2*Real.pi*((n:ℝ)+2))*profile (n+1) r 0 := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with r hr
    simpa only [Nat.cast_succ,show (n:ℝ)+1+1=n+2 by ring] using FourierTail.W_convolution hr (n+1)
  rw [(hd.congr_of_eventuallyEq he).deriv,convD,mul_left_comm]
  simp only [profile,zero_sub,neg_sq,mul_assoc]
  congr 2
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem W_normalized_deriv (m : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    deriv (W (m+2)) q / (((m:ℝ)+2)*√(2*Real.pi*((m:ℝ)+2))) =
      ∫ x, test m q (x^2) * dg q x := by
  have h : 0 < ((m:ℝ)+2)*√(2*Real.pi*((m:ℝ)+2)) := by have := Real.pi_pos; positivity
  rw [W_convolution_deriv m hq]
  exact (div_eq_iff h.ne').mpr (mul_comm _ _)

end Lp.Density
end
#print axioms Lp.Density.W_convolution_deriv
