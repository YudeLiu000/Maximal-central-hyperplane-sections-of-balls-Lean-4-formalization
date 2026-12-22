import Mathlib.Analysis.Convex.Deriv
import QuadraticRates

/-! # Lower polynomial bound for the inverse lobe -/
noncomputable section
open Set Real Filter Topology
namespace Lp.Arc.Fourier.Quadratic
open Lp.Arc.Fourier
variable {q s θ t y : ℝ}

/-- Both quadratic factors strictly decrease on the nonnegative axis. -/
theorem poly_strict {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    StrictAntiOn (poly a b) (Ici 0) := by
  intro x hx y _ hxy
  unfold poly
  linarith only [mul_lt_mul_of_pos_left hxy ha,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ x from hx) hxy.le 2) hb]

theorem Q_strict (hθ : θ ∈ Ioo (0:ℝ) (2/5)) : StrictAntiOn (Q θ) (Ici 0) :=
  poly_strict (div_pos hθ.1 (by norm_num)) (beta_pos hθ).le

theorem R_strict (hθ : θ ∈ Ioo (0:ℝ) (2/5)) : StrictAntiOn (R θ) (Ici 0) :=
  poly_strict (div_pos (mul_pos (by norm_num) hθ.1) (by norm_num))
    (mul_nonneg (by norm_num) (beta_pos hθ).le)

theorem Q_pos (hθ : θ ∈ Ioo (0:ℝ) (2/5)) (ht : t ∈ Icc (0:ℝ) s) (hQ : 0 < Q θ s) :
    0 < Q θ t :=
  hQ.trans_le ((Q_strict hθ).antitoneOn ht.1 (ht.1.trans ht.2) ht.2)

theorem R_pos (hθ : θ ∈ Ioo (0:ℝ) (2/5)) (ht : t ∈ Icc (0:ℝ) s) (hR : 0 < R θ s) :
    0 < R θ t :=
  hR.trans_le ((R_strict hθ).antitoneOn ht.1 (ht.1.trans ht.2) ht.2)

/-- The rate of the logarithm of Λ'/P increases on the initial
interval, using the four-root Jensen estimate. -/
theorem gradient_monotone (hq : q ∈ Ioo (0:ℝ) (1/2)) (hl : 10/27 < theta q)
    (hQ : 0 < Q (theta q) s) (hR : 0 < R (theta q) s) :
    MonotoneOn (fun t => K (theta q) t - curvature q t) (Icc 0 s) := by
  have hθ := theta_range hq
  have hd : ∀ t ∈ Icc (0:ℝ) s, DifferentiableAt ℝ (K (theta q)) t ∧
      A₀ (theta q) * exp (B (theta q) * t) ≤ deriv (K (theta q)) t :=
    fun _ ht => K_diff ht.1 hl hθ.2 (Q_pos hθ ht hQ) (R_pos hθ ht hR)
  have hc : ContinuousOn (K (theta q)) (Icc 0 s) :=
    fun _ ht => (hd _ ht).1.continuousAt.continuousWithinAt
  have hm : MonotoneOn (fun t => K (theta q) t - curvature q t) (Icc 0 s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) s)
      (f' := fun t => deriv (K (theta q)) t - deriv (curvature q) t)
      (hc.sub (curvature_cont hq).continuousOn) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hd _ (Ioo_subset_Icc_self ht)).1.hasDerivAt.sub
        (curvature_deriv hq ht.1).1.hasDerivAt).hasDerivWithinAt
    intro t ht
    rw [interior_Icc] at ht
    exact sub_nonneg.mpr ((curvature_exp hq ht.1).trans (hd _ (Ioo_subset_Icc_self ht)).2)
  exact hm

def logRatio (q t : ℝ) :=
  log (speed q t) - log 2 - log (Q (theta q) t) - log (R (theta q) t)

theorem speed_right (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 ≤ t) :
    HasDerivWithinAt (speed q) (-curvature q t * speed q t) (Ici 0) t := by
  rcases ht.eq_or_lt with h|h
  · subst t
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun x hx => (speed_deriv hq hx).differentiableAt.differentiableWithinAt)
      (speed_cont hq).continuousWithinAt self_mem_nhdsWithin ?_
    have hc := (curvature_cont hq).neg.mul (speed_cont hq)
    apply ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (speed_deriv hq hx).deriv.symm
  exact (speed_deriv hq h).hasDerivWithinAt

theorem logRatio_right (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 ≤ t)
    (hQ : 0 < Q (theta q) t) (hR : 0 < R (theta q) t) :
    HasDerivWithinAt (logRatio q) (K (theta q) t - curvature q t) (Ici 0) t := by
  let θ := theta q
  have hd := ((speed_right hq ht).log (speed_pos hq t).ne').sub_const (log 2)
  have h₁ := ((poly_deriv (θ/4) (Lp.Appendix.beta θ) t).log hQ.ne').hasDerivWithinAt (s := Ici 0)
  have h₂ := ((poly_deriv (3*θ/4) (5*Lp.Appendix.beta θ) t).log hR.ne').hasDerivWithinAt (s := Ici 0)
  convert (hd.sub h₁).sub h₂ using 1
  rw [mul_div_cancel_right₀ _ (speed_pos hq t).ne']
  unfold K rate θ
  ring

theorem logRatio_convex (hq : q ∈ Ioo (0:ℝ) (1/2)) (hl : 10/27 < theta q)
    (hs : 0 ≤ s) (hQ : 0 < Q (theta q) s) (hR : 0 < R (theta q) s) :
    ConvexOn ℝ (Icc 0 s) (logRatio q) ∧ HasDerivWithinAt (logRatio q) 0 (Ici 0) 0 ∧
      MonotoneOn (logRatio q) (Icc 0 s) := by
  have hθ := theta_range hq
  have hd (t : ℝ) (ht : t ∈ Icc 0 s) :=
    logRatio_right hq ht.1 (Q_pos hθ ht hQ) (R_pos hθ ht hR)
  have hc : ContinuousOn (logRatio q) (Icc 0 s) :=
    fun t ht => (hd t ht).continuousWithinAt.mono Icc_subset_Ici_self
  have hi (t : ℝ) (ht : t ∈ interior (Icc 0 s)) :
      HasDerivAt (logRatio q) (K (theta q) t - curvature q t) t := by
    rw [interior_Icc] at ht
    exact (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Ici_mem_nhds ht.1)
  have hm := gradient_monotone hq hl hQ hR
  have h0 : K (theta q) 0 - curvature q 0 = 0 := by
    rw [curvature_zero hq,K_at_zero hl (theta_range hq).2,sub_self]
  refine ⟨MonotoneOn.convexOn_of_deriv (convex_Icc _ _) hc
    (fun x hx => (hi x hx).differentiableAt.differentiableWithinAt) ?_,?_,?_⟩
  · intro x hx y hy hxy
    rw [(hi x hx).deriv,(hi y hy).deriv]
    exact hm (interior_subset hx) (interior_subset hy) hxy
  · simpa only [h0] using hd 0 (left_mem_Icc.mpr hs)
  · apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
      (fun x hx => (hi x hx).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hi x hx).deriv]
    exact h0.symm.trans_le (hm (left_mem_Icc.mpr hs) (interior_subset hx) (interior_subset hx).1)

theorem speed_lower (hq : q ∈ Ioo (0:ℝ) (1/2)) (hl : 10/27 < theta q) (hs : 0 ≤ s)
    (hQ : 0 < Q (theta q) s) : 2*Q (theta q) s * R (theta q) s ≤ speed q s := by
  have hθ := theta_range hq
  rcases le_or_gt (R (theta q) s) 0 with hR|hR
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hR).trans (speed_pos hq s).le
  -- The horizontal supporting line of log(Λ'/P) at zero lies below its graph.
  obtain ⟨hc,hd,_⟩ := logRatio_convex hq hl hs hQ hR
  have h : logRatio q 0 ≤ logRatio q s := by
    rcases hs.eq_or_lt with he|hs'
    · exact le_of_eq (congrArg (logRatio q) he)
    have hsec := hc.le_slope_of_hasDerivWithinAt (left_mem_Icc.mpr hs)
      (right_mem_Icc.mpr hs) hs' (hd.mono Icc_subset_Ici_self)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hs'),zero_mul] at hsec
    exact sub_nonneg.mp hsec
  rw [logRatio,speed_zero hq,show Q (theta q) 0 = 1 by simp [Q,poly],
    show R (theta q) 0 = 1 by simp [R,poly],log_one,sub_self,sub_zero,sub_zero,logRatio] at h
  apply (Real.log_le_log_iff (mul_pos (mul_pos two_pos hQ) hR) (speed_pos hq s)).mp
  rw [Real.log_mul (mul_pos two_pos hQ).ne' hR.ne',Real.log_mul two_ne_zero hQ.ne']
  linarith only [h]

private theorem sqplus_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0)^2) (2 * max x 0) x := by
  have hpos (x : ℝ) : HasDerivAt (fun t => t^2) (2*x) x := by
    simpa using (hasDerivAt_id' x).pow 2
  have he (x : ℝ) (hx : 0 ≤ x) : (max x 0)^2 = x^2 := by rw [max_eq_left hx]
  have he' (x : ℝ) (hx : x ≤ 0) : (max x 0)^2 = 0 := by rw [max_eq_right hx]; norm_num
  rcases lt_trichotomy 0 x with h|h|h
  · rw [max_eq_left h.le]
    exact (hpos x).congr_of_eventuallyEq
      ((eventually_gt_nhds h).mono fun t ht => he t ht.le)
  · subst x
    rw [max_self,mul_zero]
    have ha : HasDerivWithinAt (fun t : ℝ => (max t 0)^2) 0 (Ici 0) 0 := by
      have hd := hpos 0
      rw [mul_zero] at hd
      exact hd.hasDerivWithinAt.congr (fun t ht => he t ht) (he _ le_rfl)
    have hb : HasDerivWithinAt (fun t : ℝ => (max t 0)^2) 0 (Iic 0) 0 :=
      (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
        (fun t ht => he' t ht) (he' _ le_rfl)
    exact (ha.union hb).hasDerivAt (Eventually.of_forall fun t => le_total 0 t)
  rw [max_eq_right h.le,mul_zero]
  exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    ((eventually_lt_nhds h).mono fun t ht => he' t ht.le)

def P (θ t : ℝ) := max (Q θ t) 0 * R θ t

theorem P_deriv (θ t : ℝ) :
    HasDerivAt (fun u => u*(max (Q θ u) 0)^2) (P θ t) t := by
  have hQ : HasDerivAt (Q θ) (-(θ/4+2*Lp.Appendix.beta θ*t)) t :=
    poly_deriv _ _ _
  convert (hasDerivAt_id' t).mul ((sqplus_deriv (Q θ t)).comp t hQ) using 1
  unfold P
  simp only [Function.comp_apply]
  rcases le_total 0 (Q θ t) with h|h
  · rw [max_eq_left h]
    unfold Q R poly
    ring
  rw [max_eq_right h]
  ring

theorem P_le (hq : q ∈ Ioo (0:ℝ) (1/2)) (hl : 10/27 < theta q) (hs : 0 ≤ s) :
    P (theta q) s ≤ speed q s / 2 := by
  unfold P
  rcases le_or_gt (Q (theta q) s) 0 with hQ|hQ
  · rw [max_eq_right hQ,zero_mul]
    exact div_nonneg (speed_pos hq s).le (by norm_num)
  rw [max_eq_left hQ.le]
  linarith only [speed_lower hq hl hs hQ]

theorem inverse_lobe_quadratic (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hl : 10/27 < theta q) (hs : 0 < s) :
    Q (theta q) s ≤ √(invLobe q s/(2*s)) := by
  let θ := theta q
  have hm : MonotoneOn (fun t => invLobe q t - 2*(t*(max (Q θ t) 0)^2)) (Icc (0:ℝ) s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) s)
      (f' := fun t => speed q t - 2*P θ t)
      ((invLobe_cont hq).continuousOn.sub (Continuous.continuousOn (by unfold Q poly; fun_prop))) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact ((invLobe_deriv hq ht.1).sub ((P_deriv θ t).const_mul 2)).hasDerivWithinAt
    intro t ht
    rw [interior_Icc] at ht
    linarith only [P_le hq hl ht.1.le]
  have h := hm (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs.le
  change invLobe q 0 - 2*(0*(max (Q θ 0) 0)^2) ≤ invLobe q s - 2*(s*(max (Q θ s) 0)^2) at h
  rw [invLobe_zero hq,zero_mul,mul_zero,sub_zero,sub_nonneg] at h
  apply (le_max_left (Q (theta q) s) 0).trans
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (by positivity), mul_comm,mul_assoc]
  exact h

theorem lens_quadratic (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hl : 10/27 < theta q) (hy : 0 < y) (ht : 0 < t) :
    √2 * √t * Q (theta q) (y*t) ≤ lens q y t := by
  apply (mul_le_mul_of_nonneg_left (inverse_lobe_quadratic hq hl (mul_pos hy ht))
    (by positivity : 0 ≤ √2 * √t)).trans
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.sqrt_mul (by positivity),lens]
  apply le_of_eq
  congr 1
  field_simp

end Lp.Arc.Fourier.Quadratic
end
#print axioms Lp.Arc.Fourier.Quadratic.lens_quadratic
#print axioms Lp.Arc.Fourier.Quadratic.logRatio_convex
