import ManuscriptLobe

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}


theorem speed_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) : Continuous (speed q) := by
  have hl := invLobe_cont hq
  have hc : Continuous (fun t => hazard q (invLobe q t)) :=
    (hazard_cont hq).comp_continuous hl (fun t => invLobe_range hq t)
  exact hc.inv₀ fun t => (hazard_pos hq (invLobe_range hq t)).ne'

theorem phiLobe_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) : Continuous (phiLobe q) :=
  (speed_cont hq).sqrt

theorem curvature_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) : Continuous (curvature q) := by
  have hc : Continuous (fun t => slopeRate q (invLobe q t)) :=
    (slopeRate_cont hq).comp_continuous (invLobe_cont hq) (fun t => (invLobe_spec hq t).1)
  exact continuous_const.sub (hc.mul (speed_cont hq))

theorem psiLobe_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) : Continuous (psiLobe q) := by
  have hc := curvature_cont hq
  have hp := phiLobe_cont hq
  unfold psiLobe
  fun_prop


theorem slope_positive_inverse (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    0 < slopeRate q (invLobe q t) := by
  obtain ⟨r,hr,hd⟩ := (LobeFamily.shape_statement hq).2
  have hx := invLobe_range hq t
  have hr₀ : 0 < r := by nlinarith [sq_nonneg (rho q)]
  have hm := hd.increasing.monotoneOn (left_mem_Ico.mpr hr₀)
    (show invLobe q t/2 ∈ Ico 0 r by constructor <;> linarith [hx.1,hx.2])
    (div_nonneg hx.1 zero_le_two)
  have h₀ : 0 < slopeRate q 0 := by
    rw [slopeRate,LobeFamily.mean_origin hq,profileSlope_zero hq]
    linarith [(theta_range hq).2]
  rw [LobeFamily.hD,LobeFamily.hD,mul_zero,mul_div_cancel₀ _ two_ne_zero] at hm
  linarith

theorem curvature_range_exact (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    curvature q t ∈ Ico (theta q) 1 := by
  have hx := invLobe_range hq t
  have hp := hazard_pos hq hx
  constructor
  · rw [curvature,speed,← div_eq_mul_inv,le_sub_comm]
    apply (div_le_iff₀ hp).mpr
    have hb := (LobeFamily.shape_statement hq).1.doubled_bound
      (g := hazard q) (x := invLobe q t) (by constructor <;> linarith [hx.1,hx.2])
    have hd : derivWithin (hazard q) (Ici 0) (invLobe q t) =
        hazard q (invLobe q t) * (hazard q (invLobe q t) - slopeRate q (invLobe q t)) := by
      rcases hx.1.eq_or_lt with he|he
      · rw [← he,(LobeFamily.hazard_origin hq).1.derivWithin (uniqueDiffOn_Ici _ _ left_mem_Ici)]
        simp only [hazard,slopeRate,profile_zero hq.1,profileSlope_zero hq,LobeFamily.mean_origin hq]
        ring
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds he),(hazard_deriv hq ⟨he,hx.2⟩).deriv]
    rw [hd] at hb
    apply le_of_mul_le_mul_left _ hp
    linarith only [hb]

  exact sub_lt_self _ (mul_pos (slope_positive_inverse hq t) (speed_pos hq t))

theorem curvature_range (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    curvature q t ∈ Icc (theta q) 1 :=
  Ico_subset_Icc_self (curvature_range_exact hq t)

theorem curvature_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    0 < curvature q t := (theta_range hq).1.trans_le (curvature_range hq t).1

theorem psiLobe_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    0 < psiLobe q t := half_pos (mul_pos (mul_pos (exp_pos _) (curvature_pos hq _))
      (phiLobe_pos hq _))

theorem speed_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    HasDerivAt (speed q) (-curvature q t * speed q t) t := by
  have hl := hazard_pos hq (invLobe_range hq t)
  have hd := (hazard_deriv hq (invLobe_inside hq ht)).comp t (invLobe_deriv hq ht)
  apply (hd.inv hl.ne').congr_deriv
  simp only [Function.comp_apply,curvature,speed]
  field_simp

theorem phiLobe_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    HasDerivAt (phiLobe q) (-(curvature q t * phiLobe q t / 2)) t := by
  have hp := phiLobe_pos hq t
  apply ((speed_deriv hq ht).sqrt (speed_pos hq t).ne').congr_deriv
  change -curvature q t * speed q t / (2 * phiLobe q t) = _
  rw [← phi_sq hq]
  field_simp

theorem phiLobe_anti (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictAntiOn (phiLobe q) (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (phiLobe_cont hq).continuousOn
  intro t ht
  rw [interior_Ici] at ht
  rw [(phiLobe_deriv hq (show 0 < t from ht)).deriv]
  exact neg_lt_zero.mpr (half_pos (mul_pos (curvature_pos hq _) (phiLobe_pos hq _)))

theorem phiLobe_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    phiLobe q t ≤ 2 := by
  have hi := invLobe_range hq t
  have he : 1/2 ≤ hazard q (invLobe q t) := by
    have h := (LobeFamily.manuscript_hazard hq).2.monotoneOn (left_mem_Ico.mpr (sq_pos_of_pos (first_zero hq).1)) hi hi.1
    simpa only [hazard,profile_zero hq.1,profileSlope_zero hq,div_one] using h
  apply (sq_le_sq₀ (phiLobe_pos hq t).le (by norm_num : (0:ℝ) ≤ 2)).mp
  rw [phi_sq hq,speed]
  exact (one_div (hazard q (invLobe q t))).ge.trans
    ((one_div_le_one_div_of_le (by norm_num) he).trans (by norm_num))


private theorem slopeNext_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Continuous (slopeNext q) := by
  have hc := slopeMean_cont hq
  haveI := scale_finite hq
  unfold slopeNext
  apply continuous_const.mul
  refine continuous_of_dominated (fun x => by fun_prop) ?_
    (integrable_const (1/2:ℝ)) (Eventually.of_forall fun v => by fun_prop)
  intro x
  filter_upwards [mix_range (q_domain hq)] with v hv
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ v^4)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hv.1.le hv.2.le)).trans
    (slopeMean_bound hq _)


/-- The two identities hold up to the endpoint using right derivatives.
Our inverse coordinate is twice Λ. This scale cancels in the ratio. -/
theorem curvature_identity_closed (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 ≤ t) :
    curvature q t =
      -derivWithin (derivWithin (fun u => invLobe q u / 2) (Ici 0)) (Ici 0) t /
        derivWithin (fun u => invLobe q u / 2) (Ici 0) t ∧
    HasDerivWithinAt (curvature q) (curvature q t * (1-curvature q t) -
      (1-curvature q t)^2 * (derivWithin (slopeRate q) (Ici 0) (invLobe q t) /
        (slopeRate q (invLobe q t))^2)) (Ici 0) t := by
  have hd := LobeFamily.within_right (g := fun u => -curvature q u*speed q u)
    (speed_cont hq) ((curvature_cont hq).neg.mul (speed_cont hq))
    (fun _ hu => speed_deriv hq hu) ht
  constructor
  · have he (u : ℝ) (hu : u ∈ Ici (0:ℝ)) :
        derivWithin (fun z => invLobe q z / 2) (Ici 0) u = speed q u / 2 :=
      ((LobeFamily.within_right (invLobe_cont hq) (speed_cont hq)
        (fun _ hv => invLobe_deriv hq hv) hu).div_const 2).derivWithin
          (uniqueDiffOn_Ici (0:ℝ) u hu)
    have h₂ : HasDerivWithinAt (derivWithin (fun z => invLobe q z / 2) (Ici 0))
        (-curvature q t * speed q t / 2) (Ici 0) t := (hd.div_const 2).congr he (he t ht)
    rw [h₂.derivWithin (uniqueDiffOn_Ici (0:ℝ) t ht),he t ht]
    have hp := speed_pos hq t
    field_simp
  have hi := LobeFamily.within_right (invLobe_cont hq) (speed_cont hq)
    (fun _ hu => invLobe_deriv hq hu) ht
  have hx := (invLobe_spec hq t).1
  have h₂ := LobeFamily.within_right (profileSlope_cont hq) (slopeMean_cont hq).neg
    (fun _ hu => profileSlope_deriv hq hu) hx.1
  have h₃ := LobeFamily.within_right (slopeMean_cont hq) (slopeNext_cont hq).neg
    (fun _ hu => slopeMean_deriv hq hu) hx.1
  have hr : DifferentiableWithinAt ℝ (slopeRate q) (Ici 0) (invLobe q t) :=
    (h₃.div h₂ (profileSlope_pos hq hx).ne').differentiableWithinAt
  apply (((hr.hasDerivWithinAt.comp t hi
    (fun u _ => (invLobe_spec hq u).1.1)).mul hd).const_sub 1).congr_deriv
  simp only [Function.comp_apply,curvature]
  have hp := slope_positive_inverse hq t
  field_simp
  ring

theorem curvature_identity (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    DifferentiableAt ℝ (curvature q) t ∧
    deriv (curvature q) t = curvature q t * (1-curvature q t)
      - (1-curvature q t)^2 * (deriv (slopeRate q) (invLobe q t) / (slopeRate q (invLobe q t))^2) := by
  have hd := (curvature_identity_closed hq ht.le).2
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds (invLobe_inside hq ht).1)] at hd
  have h := hd.hasDerivAt (Ici_mem_nhds ht)
  exact ⟨h.differentiableAt,h.deriv⟩

/-- The estimate for h_D holds at the origin as a right derivative too. -/
private theorem slopeRate_bound_closed (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hx : x ∈ Ico 0 (rho q^2)) :
    LobeFamily.eta q * slopeRate q x ^ 2 ≤ derivWithin (slopeRate q) (Ici 0) x := by
  obtain ⟨r,hr,hd⟩ := (LobeFamily.shape_statement hq).2
  exact hd.doubled_bound (g := slopeRate q) (by constructor <;> linarith [hx.1,hx.2])

/-- Closed half-line estimate in the original coefficient η. -/
theorem curvature_deriv_closed (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 ≤ t) :
    derivWithin (curvature q) (Ici 0) t ≤ curvature q t * (1-curvature q t)
      - LobeFamily.eta q * (1-curvature q t)^2 := by
  rw [(curvature_identity_closed hq ht).2.derivWithin (uniqueDiffOn_Ici (0:ℝ) t ht),
    mul_comm (LobeFamily.eta q)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (sq_pos_of_pos (slope_positive_inverse hq t))).mpr
      (slopeRate_bound_closed hq (invLobe_range hq t))) (sq_nonneg _)) _

theorem curvature_deriv_full (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    DifferentiableAt ℝ (curvature q) t ∧
    deriv (curvature q) t ≤ curvature q t * (1-curvature q t)
      - LobeFamily.eta q * (1-curvature q t)^2 := by
  have he := curvature_deriv_closed hq ht.le
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at he
  exact ⟨(curvature_identity hq ht).1,he⟩

theorem curvature_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    DifferentiableAt ℝ (curvature q) t ∧
    deriv (curvature q) t ≤ curvature q t * (1-curvature q t)
      - tiltEta q * (1-curvature q t)^2 := by

  obtain ⟨hd,he⟩ := curvature_deriv_full hq ht
  exact ⟨hd, he.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (LobeFamily.eta_bounds hq).1 (sq_nonneg _)) _)⟩

/-- The manuscript uses Λ instead of 2Λ. -/
def manuscriptPhi (q t : ℝ) := phiLobe q t / √2

theorem manuscriptPhi_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    HasDerivAt (manuscriptPhi q) (-(curvature q t * manuscriptPhi q t / 2)) t := by
  apply ((phiLobe_deriv hq ht).div_const (√2)).congr_deriv
  unfold manuscriptPhi
  ring

def logPhi (q t : ℝ) := log (-deriv (manuscriptPhi q) t)

theorem logPhi_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    HasDerivAt (logPhi q) (deriv (curvature q) t / curvature q t - curvature q t / 2) t := by
  have hk := curvature_pos hq t
  have hp : 0 < manuscriptPhi q t := div_pos (phiLobe_pos hq t) (by positivity)
  have hd := (((curvature_deriv hq ht).1.hasDerivAt.mul
    (manuscriptPhi_deriv hq ht)).div_const 2).log (half_pos (mul_pos hk hp)).ne'
  have he : logPhi q =ᶠ[𝓝 t] fun x => log (curvature q x * manuscriptPhi q x / 2) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    rw [logPhi,(manuscriptPhi_deriv hq hx).deriv,neg_neg]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- The two explicit expressions on the right of the completed square. -/
theorem logPhi_square (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    deriv (logPhi q) t ≤
      1 - 3/2*curvature q t - theta q^2*(1-curvature q t)^2 / ((1-theta q)*curvature q t) ∧
    1 - 3/2*curvature q t - theta q^2*(1-curvature q t)^2 / ((1-theta q)*curvature q t) =
      1 - 2*theta q - (curvature q t-theta q)^2 / ((1-theta q)*curvature q t)
        - (1/2-theta q)*curvature q t := by
  obtain ⟨h₁,h₂⟩ := theta_range hq
  have hm : 0 < 1-theta q := by linarith
  have hk := curvature_pos hq t
  have he : theta q ^ 2 / (1-theta q) ≤ tiltEta q := by
    unfold tiltEta
    field_simp
    linarith
  have hh := (curvature_deriv hq ht).2.trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_right he (sq_nonneg (1-curvature q t))) _)
  constructor
  · rw [(logPhi_deriv hq ht).deriv]
    refine (sub_le_sub (div_le_div_of_nonneg_right hh hk.le) le_rfl).trans_eq ?_
    field_simp
    ring
  field_simp
  ring

theorem logPhi_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t)
    {γ : ℝ} (hγ : gammaLobe q ≤ γ) : deriv (logPhi q) t ≤ γ := by
  have hk := curvature_pos hq t
  have hm : 0 < 1-theta q := by linarith [(theta_range hq).2]
  have hp : 0 < 1/2-theta q := by linarith [(theta_range hq).2]
  obtain ⟨h₁,h₂⟩ := logPhi_square hq ht
  rw [h₂] at h₁
  exact h₁.trans ((sub_le_self _ (mul_pos hp hk).le).trans
    ((sub_le_self _ (by positivity)).trans hγ))

theorem curvature_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    deriv (curvature q) t ≤ curvature q t * gammaLobe q + (curvature q t)^2/2 := by
  have h := logPhi_bound hq ht (γ:=gammaLobe q) le_rfl
  rw [(logPhi_deriv hq ht).deriv,sub_le_iff_le_add,div_le_iff₀ (curvature_pos hq t)] at h
  linarith

def manuscriptPsi (q γ t : ℝ) := exp (-γ*t)*curvature q t*manuscriptPhi q t/2

theorem manuscriptPsi_eq (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) (γ : ℝ) :
    manuscriptPsi q γ t = -exp (-γ*t)*deriv (manuscriptPhi q) t := by
  rw [manuscriptPsi,(manuscriptPhi_deriv hq ht).deriv]
  ring

theorem manuscriptPsi_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (γ t : ℝ) :
    0 < manuscriptPsi q γ t := by
  have hp : 0 < manuscriptPhi q t := div_pos (phiLobe_pos hq t) (by positivity)
  exact half_pos (mul_pos (mul_pos (exp_pos _) (curvature_pos hq t)) hp)

/-- For every admissible γ the sign of ψ' is the sign of (log(-φ'))'−γ. -/
theorem manuscriptPsi_anti (hq : q ∈ Ioo (0:ℝ) (1/2)) {γ : ℝ} (hγ : gammaLobe q ≤ γ) :
    AntitoneOn (manuscriptPsi q γ) (Ici 0) := by
  have hc : Continuous (manuscriptPsi q γ) := by
    have hk := curvature_cont hq
    have hp := phiLobe_cont hq
    unfold manuscriptPsi manuscriptPhi
    fun_prop
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (manuscriptPsi q γ)
        (manuscriptPsi q γ t * (deriv (logPhi q) t - γ)) t := by
    have hk := curvature_pos hq t
    have ha := ((hasDerivAt_id' t).const_mul (-γ)).exp
    apply (((ha.mul (curvature_deriv hq ht).1.hasDerivAt).mul
      (manuscriptPhi_deriv hq ht)).div_const 2).congr_deriv
    simp only [Pi.mul_apply,manuscriptPsi,(logPhi_deriv hq ht).deriv]
    field_simp
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc.continuousOn
  · intro t ht
    rw [interior_Ici] at ht
    exact (hd t ht).differentiableAt.differentiableWithinAt
  intro t ht
  rw [interior_Ici] at ht
  rw [(hd t ht).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (manuscriptPsi_pos hq γ t).le
    (sub_nonpos.mpr (logPhi_bound hq ht hγ))

theorem psiLobe_anti (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    AntitoneOn (psiLobe q) (Ici 0) := by
  have h (t : ℝ) : psiLobe q t = manuscriptPsi q (gammaLobe q) t * √2 := by
    unfold psiLobe manuscriptPsi manuscriptPhi
    field_simp
  intro x hx y hy hxy
  rw [h,h]
  exact mul_le_mul_of_nonneg_right (manuscriptPsi_anti hq le_rfl hx hy hxy) (sqrt_nonneg _)

end Lp.Arc.Fourier
end
#print axioms Lp.Arc.Fourier.logPhi_square
#print axioms Lp.Arc.Fourier.manuscriptPsi_anti
#print axioms Lp.Arc.Fourier.psiLobe_anti