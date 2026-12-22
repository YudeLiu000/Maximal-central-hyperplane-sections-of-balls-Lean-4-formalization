import ChordRate

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}


/-! Inverse of minus log profile in squared-frequency coordinates.
The inverse is clamped to zero on the negative half line. -/

def invLobe (q t : ℝ) :=
  Function.invFunOn (profile q) (Icc 0 (rho q ^ 2)) (exp (-(max 0 t)))

def speed (q t : ℝ) := (hazard q (invLobe q t))⁻¹
def phiLobe (q t : ℝ) := √(speed q t)
def curvature (q t : ℝ) := 1 - slopeRate q (invLobe q t)*speed q t
def gammaLobe (q : ℝ) := 1-2*theta q
def psiLobe (q t : ℝ) := exp (-gammaLobe q*t) * curvature q t * phiLobe q t / 2

theorem gamma_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) : 0 < gammaLobe q :=
  by unfold gammaLobe; linarith [(theta_range hq).2]

theorem profile_end (hq : q ∈ Ioo (0:ℝ) (1/2)) : profile q (rho q ^ 2) = 0 := by
  rw [profile,sqrt_sq (first_zero hq).1.le,(first_zero hq).2.1]

theorem profile_strictAnti (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictAntiOn (profile q) (Icc 0 (rho q ^ 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (profile_cont hq.1).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(profile_deriv hq hx.1).deriv]
  exact neg_lt_zero.mpr (profileSlope_pos hq (Ioo_subset_Icc_self hx))

theorem invLobe_spec (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    invLobe q t ∈ Icc 0 (rho q ^ 2) ∧ profile q (invLobe q t) = exp (-(max 0 t)) := by
  apply Function.invFunOn_pos
  apply intermediate_value_Icc' (sq_nonneg _) (profile_cont hq.1).continuousOn
  rw [profile_end hq, profile_zero hq.1]
  exact ⟨(exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))⟩

theorem invLobe_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) : Continuous (invLobe q) := by
  let F := fun x : Icc (0:ℝ) (rho q^2) => profile q (x:ℝ)
  have hc : Continuous F := (profile_cont hq.1).comp continuous_subtype_val
  have hi : Function.Injective F :=
    fun x y he => Subtype.ext ((profile_strictAnti hq).injOn x.property y.property he)
  let G := fun t => (⟨invLobe q t,(invLobe_spec hq t).1⟩ : Icc (0:ℝ) (rho q^2))
  have hg : Continuous G := by
    apply (hc.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr
    change Continuous (fun t => profile q (invLobe q t))
    simp_rw [fun t => (invLobe_spec hq t).2]
    fun_prop
  exact continuous_subtype_val.comp hg

theorem invLobe_zero (hq : q ∈ Ioo (0:ℝ) (1/2)) : invLobe q 0 = 0 := by
  refine (profile_strictAnti hq).injOn (invLobe_spec hq 0).1
    (left_mem_Icc.mpr (sq_nonneg _)) ?_
  rw [(invLobe_spec hq 0).2,profile_zero hq.1,max_self,neg_zero,exp_zero]

theorem invLobe_range (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    invLobe q t ∈ Ico 0 (rho q ^ 2) := by
  have h := invLobe_spec hq t
  refine ⟨h.1.1,lt_of_le_of_ne h.1.2 ?_⟩
  intro he
  have ht := h.2
  rw [he,profile_end hq] at ht
  exact (exp_pos _).ne ht

theorem invLobe_mono (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictMonoOn (invLobe q) (Ici 0) := by
  intro x hx y hy h
  rw [← (profile_strictAnti hq).lt_iff_gt (invLobe_spec hq y).1 (invLobe_spec hq x).1,
    (invLobe_spec hq y).2,(invLobe_spec hq x).2,max_eq_right (show 0 ≤ x from hx),
    max_eq_right (show 0 ≤ y from hy)]
  exact Real.exp_lt_exp.mpr (neg_lt_neg h)

theorem invLobe_inside (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    invLobe q t ∈ Ioo (0:ℝ) (rho q ^ 2) := by
  refine ⟨?_,(invLobe_range hq t).2⟩
  exact (invLobe_zero hq).symm.trans_lt
    (invLobe_mono hq (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show t ∈ Ici (0:ℝ) from ht.le) ht)

theorem hazard_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ico (0:ℝ) (rho q ^ 2)) :
    0 < hazard q x :=
  div_pos (profileSlope_pos hq (Ico_subset_Icc_self hx)) (profile_pos hq hx)

theorem speed_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) : 0 < speed q t :=
  inv_pos.mpr (hazard_pos hq (invLobe_range hq t))

theorem phiLobe_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) : 0 < phiLobe q t :=
  sqrt_pos.mpr (speed_pos hq t)

theorem phi_sq (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) : (phiLobe q t)^2 = speed q t :=
  sq_sqrt (speed_pos hq t).le

theorem hazard_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) (rho q ^ 2)) :
    HasDerivAt (hazard q) (hazard q x * (hazard q x - slopeRate q x)) x := by
  have h₀ := profile_pos hq (Ioo_subset_Ico_self hx)
  have h₁ := profileSlope_pos hq (Ioo_subset_Icc_self hx)
  apply ((profileSlope_deriv hq hx.1).fun_div (profile_deriv hq hx.1) h₀.ne').congr_deriv
  unfold hazard slopeRate
  field_simp
  ring

theorem invLobe_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    HasDerivAt (invLobe q) (speed q t) t := by
  have hx := invLobe_inside hq ht
  have hp := profile_pos hq (Ioo_subset_Ico_self hx)
  have h : HasDerivAt (fun x => -log (profile q x)) (hazard q (invLobe q t)) (invLobe q t) :=
    by simpa only [neg_div,neg_neg,hazard] using ((profile_deriv hq hx.1).log hp.ne').neg
  apply HasDerivAt.of_local_left_inverse (invLobe_cont hq).continuousAt h
    (hazard_pos hq (invLobe_range hq t)).ne'
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [(invLobe_spec hq s).2,max_eq_right (show 0 ≤ s from le_of_lt hs),log_exp,neg_neg]

end Lp.Arc.Fourier
end

