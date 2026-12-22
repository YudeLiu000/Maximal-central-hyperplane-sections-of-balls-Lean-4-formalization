import FamilyShape

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}


namespace LobeFamily

private theorem inv_H (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hx : x ∈ Ico (0:ℝ) (rho q ^ 2)) : (hazard q x)⁻¹ ≤ 2 - theta q*x := by
  let g := fun t => (hazard q t)⁻¹ + theta q*t
  have hs : Icc 0 x ⊆ Ico 0 (rho q ^ 2) := fun _ ht => ⟨ht.1,ht.2.trans_lt hx.2⟩
  have hc : ContinuousOn g (Icc 0 x) :=
    (((hazard_cont hq).mono hs).inv₀ fun _ ht => (hazard_pos hq (hs ht)).ne').add
      (continuous_const.mul continuous_id').continuousOn
  have ha : AntitoneOn g (Icc 0 x) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc
      (f' := fun t => -(deriv (hazard q) t)/(hazard q t)^2 + theta q)
    · intro t ht
      rw [interior_Icc] at ht
      have h₁ : t ∈ Ioo (0:ℝ) (rho q ^ 2) := ⟨ht.1,ht.2.trans hx.2⟩
      have hp := hazard_pos hq (Ioo_subset_Ico_self h₁)
      apply HasDerivAt.hasDerivWithinAt
      apply ((((hazard_deriv hq h₁).differentiableAt.hasDerivAt.inv hp.ne').add
        ((hasDerivAt_id' t).const_mul (theta q)))).congr_deriv
      ring
    intro t ht
    rw [interior_Icc] at ht
    have h₁ : t ∈ Ioo (0:ℝ) (rho q ^ 2) := ⟨ht.1,ht.2.trans hx.2⟩
    have hp := hazard_pos hq (Ioo_subset_Ico_self h₁)
    rw [neg_div,neg_add_eq_sub,sub_nonpos,le_div_iff₀ (sq_pos_of_pos hp)]
    exact (profile_hazard hq).2.2 t h₁
  have h := ha (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1) hx.1
  have hz : g 0 = 2 := by
    unfold g
    rw [hazard,profileSlope_zero hq, profile_zero hq.1]
    norm_num
  rw [hz] at h
  exact le_sub_iff_add_le.mpr h

private theorem power_gap (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hx : x ∈ Ico (0:ℝ) (rho q ^ 2)) : 0 < 2 - theta q*x :=
  (inv_pos.mpr (hazard_pos hq hx)).trans_le (inv_H hq hx)

theorem power_lobe (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Icc 0 (rho q^2)) :
    profile q x ≤ (max 0 (1 - theta q*x/2))^(1/theta q) := by
  rcases hx.2.eq_or_lt with he|he
  · rw [he,profile_end hq]
    exact Real.rpow_nonneg (le_max_left _ _) _
  have ht := (theta_range hq).1
  have hs : Icc 0 x ⊆ Ico 0 (rho q^2) := fun _ hu => ⟨hu.1,hu.2.trans_lt he⟩
  have hp (u : ℝ) (hu : u ∈ Icc 0 x) : 0 < 1-theta q*u/2 := by
    linarith only [power_gap hq (hs hu)]
  let g := fun u => log (profile q u) - log (1-theta q*u/2)/theta q
  have hg : ContinuousOn g (Icc 0 x) :=
    ((profile_cont hq.1).continuousOn.log (fun _ hu => (profile_pos hq (hs hu)).ne')).sub
      (((show Continuous (fun u => 1-theta q*u/2) by fun_prop).continuousOn.log
        fun _ hu => (hp _ hu).ne').div_const _)
  have ha : AntitoneOn g (Icc 0 x) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hg
      (f' := fun u => (2-theta q*u)⁻¹-hazard q u) ?_ ?_
    · intro u hu
      have hu' := interior_subset hu
      rw [interior_Icc] at hu
      have hd := (profile_deriv hq hu.1).log (profile_pos hq (hs hu')).ne'
      have hd' := ((((hasDerivAt_id' u).const_mul (theta q)).div_const 2).const_sub 1).log
        (hp _ hu').ne'
      have h₀ := hp _ hu'
      have h₁ := power_gap hq (hs hu')
      apply HasDerivAt.hasDerivWithinAt
      apply (hd.sub (hd'.div_const (theta q))).congr_deriv
      dsimp only
      rw [hazard,neg_div]
      have ha := (profile_pos hq (hs hu')).ne'
      field_simp
      ring
    intro u hu
    have hu' := hs (interior_subset hu)
    exact sub_nonpos.mpr ((inv_le_inv₀ (power_gap hq hu') (inv_pos.mpr
      (hazard_pos hq hu'))).mpr (inv_H hq hu') |>.trans_eq (inv_inv _))
  have h := ha (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1) hx.1
  simp only [g,profile_zero hq.1,mul_zero,zero_div,sub_zero,log_one] at h
  have hv := hp x (right_mem_Icc.mpr hx.1)
  rw [max_eq_right hv.le,Real.rpow_def_of_pos hv,← Real.log_le_iff_le_exp
    (profile_pos hq ⟨hx.1,he⟩), one_div,← div_eq_mul_inv]
  exact sub_nonpos.mp h

theorem fourshape (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    tiltEta q ≤ eta q ∧
    (∀ x ∈ Icc 0 (rho q^2), profile q x ≤ (max 0 (1-theta q*x/2))^(1/theta q)) ∧
    StrictConvexOn ℝ (Ico (0:ℝ) (rho q^2)) (hazard q) ∧
    StrictMonoOn (hazard q) (Ico (0:ℝ) (rho q^2)) ∧
    (∀ x ∈ Ioo (0:ℝ) (rho q^2), theta q*(hazard q x)^2 ≤ deriv (hazard q) x) ∧
    ∃ R : ℝ, rho q^2 < R ∧ profileSlope q R = 0 ∧
      (∀ x ∈ Ico 0 R, 0 < profileSlope q x) ∧ deriv (profileSlope q) R < 0 ∧
      StrictConvexOn ℝ (Ico 0 R) (slopeRate q) ∧ StrictMonoOn (slopeRate q) (Ico 0 R) ∧
      ∀ x ∈ Ioo (0:ℝ) R, eta q*(slopeRate q x)^2 ≤ deriv (slopeRate q) x := by
  obtain ⟨R,hR,he,hp,hd⟩ := slope_first hq
  obtain ⟨ha,hb,hc⟩ := profile_hazard hq
  exact ⟨(eta_bounds hq).1,fun _ hx => power_lobe hq hx,ha,hb,hc,
    R,hR,he,hp,hd,slope_hazard hq hp⟩

end LobeFamily

end Lp.Arc.Fourier
end
