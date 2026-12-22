import Restore4Curvature
import FamilySlope

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}


namespace LobeFamily
variable {R : ℝ}

theorem rate_reciprocal (hq : q ∈ Ioo (0:ℝ) (1/2)) (hR : 0 ≤ R)
    (hf : ∀ x ∈ Icc 0 R, 0 < profileSlope q x) :
    (slopeRate q R)⁻¹ + eta q*R ≤ (slopeRate q 0)⁻¹ := by
  have h := slope_law hq hf
  let g := fun t => (slopeRate q t)⁻¹ + eta q*t
  have hc : ContinuousOn g (Icc 0 R) :=
    (h.hc.inv₀ fun _ ht => (h.hp _ ht).ne').add
      (continuous_const.mul continuous_id').continuousOn
  have ha : AntitoneOn g (Icc 0 R) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc
      (f' := fun t => -(deriv (slopeRate q) t)/(slopeRate q t)^2 + eta q) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have hp := h.hp _ (Ioo_subset_Icc_self ht)
      apply HasDerivAt.hasDerivWithinAt
      apply ((((slopeRate_deriv hq hf ht).1.hasDerivAt.inv hp.ne').add
        ((hasDerivAt_id' t).const_mul (eta q)))).congr_deriv
      ring
    intro t ht
    rw [interior_Icc] at ht
    have hp := h.hp _ (Ioo_subset_Icc_self ht)
    dsimp only
    rw [neg_div,neg_add_eq_sub,sub_nonpos,le_div_iff₀ (sq_pos_of_pos hp)]
    exact (slopeRate_deriv hq hf ht).2
  simpa only [g,mul_zero,add_zero] using
    ha (left_mem_Icc.mpr hR) (right_mem_Icc.mpr hR) hR

theorem slope_zero_exists (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ r : ℝ, 0 ≤ r ∧ profileSlope q r ≤ 0 := by
  by_contra! hn
  have hp := (eta_bounds hq).2.1
  have h₀ : 0 < slopeRate q 0 := (slope_law hq
    (R := 0) (fun x hx => hn x hx.1)).hp 0 ⟨le_rfl,le_rfl⟩
  let R := (slopeRate q 0)⁻¹ / eta q
  have hR : 0 < R := div_pos (inv_pos.mpr h₀) hp
  have hf : ∀ x ∈ Icc 0 R, 0 < profileSlope q x := fun _ hx => hn _ hx.1
  have h := rate_reciprocal hq hR.le hf
  have h₁ := inv_pos.mpr ((slope_law hq hf).hp R (right_mem_Icc.mpr hR.le))
  rw [show eta q*R=(slopeRate q 0)⁻¹ by exact mul_div_cancel₀ _ hp.ne'] at h
  linarith

theorem slope_first (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ R : ℝ, rho q^2 < R ∧ profileSlope q R = 0 ∧
      (∀ x ∈ Ico 0 R, 0 < profileSlope q x) ∧ deriv (profileSlope q) R < 0 := by
  obtain ⟨r,hr,hf⟩ := slope_zero_exists hq
  have hi : ∃ u ∈ Icc (0:ℝ) r, profileSlope q u = 0 := by
    apply intermediate_value_Icc' hr (profileSlope_cont hq).continuousOn
    rw [profileSlope_zero hq]
    exact ⟨hf,by norm_num⟩
  let S := Icc (0:ℝ) r ∩ {x | profileSlope q x = 0}
  have hs : S.Nonempty := by
    obtain ⟨u,hu,he⟩ := hi
    exact ⟨u,hu,he⟩
  have hc : IsCompact S := isCompact_Icc.inter_right
    (isClosed_eq (profileSlope_cont hq) continuous_const)
  obtain ⟨R,hR,hmin⟩ := hc.exists_isMinOn hs (continuousOn_id' S)
  have he : profileSlope q R = 0 := hR.2
  have hR₁ : rho q^2 < R := lt_of_not_ge
    fun h => (profileSlope_pos hq ⟨hR.1.1,h⟩).ne' he
  have hR₀ := (sq_nonneg _).trans_lt hR₁
  have hp : ∀ x ∈ Ico 0 R, 0 < profileSlope q x := by
    intro x hx
    by_contra! he'
    have hh := intermediate_value_Icc' hx.1 (profileSlope_cont hq).continuousOn
    obtain ⟨w,hw,hw'⟩ := hh (show (0:ℝ) ∈ Icc (profileSlope q x) (profileSlope q 0) from
      ⟨he',by rw [profileSlope_zero hq]; norm_num⟩)
    have h₀ : R ≤ w := hmin <| show w ∈ S from
      ⟨⟨hw.1,hw.2.trans (hx.2.le.trans hR.1.2)⟩,hw'⟩
    exact hx.2.not_ge (h₀.trans hw.2)
  refine ⟨R,hR₁,he,hp,?_⟩
  rw [(profileSlope_deriv hq hR₀).deriv]
  exact neg_lt_zero.mpr (profileSlope_mean_pos hq hR₀.le hp)

theorem strict_open {G : ℝ → ℝ}
    (h : ∀ r : ℝ, r < R → StrictConvexOn ℝ (Icc 0 r) G ∧ StrictMonoOn G (Icc 0 r)) :
    StrictConvexOn ℝ (Ico 0 R) G ∧ StrictMonoOn G (Ico 0 R) := by
  constructor
  · refine ⟨convex_Ico _ _,?_⟩
    intro x hx y hy
    exact (h (max x y) (max_lt hx.2 hy.2)).1.2 ⟨hx.1,le_max_left _ _⟩
      ⟨hy.1,le_max_right _ _⟩
  intro x hx y hy hxy
  exact (h y hy.2).2 ⟨hx.1,hxy.le⟩ ⟨hy.1,le_rfl⟩ hxy

private theorem recover_scale {A B : ℝ → ℝ} (he : ∀ t, A t = 2*B (2*t))
    (hh : StrictMonoOn A (Ico 0 (R/2)) ∧ StrictConvexOn ℝ (Ico 0 (R/2)) A) :
    StrictConvexOn ℝ (Ico 0 R) B ∧ StrictMonoOn B (Ico 0 R) := by
  have hv {z : ℝ} (hz : z ∈ Ico 0 R) : z/2 ∈ Ico 0 (R/2) :=
    ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have he' (t : ℝ) : A (t/2) = 2*B t := by rw [he,mul_div_cancel₀ _ two_ne_zero]
  refine ⟨⟨convex_Ico _ _,?_⟩,?_⟩
  · intro x hx y hy hxy a b ha hb hab
    have ht := hh.2.2 (hv hx) (hv hy) (show x/2 ≠ y/2 from fun h => hxy (by linarith)) ha hb hab
    simp only [smul_eq_mul] at ht ⊢
    rw [show a*(x/2)+b*(y/2)=(a*x+b*y)/2 by ring, he',he',he'] at ht
    linarith only [ht]
  intro x hx y hy hxy
  have ht := hh.1 (hv hx) (hv hy) (by linarith)
  rw [he',he'] at ht
  linarith only [ht]

theorem profile_hazard (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictConvexOn ℝ (Ico (0:ℝ) (rho q^2)) (hazard q) ∧
    StrictMonoOn (hazard q) (Ico (0:ℝ) (rho q^2)) ∧
    ∀ x ∈ Ioo (0:ℝ) (rho q^2), theta q*(hazard q x)^2 ≤ deriv (hazard q) x := by
  have he (t : ℝ) : FirstContact.h q 0 t = 2*hazard q (2*t) := by
    rw [FirstContact.h_H hq,D,H,hazard,mul_div_assoc]
  have hs := recover_scale he (FirstContact.H_strict hq)
  refine ⟨hs.1,hs.2,?_⟩
  intro x hx
  rw [(hazard_deriv hq hx).deriv]
  have hx' := Ioo_subset_Ico_self hx
  linarith only [mul_le_mul_of_nonneg_left (mix_ratio hq hx') (hazard_pos hq hx').le]

theorem slope_hazard (hq : q ∈ Ioo (0:ℝ) (1/2)) (hf : ∀ u ∈ Ico 0 R, 0 < profileSlope q u) :
    StrictConvexOn ℝ (Ico 0 R) (slopeRate q) ∧ StrictMonoOn (slopeRate q) (Ico 0 R) ∧
    ∀ x ∈ Ioo (0:ℝ) R, eta q*(slopeRate q x)^2 ≤ deriv (slopeRate q) x := by
  have hf' (r : ℝ) (hr : r < R) (x : ℝ) (hx : x ∈ Icc 0 r) :=
    hf x ⟨hx.1,hx.2.trans_lt hr⟩
  have hpos (t : ℝ) (ht : t ∈ Ico 0 (R/2)) : 0 < D q t :=
    mul_pos two_pos (hf _ ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have he (x : ℝ) : FirstContact.h q 1 x = 2*slopeRate q (2*x) := by
    rw [FirstContact.h_D hq]
    have he : (∫ v, v^2 * D q (v^2*x) ∂law q) = 4*slopeMean q (2*x) := by
      rw [expectation hq,slopeMean]
      simp_rw [D,slopeTerm,show ∀ v : ℝ, v^2*(2*x) = 2*(v^2*x) from fun _ => by ring,
        show ∀ v z : ℝ, v^2*(2*z) = 2*(v^2*z) from fun _ _ => by ring,integral_const_mul]
      ring
    rw [he,D,mul_div_mul_comm,show (4:ℝ)/2=2 by norm_num,slopeRate]
  have hs := recover_scale he (FirstContact.D_strict hq hpos)
  refine ⟨hs.1,hs.2,?_⟩
  intro x hx
  obtain ⟨r,hxr,hr⟩ := exists_between hx.2
  exact (slopeRate_deriv hq (hf' r hr) ⟨hx.1,hxr⟩).2

end LobeFamily

end Lp.Arc.Fourier
end

#print axioms Lp.Arc.Fourier.LobeFamily.slope_first
#print axioms Lp.Arc.Fourier.LobeFamily.profile_hazard
#print axioms Lp.Arc.Fourier.LobeFamily.slope_hazard
