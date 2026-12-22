import FamilyLaw
import FamilyPower

/-! # The full first-lobe shape statement in the manuscript variable y = t²/2 -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Arc.Fourier.LobeFamily

variable {q R : ℝ}

structure Shape (F g : ℝ → ℝ) (R c : ℝ) : Prop where
  zero : F R = 0
  positive : ∀ y ∈ Ico 0 R, 0 < F y
  log_deriv : ∀ y ∈ Ico 0 R, HasDerivWithinAt (fun x => -log (F x)) (g y) (Ici 0) y
  increasing : StrictMonoOn g (Ico 0 R)
  convex : StrictConvexOn ℝ (Ico 0 R) g
  differential : ∀ y ∈ Ico 0 R, ∃ d, HasDerivWithinAt g d (Ici 0) y ∧ c*(g y)^2 ≤ d

private theorem double_ico {x : ℝ} (hx : x ∈ Ico 0 (R/2)) : 2*x ∈ Ico 0 R :=
  ⟨by linarith [hx.1],by linarith [hx.2]⟩

private theorem double_ici : MapsTo (fun x : ℝ => 2*x) (Ici 0) (Ici 0) :=
  fun _ hx => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hx

private theorem scale_shape {F g : ℝ → ℝ} {c : ℝ}
    (hz : F (R/2) = 0) (hp : ∀ y ∈ Ico 0 (R/2), 0 < F y)
    (hd : ∀ y ∈ Ico 0 (R/2),
      HasDerivWithinAt (fun x => -log (F x)) (2*g (2*y)) (Ici 0) y)
    (hm : StrictMonoOn g (Ico 0 R)) (hc : StrictConvexOn ℝ (Ico 0 R) g)
    (h₀ : HasDerivWithinAt g (c*(g 0)^2) (Ici 0) 0)
    (hg : ∀ y ∈ Ioo 0 R, DifferentiableAt ℝ g y ∧ c*(g y)^2 ≤ deriv g y) :
    Shape F (fun y => 2*g (2*y)) (R/2) c := by
  refine ⟨hz,hp,hd,?_,⟨convex_Ico _ _,?_⟩,?_⟩
  · intro x hx y hy hxy
    exact mul_lt_mul_of_pos_left (hm (double_ico hx) (double_ico hy)
      (mul_lt_mul_of_pos_left hxy two_pos)) two_pos
  · intro x hx y hy hxy a b ha hb hab
    have h := hc.2 (double_ico hx) (double_ico hy)
      (show 2*x ≠ 2*y by intro he; apply hxy; linarith) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    rw [show 2*(a*x+b*y) = a*(2*x)+b*(2*y) by ring]
    linarith only [h]
  intro y hy
  obtain ⟨hy₁,hy₂⟩ := double_ico hy
  have h : ∃ d, HasDerivWithinAt g d (Ici 0) (2*y) ∧ c*(g (2*y))^2 ≤ d := by
    rcases hy₁.eq_or_lt with he|he
    · rw [← he]
      exact ⟨_,h₀,le_rfl⟩
    have ha := hg _ ⟨he,hy₂⟩
    exact ⟨_,ha.1.hasDerivAt.hasDerivWithinAt,ha.2⟩
  obtain ⟨d,hd,hc⟩ := h
  have he := hd.comp y (h := fun t => 2*t) ((hasDerivAt_id' y).const_mul 2).hasDerivWithinAt
    double_ici
  exact ⟨_,he.const_mul 2,by linarith only [hc]⟩

def hH (q y : ℝ) := 2*hazard q (2*y)
def hD (q y : ℝ) := 2*slopeRate q (2*y)

theorem H_shape (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Shape (H q) (hH q) (rho q^2/2) (theta q) := by
  obtain ⟨_,_,hc,hm,hg,_⟩ := fourshape hq
  have hp (y : ℝ) (hy : y ∈ Ico 0 (rho q^2/2)) : 0 < H q y :=
    profile_pos hq (double_ico hy)
  refine scale_shape ?_ hp ?_ hm hc (hazard_origin hq).1
    (fun y hy => ⟨(hazard_deriv hq hy).differentiableAt,hg y hy⟩)
  · rw [H,mul_div_cancel₀ _ two_ne_zero,profile_end hq]
  intro y hy
  have h := H_deriv hq hy.1
  rw [← D_expectation hq] at h
  apply (h.log (hp y hy).ne').neg.congr_deriv
  unfold H D hazard
  ring

theorem D_shape (hq : q ∈ Ioo (0:ℝ) (1/2)) (he : profileSlope q R = 0)
    (hp : ∀ x ∈ Ico 0 R, 0 < profileSlope q x) :
    Shape (D q) (hD q) (R/2) (eta q) := by
  obtain ⟨hc,hm,hg⟩ := slope_hazard hq hp
  have hp' (y : ℝ) (hy : y ∈ Ico 0 (R/2)) : 0 < D q y :=
    mul_pos two_pos (hp _ (double_ico hy))
  refine scale_shape ?_ hp' ?_ hm hc (hazard_origin hq).2 ?_
  · rw [D,mul_div_cancel₀ _ two_ne_zero,he,mul_zero]
  · intro y hy
    have h := within_right (profileSlope_cont hq) (slopeMean_cont hq).neg
      (fun _ ht => profileSlope_deriv hq ht) (double_ico hy).1
    have hd := h.comp y (h := fun t => 2*t)
      ((hasDerivAt_id' y).const_mul 2).hasDerivWithinAt double_ici
    apply (((hd.const_mul 2).log (hp' y hy).ne').neg).congr_deriv
    simp only [Function.comp_apply,slopeRate]
    ring
  intro y hy
  exact ⟨((slopeMean_deriv hq hy.1).fun_div (profileSlope_deriv hq hy.1)
    (hp _ (Ioo_subset_Ico_self hy)).ne').differentiableAt,hg y hy⟩

theorem shape_statement (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Shape (H q) (hH q) (rho q^2/2) (theta q) ∧
    ∃ yD, rho q^2/2 < yD ∧ Shape (D q) (hD q) yD (eta q) := by
  obtain ⟨_,_,_,_,_,r,hr,he,hp,_⟩ := fourshape hq
  exact ⟨H_shape hq, r/2, by linarith, D_shape hq he hp⟩

/-- Transport the differential bound in y to the squared-frequency coordinate. -/
theorem Shape.doubled_bound {F g : ℝ → ℝ} {c r x : ℝ}
    (h : Shape F (fun y => 2*g (2*y)) r c) (hx : x/2 ∈ Ico 0 r) :
    c*(g x)^2 ≤ derivWithin g (Ici 0) x := by
  have hx₀ : 0 ≤ x := by linarith [hx.1]
  obtain ⟨d,hd,hl⟩ := h.differential _ hx
  have hc := hd.comp x (h := fun t => t/2) ((hasDerivAt_id' x).div_const 2).hasDerivWithinAt
    (show MapsTo (fun t : ℝ => t/2) (Ici 0) (Ici 0) from
      fun t ht => show (0:ℝ) ≤ t/2 from div_nonneg (show 0 ≤ t from ht) zero_le_two)
  have he : HasDerivWithinAt g (d*(1/2)/2) (Ici 0) x := by
    simpa only [Function.comp_def,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0),
      mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using (hc.div_const 2)
  rw [he.derivWithin (uniqueDiffOn_Ici _ _ hx₀)]
  rw [mul_div_cancel₀ _ two_ne_zero] at hl
  linarith only [hl]

theorem manuscript_hazard (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictConvexOn ℝ (Ico 0 (rho q^2)) (hazard q) ∧
    StrictMonoOn (hazard q) (Ico 0 (rho q^2)) := by
  have hh := (shape_statement hq).1
  exact rescale_strict (A := hH q) (fun _ => rfl) ⟨hh.increasing,hh.convex⟩

theorem manuscript_potential (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ConvexOn ℝ (Ioo (0:ℝ) (rho q ^ 2)) (potential q) :=
  potential_of_convex hq (manuscript_hazard hq).1.convexOn

end Lp.Arc.Fourier.LobeFamily
end

#print axioms Lp.Arc.Fourier.LobeFamily.shape_statement
