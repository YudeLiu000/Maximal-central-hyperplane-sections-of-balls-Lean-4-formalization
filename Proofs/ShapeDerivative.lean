import WidthLaw

/-! Regularity in all interval widths. The shape and its two relevant
partial derivatives grow at most like the product of the other lengths. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Width
variable {ι X : Type*}
  {s : Finset ι} {F : ℝ → ℝ} {M w z : ℝ}

structure BoundedShape (F : ℝ → ℝ) (M : ℝ) : Prop where
  smooth : Smooth2 F
  even : ∀ t, F (-t) = F t
  nonneg : 0 ≤ M
  val : ∀ t, ‖F t‖ ≤ M
  slope : ∀ t, ‖deriv F t‖ ≤ M

def lengths (s : Finset ι) (y : ι → ℝ) := ∏ i ∈ s, 2 * |y i|

theorem lengths_nonneg (s : Finset ι) (y : ι → ℝ) : 0 ≤ lengths s y :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem boxes_even (h : ∀ t, F (-t) = F t) (l : List ℝ) (x : ℝ) :
    boxes l F (-x) = boxes l F x := by
  induction l generalizing x with
  | nil => exact h x
  | cons a l ih =>
    simp only [boxes, box]
    rw [show -x-a = -(x+a) by ring, show -x+a = -(x-a) by ring,
      ← intervalIntegral.integral_comp_neg]
    simp_rw [ih]

theorem boxes_deriv (h : Smooth2 F) (l : List ℝ) :
    deriv (boxes l F) = boxes l (deriv F) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [boxes]
    rw [deriv_box_eq (h.iterate l).d (h.iterate l).cont1, ih]

theorem boxes_bound (h : ∀ t, ‖F t‖ ≤ M) (s : Finset ι) (y : ι → ℝ) (x : ℝ) :
    ‖boxes (widths s y) F x‖ ≤ M * lengths s y := by
  suffices he : ∀ l : List ι, ∀ u, ‖boxes (l.map y) F u‖ ≤
      M * (l.map (fun i => 2*|y i|)).prod by
    simpa [lengths,widths] using he s.toList x
  intro l
  induction l with
  | nil => simpa [boxes] using h
  | cons i l ih =>
    intro u
    simp only [List.map_cons,List.prod_cons,boxes,box]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => ih t)).trans_eq ?_
    rw [show u+y i-(u-y i) = 2*y i by ring, abs_mul, abs_of_pos two_pos]
    ring

def H (F : ℝ → ℝ) (w z : ℝ) (l : List ℝ) := originH F (w::z::l)
def motion (F : ℝ → ℝ) (w z : ℝ) (l : List ℝ) := z*partZ F w z l - w*partW F w z l

namespace BoundedShape
variable (h : BoundedShape F M)
include h

theorem eval (w z : ℝ) (l : List ℝ) :
    H F w z l = boxes l F (z-w) - boxes l F (z+w) :=
  originH_pair (h.smooth.iterate l) (boxes_even h.even l) _ _

theorem varies {w z : ℝ → ℝ} {w' z' t : ℝ} (l : List ℝ)
    (hw : HasDerivAt w w' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun r => H F (w r) (z r) l)
      (boxes l (deriv F) (z t - w t) * (z'-w') -
       boxes l (deriv F) (z t + w t) * (z'+w')) t := by
  have hd (u : ℝ) := ((h.smooth.iterate l).d u).hasDerivAt
  simp_rw [h.eval, ← boxes_deriv h.smooth]
  exact ((hd _).comp t (hz.sub hw)).sub ((hd _).comp t (hz.add hw))

theorem formulaW (w z : ℝ) (l : List ℝ) :
    partW F w z l = -boxes l (deriv F) (z-w) - boxes l (deriv F) (z+w) := by
  have hd := (h.varies l (hasDerivAt_id' w) (hasDerivAt_const w z)).deriv
  simpa [partW,H] using hd

theorem formulaZ (w z : ℝ) (l : List ℝ) :
    partZ F w z l = boxes l (deriv F) (z-w) - boxes l (deriv F) (z+w) := by
  have hd := (h.varies l (hasDerivAt_const z w) (hasDerivAt_id' z)).deriv
  simpa [partZ,H] using hd

theorem motion_swap (w z : ℝ) (l : List ℝ) : motion F z w l = -motion F w z l := by
  have he (v u : ℝ) : partW F v u l = partZ F u v l := by
    unfold partW partZ
    rw [funext (fun t => originH_perm h.smooth.cont (List.Perm.swap u t l))]
  rw [motion,motion,he,he]
  ring

theorem eval_bound (s : Finset ι) (y : ι → ℝ) (w z : ℝ) :
    ‖H F w z (widths s y)‖ ≤ 2 * M * lengths s y := by
  rw [h.eval, mul_assoc, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (boxes_bound h.val _ _ _) (boxes_bound h.val _ _ _))

/-- Supremum norm of the first derivative on the entire real line. -/
def slopeNorm (F : ℝ → ℝ) := ⨆ t : ℝ, ‖deriv F t‖

theorem slope_range (t : ℝ) : ‖deriv F t‖ ≤ slopeNorm F ∧ slopeNorm F ≤ M :=
  ⟨le_ciSup (f := fun x : ℝ => ‖deriv F x‖)
    ⟨M,by rintro _ ⟨x,rfl⟩;exact h.slope x⟩ t,ciSup_le h.slope⟩

theorem sharpW (s : Finset ι) (y : ι → ℝ) (w z : ℝ) :
    ‖partW F w z (widths s y)‖ ≤ 2 * slopeNorm F * lengths s y := by
  rw [h.formulaW, mul_assoc, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (boxes_bound (fun t => (h.slope_range t).1) _ _ _))
  rw [norm_neg]
  exact boxes_bound (fun t => (h.slope_range t).1) _ _ _

theorem sharpZ (s : Finset ι) (y : ι → ℝ) (w z : ℝ) :
    ‖partZ F w z (widths s y)‖ ≤ 2 * slopeNorm F * lengths s y := by
  rw [h.formulaZ, mul_assoc, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (boxes_bound (fun t => (h.slope_range t).1) _ _ _) (boxes_bound (fun t => (h.slope_range t).1) _ _ _))

theorem boundW (s : Finset ι) (y : ι → ℝ) (w z : ℝ) :
    ‖partW F w z (widths s y)‖ ≤ 2 * M * lengths s y := by
  exact (h.sharpW s y w z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.slope_range 0).2 two_pos.le) (lengths_nonneg s y))

theorem boundZ (s : Finset ι) (y : ι → ℝ) (w z : ℝ) :
    ‖partZ F w z (widths s y)‖ ≤ 2 * M * lengths s y := by
  exact (h.sharpZ s y w z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.slope_range 0).2 two_pos.le) (lengths_nonneg s y))

theorem bound_motion (s : Finset ι) (y : ι → ℝ) (w z : ℝ) :
    ‖motion F w z (widths s y)‖ ≤ (|z|+|w|)*(2*M*lengths s y) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,add_mul,Real.norm_eq_abs z,Real.norm_eq_abs w]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.boundZ _ _ _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (h.boundW _ _ _ _) (abs_nonneg _))
end BoundedShape

end Lp.Width
end
