import StrictTrapezoid

noncomputable section
open Set Real MeasureTheory
namespace Lp.Radial
variable {G : ℝ → ℝ} {a t : ℝ}

def cap (G : ℝ → ℝ) (a t : ℝ) :=
  (∫ x in (t-a)..(t+a), G (x^2)) -
    (∫ u in (t-a)^2..(t+a)^2, G u) / (2*t)

theorem moving {f g : ℝ → ℝ} {df dg : ℝ} (hc : Continuous G)
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun y => ∫ u in f y..g y, G u) (G (g t)*dg-G (f t)*df) t := by
  have h (x : ℝ) : HasDerivAt (fun y => ∫ u in (0:ℝ)..y, G u) (G x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : (fun y => ∫ u in f y..g y, G u) = fun y =>
      (∫ u in (0:ℝ)..g y, G u) - ∫ u in (0:ℝ)..f y, G u := by
    ext y
    rw [eq_sub_iff_add_eq,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  rw [he]
  exact ((h _).comp t hg).sub ((h _).comp t hf)

theorem cap_strict (hc : Continuous G) (hv : StrictConvexOn ℝ (Ici 0) G)
    (ha : 0 < a) : StrictAntiOn (cap G a) (Ioi 0) := by
  have hd (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) := by
    have ht' : 0 < t := ht
    have hl := (hasDerivAt_id' t).sub_const a
    have hr := (hasDerivAt_id' t).add_const a
    exact (moving (G := fun x => G (x^2)) (by fun_prop) hl hr).sub
      ((moving hc (hl.pow 2) (hr.pow 2)).div ((hasDerivAt_id' t).const_mul 2) (by positivity))
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro x hx
  have hx' : 0 < x := hx
  have h := strict_trapezoid hc hv (sq_nonneg (x-a)) (show (x-a)^2 < (x+a)^2 by
    nlinarith only [mul_pos hx' ha])
  have he : deriv (cap G a) x = _ := (hd x hx).deriv
  change deriv (cap G a) x < 0
  rw [he]
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp
  linarith only [h]

end Lp.Radial
end
