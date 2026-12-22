import QOrder
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Lp.Width

/-- The operator used above is exactly convolution by the characteristic
function of the closed interval, without a normalizing constant. -/
theorem box_indicator (f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    box t f x =
    ∫ u : ℝ, Set.indicator (Icc (-t) t) (fun _ => (1:ℝ)) u * f (x-u) := by
  have he : (fun u : ℝ => Set.indicator (Icc (-t) t) (fun _ => (1:ℝ)) u * f (x-u)) =
      Set.indicator (Icc (-t) t) (fun u => f (x-u)) := by
    funext u
    by_cases hu : u ∈ Icc (-t) t <;> simp [hu]
  unfold box
  rw [he, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show -t ≤ t by linarith),
    intervalIntegral.integral_comp_sub_left, sub_neg_eq_add]

/-- A positive even input with negative derivative on (0,∞) keeps these
three properties under convolution with any positive-width interval. -/
structure DecreasingProfile (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  even : ∀ x, f (-x) = f x
  nonneg : ∀ x, 0 ≤ f x
  negative : ∀ x : ℝ, 0 < x → deriv f x < 0

namespace DecreasingProfile
variable {f : ℝ → ℝ} (h : DecreasingProfile f)
include h

theorem strict : StrictAntiOn f (Ici (0 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) h.cont.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  exact h.negative x hx

theorem abs_eq (x : ℝ) : f |x| = f x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, h.even]

theorem positive (x : ℝ) : 0 < f x := by
  rw [← h.abs_eq x]
  exact (h.nonneg (|x|+1)).trans_lt (h.strict (abs_nonneg x)
    (show 0 ≤ |x|+1 by positivity) (by linarith))

theorem convolve {t : ℝ} (ht : 0 < t) : DecreasingProfile (box t f) := by
  refine ⟨continuous_box h.cont t, even_box h.even t, ?_, ?_⟩
  · intro x
    exact intervalIntegral.integral_nonneg (show x-t ≤ x+t by linarith) (fun y _ => h.nonneg y)
  intro x hx
  rw [(hasDeriv_box h.cont t x).deriv, sub_neg, ← h.abs_eq (x-t)]
  exact h.strict (abs_nonneg (x-t)) (add_pos hx ht).le (abs_lt.mpr ⟨by linarith, by linarith⟩)

theorem iterate {ts : List ℝ} (hp : ∀ x ∈ ts, 0 < x) : DecreasingProfile (boxes ts f) := by
  induction ts with
  | nil => exact h
  | cons t ts ih =>
    exact (ih (fun x hx => hp x (by simp [hx]))).convolve (hp t (by simp))

end DecreasingProfile

theorem radial_profile {R c : ℝ} {k : ℕ} {ts : List ℝ}
    (hR : 0 < R) (hc : 0 < c) (hk : 2 ≤ k) (he : Even k) (hp : ∀ x ∈ ts, 0 < x) :
    DecreasingProfile (boxes ts (radialMarginal R c k)) := by
  rw [marginal_eq]
  have ha : 0 < (R ^ k)⁻¹ := by positivity
  refine DecreasingProfile.iterate ?_ hp
  refine ⟨(initial_smooth ha hk he c).cont, ?_,
    fun x => mul_nonneg hc.le (tail_nonneg _ _ x), ?_⟩
  · intro x
    simp only [initialF, tail, abs_neg]
  intro x hx
  rw [initial_deriv ha hk he]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (mul_pos hx (Real.exp_pos _))
/-! ### The value at the origin and the sign of a width derivative -/

/-- The manuscript's H, as a function of the complete list of half-widths. -/
def originH (f : ℝ → ℝ) (ts : List ℝ) : ℝ := -(deriv (deriv (boxes ts f)) 0) / 2

theorem originH_perm {f : ℝ → ℝ} (hf : Continuous f) {xs ys : List ℝ} (hp : xs.Perm ys) :
    originH f xs = originH f ys := by
  unfold originH
  rw [boxes_perm hf hp]

theorem radial_smooth {R : ℝ} {k : ℕ}
    (hR : 0 < R) (hk : 2 ≤ k) (he : Even k) (c : ℝ) :
    Smooth2 (radialMarginal R c k) := by
  rw [marginal_eq]
  exact initial_smooth (by positivity) hk he c

theorem Smooth2.deriv_odd {f : ℝ → ℝ} (h : Smooth2 f) (he : ∀ x, f (-x) = f x) (x : ℝ) :
    deriv f (-x) = -deriv f x := by
  have hd := (h.d (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg
  have heq : (fun t => f (-t)) = f := funext he
  simp only [Function.comp_def, heq, mul_neg, mul_one] at hd
  have ha := hd.deriv
  linarith

theorem originH_one {f : ℝ → ℝ} {ts : List ℝ} (h : Smooth2 (boxes ts f))
    (he : ∀ x, boxes ts f (-x) = boxes ts f x) (v : ℝ) :
    originH f (v :: ts) = -deriv (boxes ts f) v := by
  unfold originH
  rw [boxes, deriv_box_eq h.d h.cont1, (hasDeriv_box h.cont1 v 0).deriv, zero_add,
    zero_sub, h.deriv_odd he]
  ring

/-- Equation Hv35. -/
theorem originH_pair {f : ℝ → ℝ} {ts : List ℝ} (h : Smooth2 (boxes ts f))
    (he : ∀ x, boxes ts f (-x) = boxes ts f x) (v r : ℝ) :
    originH f (v :: r :: ts) = boxes ts f (r-v) - boxes ts f (r+v) := by
  rw [originH_one (ts := r :: ts) (h.convolve r) (even_box he r) v,
    boxes, (hasDeriv_box h.cont r v).deriv, neg_sub, show v-r = -(r-v) by ring, he,
    add_comm v r]

theorem hasDeriv_originH {f : ℝ → ℝ} {ts : List ℝ} (h : Smooth2 (boxes ts f))
    (he : ∀ x, boxes ts f (-x) = boxes ts f x) (v r : ℝ) :
    HasDerivAt (fun u => originH f (u :: r :: ts))
      (-deriv (boxes ts f) (r-v) - deriv (boxes ts f) (r+v)) v := by
  have h₁ := (h.d (r-v)).hasDerivAt.comp v ((hasDerivAt_id' v).const_sub r)
  have h₂ := (h.d (r+v)).hasDerivAt.comp v ((hasDerivAt_id' v).const_add r)
  simp_rw [originH_pair h he]
  simpa only [Function.comp_def, mul_neg, mul_one] using h₁.sub h₂

/-- In fact the width derivative is strictly positive even for v=r>0. -/
theorem originH_partial_pos {f : ℝ → ℝ} {ts : List ℝ} {v r : ℝ}
    (h : Smooth2 (boxes ts f)) (hp : DecreasingProfile (boxes ts f))
    (hv : 0 ≤ v) (hr : 0 < r) (hvr : v ≤ r) :
    0 < deriv (fun u => originH f (u :: r :: ts)) v := by
  rw [(hasDeriv_originH h hp.even v r).deriv]
  have h₁ : deriv (boxes ts f) (r-v) ≤ 0 := by
    rcases hvr.eq_or_lt with he | hh
    · rw [he, sub_self]
      have hd := h.deriv_odd hp.even 0
      rw [neg_zero] at hd
      linarith
    exact (hp.negative _ (sub_pos.mpr hh)).le
  have h₂ := hp.negative _ (add_pos_of_pos_of_nonneg hr hv)
  linarith

theorem radial_partial_pos {R c v r : ℝ} {k : ℕ} {ts : List ℝ}
    (hR : 0 < R) (hc : 0 < c) (hk : 2 ≤ k) (he : Even k)
    (hp : ∀ x ∈ ts, 0 < x) (hv : 0 ≤ v) (hr : 0 < r) (hvr : v ≤ r) :
    0 < deriv (fun u => originH (radialMarginal R c k) (u :: r :: ts)) v :=
  originH_partial_pos ((radial_smooth hR hk he c).iterate ts)
    (radial_profile hR hc hk he hp) hv hr hvr

/-- The same conclusion for any named slot, by permuting the widths. -/
theorem radial_partial_nonneg {R c v r : ℝ} {k : ℕ} {ts : List ℝ}
    (hR : 0 < R) (hc : 0 < c) (hk : 2 ≤ k) (he : Even k)
    (hp : ∀ x ∈ ts, 0 < x) (hv : 0 ≤ v) (hr : 0 < r) (hvr : v ≤ r)
    {widths : ℝ → List ℝ} (hperm : ∀ u, (widths u).Perm (u :: r :: ts)) :
    0 ≤ deriv (fun u => originH (radialMarginal R c k) (widths u)) v := by
  have heq := funext (fun u => originH_perm (radial_smooth hR hk he c).cont (hperm u))
  rw [heq]
  exact (radial_partial_pos hR hc hk he hp hv hr hvr).le

/-- The source expression for H agrees with the rectangle integral used
in Step 1. Its integrand is the negative derivative of the residual density. -/
theorem originH_rectangle {f : ℝ → ℝ} {ts : List ℝ}
    (h : Smooth2 (boxes ts f)) (he : ∀ x, boxes ts f (-x) = boxes ts f x)
    (v w z : ℝ) :
    originH f (v :: w :: z :: ts) =
      ∫ u in -w..w, ∫ r in -z..z, -(deriv (boxes ts f) (v-u-r)) := by
  have hres : Smooth2 (boxes (w :: z :: ts) f) := ((h.convolve z).convolve w)
  have he' : ∀ x, boxes (w :: z :: ts) f (-x) = boxes (w :: z :: ts) f x :=
    even_box (even_box he z) w
  have hx (u : ℝ) : (∫ r in -z..z, -(deriv (boxes ts f) (v-u-r))) =
      -box z (deriv (boxes ts f)) (v-u) := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left,
      sub_neg_eq_add, box]
  rw [originH_one hres he' v]
  simp_rw [hx]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left,
    sub_neg_eq_add, boxes, boxes, deriv_box_eq (h.convolve z).d (h.convolve z).cont1,
    deriv_box_eq h.d h.cont1, box]

/-- The exact identity from Step 1 when there are no additional yᵢ. -/
theorem two_widths_eq {R : ℝ} {k : ℕ} (hR : 0 < R) (hk : 2 ≤ k)
    (he : Even k) (c w z : ℝ) :
    z * deriv (fun u => originH (radialMarginal R c k) [w,u]) z -
    w * deriv (fun u => originH (radialMarginal R c k) [u,z]) w =
    (w^2-z^2) * c * (decay k (R ^ k)⁻¹ (w-z) - decay k (R ^ k)⁻¹ (w+z)) := by
  let F := radialMarginal R c k
  have h := radial_smooth hR hk he c
  have hf : ∀ x, F (-x) = F x := by
    intro x
    simp only [F, radialMarginal, abs_neg]
  have heq : (fun u => originH F [w,u]) = fun u => originH F [u,w] :=
    funext fun u => originH_perm h.cont (List.Perm.swap u w [])
  have hw := (hasDeriv_originH (f := F) (ts := []) h hf w z).deriv
  have hz := (hasDeriv_originH (f := F) (ts := []) h hf z w).deriv
  change z * deriv (fun u => originH F [w,u]) z - w * deriv (fun u => originH F [u,z]) w = _
  rw [heq, hw, hz, boxes, show z-w = -(w-z) by ring, show z+w = w+z by ring,
    h.deriv_odd hf]
  unfold F
  rw [marginal_eq, initial_deriv (show 0 < (R ^ k)⁻¹ by positivity) hk he]
  unfold integrand
  ring

def marginalPsi (R c : ℝ) (k : ℕ) (s : ℝ) := -deriv (radialMarginal R c k) s / s

theorem marginalPsi_value {R s : ℝ} {k : ℕ} (hR : 0 < R) (hk : 2 ≤ k)
    (he : Even k) (c : ℝ) (hs : 0 < s) :
    marginalPsi R c k s = c * Real.exp (-(s/R)^k) := by
  rw [marginalPsi,marginal_eq, initial_deriv (show 0 < (R ^ k)⁻¹ by positivity) hk he]
  change -(-c * (s * Real.exp (-(R^k)⁻¹ * s^k))) / s = _
  rw [show -(s/R)^k = -(R^k)⁻¹ * s^k by
    rw [div_pow,div_eq_mul_inv,neg_mul,mul_comm (s^k)],neg_mul c,neg_neg,
    ← mul_assoc,mul_comm c s,mul_assoc,mul_div_cancel_left₀ _ hs.ne']

theorem two_widths_psi {R w z : ℝ} {k : ℕ} (hR : 0 < R) (hk : 2 ≤ k)
    (he : Even k) (c : ℝ) (hz : 0 < z) (hw : z < w) :
    z * deriv (fun u => originH (radialMarginal R c k) [w,u]) z -
    w * deriv (fun u => originH (radialMarginal R c k) [u,z]) w =
    (w^2-z^2) * (marginalPsi R c k (w-z) - marginalPsi R c k (w+z)) := by
  let F := radialMarginal R c k
  have h := radial_smooth hR hk he c
  have hf : ∀ x, F (-x) = F x := by
    intro x
    simp only [F, radialMarginal, abs_neg]
  have heq : (fun u => originH F [w,u]) = fun u => originH F [u,w] :=
    funext fun u => originH_perm h.cont (List.Perm.swap u w [])
  have hw₁ := (hasDeriv_originH (f := F) (ts := []) h hf w z).deriv
  have hz₁ := (hasDeriv_originH (f := F) (ts := []) h hf z w).deriv
  change z * deriv (fun u => originH F [w,u]) z - w * deriv (fun u => originH F [u,z]) w = _
  rw [heq, hw₁, hz₁, boxes, show z-w = -(w-z) by ring, show z+w = w+z by ring,
    h.deriv_odd hf]
  have hsub := sub_pos.mpr hw
  have hadd := add_pos (hz.trans hw) hz
  unfold marginalPsi F
  field_simp
  ring

/-- The transfer inequality for two widths, requiring no assumption on
the sign of the large width's derivative. -/
theorem two_widths {R c w z : ℝ} {k : ℕ} (hR : 0 < R) (hc : 0 < c)
    (hk : 2 ≤ k) (he : Even k) (hz : 0 < z) (hw : z < w) :
    0 ≤ z * deriv (fun u => originH (radialMarginal R c k) [w,u]) z -
        w * deriv (fun u => originH (radialMarginal R c k) [u,z]) w := by
  rw [two_widths_psi hR hk he c hz hw, marginalPsi_value hR hk he c (sub_pos.mpr hw),
    marginalPsi_value hR hk he c (add_pos (hz.trans hw) hz)]
  have hdiff : 0 ≤ w^2-z^2 := sub_nonneg.mpr (pow_le_pow_left₀ hz.le hw.le 2)
  refine mul_nonneg hdiff (sub_nonneg.mpr (mul_le_mul_of_nonneg_left ?_ hc.le))
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hw.le) hR.le)
    (div_le_div_of_nonneg_right (by linarith) hR.le) k

/-- Equation transfer35 with the empty sum, including the positive part. -/
theorem two_widths_transfer {R c w z : ℝ} {k : ℕ} (hR : 0 < R) (hc : 0 < c)
    (hk : 2 ≤ k) (he : Even k) (hz : 0 < z) (hw : z < w) :
    w * max (-deriv (fun u => originH (radialMarginal R c k) [u,z]) w) 0 ≤
      z * deriv (fun u => originH (radialMarginal R c k) [w,u]) z -
      w * deriv (fun u => originH (radialMarginal R c k) [u,z]) w := by
  have hneg := two_widths hR hc hk he hz hw
  have hpos : 0 ≤ deriv (fun u => originH (radialMarginal R c k) [w,u]) z :=
    radial_partial_nonneg (ts := []) (widths := fun u => [w,u]) hR hc hk he
      (by simp) hz.le (hz.trans hw) hw.le (fun u => List.Perm.swap u w [])
  rcases le_total (-deriv (fun u => originH (radialMarginal R c k) [u,z]) w) 0 with h | h
  · rw [max_eq_right h, mul_zero]
    exact hneg
  rw [max_eq_left h]
  linarith only [mul_nonneg hz.le hpos]

end Lp.Width
end

#print axioms Lp.Width.radial_profile
#print axioms Lp.Width.radial_partial_pos
#print axioms Lp.Width.originH_rectangle
#print axioms Lp.Width.two_widths_transfer

