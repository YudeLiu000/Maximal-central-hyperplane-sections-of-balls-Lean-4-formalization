import LobeReduction

/-! # From a boundary estimate to the first-lobe envelope

The first-contact inequality gives h_H ≥ 1 and transports the estimate at ρ to the tail. -/

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail

variable {q s t : ℝ}

private theorem cos_quadratic (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have he := Real.cos_two_mul' (x/2)
  rw [show 2*(x/2) = x by ring] at he
  linarith [Real.sin_sq_add_cos_sq (x/2), Real.sin_sq_le_sq (x := x/2)]

private theorem sin_cubic {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hd (t : ℝ) : HasDerivAt (fun u => Real.sin u - (u - u ^ 3 / 6))
      (Real.cos t - (1 - t ^ 2 / 2)) t := by
    convert (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).sub
      (((hasDerivAt_id' t).pow 3).div_const 6)) using 1
    norm_num
    ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ => sub_nonneg.mpr (cos_quadratic t))
  exact sub_nonneg.mp (by simpa using hm left_mem_Ici (mem_Ici.mpr hx) hx)

theorem cos_quartic (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hx := abs_nonneg x
  have hs := mul_le_mul_of_nonneg_left (sin_cubic (div_nonneg hx two_pos.le)) hx
  have hc := Real.cos_two_mul' (|x|/2)
  rw [show 2 * (|x|/2) = |x| by ring, Real.cos_abs] at hc
  have h : Real.cos x ≤ 1 - |x| ^ 2 / 2 + |x| ^ 4 / 24 := by
    linarith [sq_nonneg (Real.sin (|x|/2) - |x|/2), Real.sin_sq_add_cos_sq (|x|/2)]
  rw [sq_abs, show |x| ^ 4 = x ^ 4 by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, pow_mul]] at h
  exact h

theorem chi_quartic (hq : q ∈ Ioo (0 : ℝ) (1/2)) (t : ℝ) :
    chi q t ≤ 1 - t ^ 2 / 2 + (1 - theta q) * t ^ 4 / 8 := by
  have hd := standard_density hq.1
  have hc : Continuous (fun x => Real.cos (t*x) * standard q x) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hd.cont
  have hi : Integrable (fun x => Real.cos (t*x) * standard q x) := by
    refine hd.integrable.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hd.pos _)]
    exact mul_le_of_le_one_left (hd.pos _).le (Real.abs_cos_le_one _)
  have ht := theta_moment hq.1
  have h4 : Integrable (fun x => x ^ 4 * standard q x) := by
    by_contra hn
    rw [integral_undef hn] at ht
    linarith [(theta_range hq).2]
  have h2 := hd.second_integrable.const_mul (t^2 / 2)
  have h4' := h4.const_mul (t^4 / 24)
  have hh : chi q t ≤ ∫ x, (standard q x - t ^ 2 / 2 * (x ^ 2 * standard q x)) +
      t ^ 4 / 24 * (x ^ 4 * standard q x) := by
    refine integral_mono hi ((hd.integrable.sub h2).add h4') (fun x => ?_)
    change Real.cos (t*x) * standard q x ≤
      standard q x - t ^ 2 / 2 * (x ^ 2 * standard q x) + t ^ 4 / 24 * (x ^ 4 * standard q x)
    linarith only [mul_le_mul_of_nonneg_right (cos_quartic (t*x)) (hd.pos x).le]
  have hsub : Integrable (fun x => standard q x - t ^ 2 / 2 * (x ^ 2 * standard q x)) :=
    hd.integrable.sub h2
  rw [integral_add hsub h4', integral_sub hd.integrable h2, hd.mass,
    integral_const_mul, hd.second, integral_const_mul] at hh
  rw [ht]
  linarith

private theorem local_lower (hq : q ∈ Ioo (0 : ℝ) (1/2)) {x : ℝ} (hx : 0 < x)
    (hxθ : x ≤ theta q) (hxr : x < rho q ^ 2) : 1/2 ≤ potential q x := by
  have hχ := chi_quartic hq (√x)
  rw [show √x ^ 4 = x ^ 2 by rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hx.le],
    Real.sq_sqrt hx.le] at hχ
  have hpos := (first_zero hq).1
  have hcp := (first_zero hq).2.2 _ (show √x ∈ Ioo (0 : ℝ) (rho q) from
    ⟨Real.sqrt_pos.mpr hx, (Real.sqrt_lt hx.le hpos.le).mpr hxr⟩)
  have hsmall : |-x/2| ≤ 1 := by
    rw [neg_div, abs_neg, abs_of_pos (half_pos hx)]
    linarith [(theta_range hq).2]
  have hb := (abs_le.mp (Real.exp_bound hsmall (by decide : 0 < 3))).1
  rw [neg_div, abs_neg, abs_of_pos (half_pos hx)] at hb
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  have hle : chi q (√x) ≤ exp (-(x / 2)) := by
    linarith only [hχ, hb, mul_le_mul_of_nonneg_right hxθ (sq_nonneg x),
      show 0 ≤ x ^ 3 by positivity]
  have hlog := Real.log_le_log hcp hle
  rw [Real.log_exp] at hlog
  apply (le_div_iff₀ hx).mpr
  linarith

private theorem secant_zero (hq : 0 < q)
    (hc : ConvexOn ℝ (Ioo 0 (rho q ^ 2)) (potential q))
    {x y : ℝ} (hx : 0 < x) (hy : y ∈ Ioo (0 : ℝ) (rho q ^ 2)) (hxy : x < y) :
    y * potential q x ≤ (y-x) * (1/2) + x * potential q y := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := ((tendsto_const_nhds (x := y)).sub ht).mul_const (potential q x)
  have hr := ((potential_limit hq).const_mul (y-x)).add
    (((tendsto_const_nhds (x := x)).sub ht).mul_const (potential q y))
  rw [sub_zero] at hl hr
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hx).filter_mono nhdsWithin_le_nhds]
    with t ht0 htx
  exact hc.secant_mono_aux1 ⟨ht0, htx.trans (hxy.trans hy.2)⟩ hy htx hxy

theorem potential_lower (hq : q ∈ Ioo (0 : ℝ) (1/2))
    (hc : ConvexOn ℝ (Ioo 0 (rho q ^ 2)) (potential q))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (rho q ^ 2)) : 1/2 ≤ potential q x := by
  let u := min (x/2) (theta q)
  have hu : 0 < u := lt_min (half_pos hx.1) (theta_range hq).1
  have hux : u < x := (min_le_left _ _).trans_lt (half_lt_self hx.1)
  have hb := local_lower hq hu (min_le_right _ _) (hux.trans hx.2)
  apply le_of_mul_le_mul_left _ hu
  linarith only [secant_zero hq.1 hc hu hx hux, mul_le_mul_of_nonneg_left hb hx.1.le]

theorem potential_mono (hq : q ∈ Ioo (0 : ℝ) (1/2))
    (hc : ConvexOn ℝ (Ioo 0 (rho q ^ 2)) (potential q)) :
    MonotoneOn (potential q) (Ioo 0 (rho q ^ 2)) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  apply le_of_mul_le_mul_left _ hx.1
  linarith only [secant_zero hq.1 hc hx.1 hy hxy,
    mul_le_mul_of_nonneg_left (potential_lower hq hc hx) (sub_nonneg.mpr hxy.le)]

theorem first_lobe_decay (hq : q ∈ Ioo (0 : ℝ) (1/2))
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < rho q) :
    chi q y ≤ chi q x * exp ((x ^ 2 - y ^ 2) / 2) := by
  have hy0 := hx.trans_le hxy
  have hx' : x ^ 2 ∈ Ioo (0 : ℝ) (rho q ^ 2) := ⟨by positivity, by nlinarith⟩
  have hy' : y ^ 2 ∈ Ioo (0 : ℝ) (rho q ^ 2) := ⟨by positivity, by nlinarith⟩
  have hp (t : ℝ) (ht : t ∈ Icc (x^2) (y^2)) : t ∈ Ico (0:ℝ) (rho q^2) :=
    ⟨hx'.1.le.trans ht.1,ht.2.trans_lt hy'.2⟩
  have h₀ : LobeFamily.FirstContact.h q 0 0 = 1 := by
    rw [LobeFamily.FirstContact.h_H hq]
    norm_num [LobeFamily.H,LobeFamily.D,profileSlope_zero hq,profile_zero hq.1]
  have hb (t : ℝ) (ht : t ∈ Ico (0:ℝ) (rho q^2)) :
      1/2 ≤ hazard q t := by
    have hu : t/2 ∈ Ico (0:ℝ) (rho q^2/2) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hm := (LobeFamily.FirstContact.H_strict hq).1.monotoneOn
      (left_mem_Ico.mpr (half_pos (sq_pos_of_pos (first_zero hq).1))) hu hu.1
    rw [h₀,LobeFamily.FirstContact.h_H hq,LobeFamily.H,LobeFamily.D,
      mul_div_cancel₀ _ two_ne_zero,mul_div_assoc] at hm
    unfold hazard
    linarith
  let g := fun t => Real.log (profile q t) + t/2
  have ha : AntitoneOn g (Icc (x^2) (y^2)) := by
    have hc' : ContinuousOn g (Icc (x^2) (y^2)) :=
      ((profile_cont hq.1).continuousOn.log (fun _ ht => (profile_pos hq (hp _ ht)).ne')).add
        (continuous_id'.div_const 2).continuousOn
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc'
      (f' := fun t => -hazard q t + 1/2)
    · intro t ht
      have hu := interior_subset ht
      have hd := (profile_deriv hq (hx'.1.trans_le hu.1)).log (profile_pos hq (hp _ hu)).ne'
      unfold hazard
      rw [← neg_div]
      exact (hd.add ((hasDerivAt_id' t).div_const 2)).hasDerivWithinAt
    intro t ht
    linarith only [hb t (hp _ (interior_subset ht))]
  have hxy' := pow_le_pow_left₀ hx.le hxy 2
  have hlog := ha (left_mem_Icc.mpr hxy') (right_mem_Icc.mpr hxy') hxy'
  unfold g profile at hlog
  rw [Real.sqrt_sq hx.le,Real.sqrt_sq hy0.le] at hlog
  have hh := Real.exp_le_exp.mpr (show Real.log (chi q y) ≤
      Real.log (chi q x)+(x^2-y^2)/2 from by linarith)
  rw [Real.exp_add, Real.exp_log ((first_zero hq).2.2 x ⟨hx,hxy.trans_lt hy⟩),
      Real.exp_log ((first_zero hq).2.2 y ⟨hy0,hy⟩)] at hh
  exact hh

/-- Only the start of the tail t = ρ needs a separate bound. -/
def Boundary (q : ℝ) : Prop :=
  ∀ s ∈ Ioo (0 : ℝ) 1,
    chi q (√s * rho q) ≤ (1-s) * exp (-s * (4/5 * (rho q ^ 2 / 2 - 1)))

theorem envelope_of_boundary (hq : q ∈ Ioo (0 : ℝ) (1/2))
    (hb : Boundary q)
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioi (rho q)) (hy : √s * t ≤ rho q) :
    |chi q (√s * t)| ≤ (1 - s) * exp (-s * Y (rho q) t) := by
  have hr := (first_zero hq).1
  have hs0 := hs.1
  have hs1 := sub_pos.mpr hs.2
  rcases hy.eq_or_lt with hy | hy
  · rw [hy, (first_zero hq).2.1, abs_zero]
    positivity
  have hx := mul_pos (Real.sqrt_pos.mpr hs0) hr
  have hxy := mul_lt_mul_of_pos_left (show rho q < t from ht) (Real.sqrt_pos.mpr hs0)
  have hpos := (first_zero hq).2.2 _ (show √s * t ∈ Ioo (0 : ℝ) (rho q) from
    ⟨hx.trans hxy, hy⟩)
  rw [abs_of_pos hpos]
  refine (first_lobe_decay hq hx hxy.le hy).trans ?_
  refine (mul_le_mul_of_nonneg_right (hb s hs) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hs1.le
  rw [mul_pow, mul_pow, Real.sq_sqrt hs0.le]
  unfold Y
  linarith only [mul_le_mul_of_nonneg_left
    (min_le_left (t ^ 2 / 2 - rho q ^ 2 / 2 + 4 / 5 * (rho q ^ 2 / 2 - 1)) 3) hs0.le]

structure BoundaryEstimates (m : ℕ) (q : ℝ) : Prop where
  potential_convex : ConvexOn ℝ (Ioo 0 (rho q ^ 2)) (potential q)
  strict : StrictConvexOn ℝ (Icc (coord m (theta q) 1) (coord m (theta q) 0))
    (major q (rho q) (theta q))
  oscillation : ∀ t ∈ Ioi (rho q), |chi q t| ≤ lam
  boundary : Boundary q
  mgf : ∀ u : ℝ, 0 < u → expectation q (rho q)
    (fun t => exp (-u * Y (rho q) t)) ≤ mgfBound (theta q) u

theorem BoundaryEstimates.estimates {m : ℕ}
    (h : BoundaryEstimates m q) (hq : q ∈ Ioo (0 : ℝ) (1/2)) : LobeEstimates m q where
  potential_convex := h.potential_convex
  strict := h.strict
  oscillation := h.oscillation
  envelope := fun _ hs _ ht hy => envelope_of_boundary hq h.boundary hs ht hy
  mgf := h.mgf

theorem chord_boundary {n : ℕ} {p : ℝ} (hn : 4 ≤ n) (hp : 2 < p)
    (h : BoundaryEstimates (n - 2) (1/p)) :
    ∃ m θ C P R B J, ChordEstimates n (fun s => sectionVol p (arc n s)) m θ C P R B J := by
  have hq : 1/p ∈ Ioo (0 : ℝ) (1/2) :=
    ⟨one_div_pos.mpr (by linarith), one_div_lt_one_div_of_lt two_pos hp⟩
  exact chord_reduced hn hp (h.estimates hq)

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.chord_boundary
