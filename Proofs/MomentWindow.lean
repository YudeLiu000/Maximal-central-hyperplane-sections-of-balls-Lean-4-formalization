import TailPair
import MirrorLobe

/-! §4.3. The two sharp intermediate bounds in the pairing window follow
by differentiating r₀ and B + r₀ on [5/9, 1]. -/
noncomputable section
open Set Real
namespace Lp.Arc.Fourier.Window
variable {k₀ q R : ℝ}

def B (a : ℝ) := 1/3 + 2*a
def r₀ (a : ℝ) := B a + 4/5 - 52*a/(5*(5-a))

theorem r₀_slope (ha : k₀ ∈ Icc (5/9:ℝ) 1) :
    HasDerivAt r₀ (2-52/(5-k₀)^2) k₀ ∧ 2-52/(5-k₀)^2 ∈ Ioo (-2:ℝ) 0 := by
  have hp : 0 < 5-k₀ := by linarith [ha.2]
  constructor
  · have h := hasDerivAt_id' k₀
    have h₁ := (((h.const_mul 2).const_add (1/3)).add_const (4/5))
    have h₂ := (h.const_mul 52).div ((h.const_sub 5).const_mul 5)
      (show 5*(5-k₀) ≠ 0 by positivity)
    apply (h₁.sub h₂).congr_deriv
    field_simp
    ring
  constructor
  · rw [lt_sub_comm,div_lt_iff₀ (by positivity)]
    nlinarith [ha.2]
  rw [sub_neg,lt_div_iff₀ (by positivity)]
  nlinarith [ha.1,ha.2,mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr ha.2)]

theorem gap_bounds (ha : k₀ ∈ Icc (5/9:ℝ) 1) :
    r₀ k₀ ≤ 17/18 ∧ B k₀ + r₀ k₀ ≤ 43/15 := by
  have hc : ContinuousOn r₀ (Icc (5/9:ℝ) 1) :=
    fun _ ht => (r₀_slope ht).1.continuousAt.continuousWithinAt
  have hn : StrictAntiOn r₀ (Icc (5/9:ℝ) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
    intro x hx
    have h := r₀_slope (interior_subset hx)
    rw [h.1.deriv]
    exact h.2.2
  have hp : StrictMonoOn (fun t => B t + r₀ t) (Icc (5/9:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ((show Continuous B by
      unfold B;fun_prop).continuousOn.add hc)
    intro x hx
    have h := r₀_slope (interior_subset hx)
    have hd : HasDerivAt B (2*1) x :=
      ((hasDerivAt_id' x).const_mul 2).const_add _
    change 0 < deriv (B + r₀) x
    rw [(hd.add h.1).deriv]
    linarith [h.2.1]
  refine ⟨(hn.antitoneOn (left_mem_Icc.mpr (by norm_num)) ha ha.1).trans ?_,
    (hp.monotoneOn ha (right_mem_Icc.mpr (by norm_num)) ha.2).trans ?_⟩ <;>
      norm_num [B,r₀]

end Lp.Arc.Fourier.Window
end

/-! # Reduction of the tail transform estimate to first-zero bounds -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail

variable {q θ d r y T : ℝ}

/-- The first zero of the profile and a zero-free interval for its slope.
Only the lower bound on the profile zero uses a rational relaxation of π². -/
structure ZeroBounds (q : ℝ) : Prop where
  first : 13 / (2 * (2+5*theta q)) ≤ rho q ^ 2 / 2
  slope : ∀ t ∈ Icc 0 (16 / ((1-theta q)*(2+5*theta q))), 0 ≤ profileSlope q t

private theorem gap_arith (hθ : θ ∈ Ioo (0:ℝ) (2/5))
    (hy : 13 / (2 * (2+5*θ)) ≤ y) (hr : r = centerBound θ - delta y) :
    13/8 ≤ y ∧ r ≤ 1 ∧ centerBound θ + r ≤ 3 := by
  have h₀ := hθ.1
  have h₁ := hθ.2
  have hk₁ : (5:ℝ)/9 ≤ k θ := by
    rw [k, le_div_iff₀ (by positivity : 0 < 1+2*θ)]
    linarith
  have hk₂ : k θ ≤ 1 := by
    rw [k, div_le_iff₀ (by positivity : 0 < 1+2*θ)]
    linarith
  have h₃ : 13*k θ/(5-k θ) ≤ y := by
    have he : 13*k θ/(5-k θ) = 13/(2*(2+5*θ)) := by
      have hd : 0 < 5-k θ := by linarith
      rw [div_eq_div_iff hd.ne' (by positivity), k]
      field_simp
      ring
    exact he.le.trans hy
  have hh := Window.gap_bounds (k₀ := k θ) ⟨hk₁,hk₂⟩
  have hc : r ≤ Window.r₀ (k θ) := by
    unfold Window.r₀ Window.B
    rw [show 52*k θ/(5*(5-k θ)) = 4/5*(13*k θ/(5-k θ)) by rw [← div_div]; ring]
    rw [hr,centerBound,delta]
    linarith
  have hb : centerBound θ + r ≤ 43/15 := (add_le_add le_rfl hc).trans hh.2
  rw [div_le_iff₀ (by linarith : 0 < 5-k θ)] at h₃
  have h₄ : 13/8 ≤ y := by
    apply le_of_mul_le_mul_right _ (show 0 < 5-k θ by linarith)
    linarith
  exact ⟨h₄, (hc.trans hh.1).trans (by norm_num), hb.trans (by norm_num)⟩

private theorem slope_arith (hθ : θ ∈ Ioo (0:ℝ) (2/5)) :
    13/4 ≤ 8 / ((1-θ)*(2+5*θ)) ∧
    5/4 * centerBound θ + 1 ≤ 8 / ((1-θ)*(2+5*θ)) := by
  have h₀ := hθ.1
  have h₁ := hθ.2
  have hp : 0 < 1-θ := by linarith
  have hd : 0 < (1-θ)*(2+5*θ) := by positivity
  constructor
  · rw [le_div_iff₀ hd]
    nlinarith [sq_nonneg (θ - 3/10)]
  · rw [le_div_iff₀ hd, centerBound, k]
    field_simp
    nlinarith [sq_nonneg (θ - 17/266), pow_nonneg h₀.le 3]

private theorem d_arith (hθ : θ ∈ Ioo (0:ℝ) (2/5)) (hx : 0 < r) (hd : 0 < d)
    (hy : 13 / (2 * (2+5*θ)) ≤ r^2/2)
    (hg : r*d = centerBound θ - delta (r^2/2)) :
    r*d ≤ 1 ∧ centerBound θ + r*d ≤ 3 ∧ (r+d)^2+d^2 ≤ 16 / ((1-θ)*(2+5*θ)) := by
  obtain ⟨h₀,h₁,h₂⟩ := gap_arith hθ hy hg
  obtain ⟨ha,hb⟩ := slope_arith hθ
  refine ⟨h₁,h₂,?_⟩
  rw [show (16:ℝ) / ((1-θ)*(2+5*θ)) = 2 * (8 / ((1-θ)*(2+5*θ))) by ring]
  have h₃ := mul_le_of_le_one_left (mul_pos hx hd).le h₁
  rcases le_total (r^2/2) 2 with h | h
  · have h₄ : d^2 ≤ 9/4 - r^2/2 := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hx)
      nlinarith only [mul_nonneg (show 0 ≤ r^2 - 1/2 by linarith)
        (show 0 ≤ 4-r^2 by linarith),h₃,h₁]
    linarith
  · have h₄ : 4*d^2 ≤ r*d := by
      nlinarith only [h₃,mul_le_mul_of_nonneg_right (show 4 ≤ r^2 by linarith)
        (sq_nonneg d)]
    unfold delta at hg
    linarith

theorem profile_strict_to_D (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hp : ∀ t ∈ Icc 0 T, 0 ≤ profileSlope q t) :
    StrictAntiOn (profile q) (Icc 0 T) := by
  obtain ⟨R,hR,he,hf,hd⟩ := LobeFamily.slope_first hq
  have hT : T ≤ R := by
    by_contra! ht
    have hm : IsLocalMin (profileSlope q) R := by
      filter_upwards [Icc_mem_nhds ((sq_nonneg _).trans_lt hR) ht] with z hz
      exact he.le.trans (hp z hz)
    exact hd.ne hm.deriv_eq_zero
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (profile_cont hq.1).continuousOn
  intro u hu
  rw [interior_Icc] at hu
  rw [(profile_deriv hq hu.1).deriv]
  exact neg_neg_of_pos (hf _ ⟨hu.1.le,hu.2.trans_le hT⟩)

theorem profile_decreases_to_D (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hp : ∀ t ∈ Icc 0 T, 0 ≤ profileSlope q t) :
    AntitoneOn (profile q) (Icc 0 T) :=
  (profile_strict_to_D hq hp).antitoneOn

private theorem nonpositive_left (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hp : ∀ t ∈ Icc 0 T, 0 ≤ profileSlope q t)
    {x : ℝ} (hx : rho q ≤ x) (ht : x^2 ≤ T) :
    chi q x ≤ 0 := by
  have hr := (first_zero hq).1
  have hx₀ := hr.trans_le hx
  have hx₁ := pow_le_pow_left₀ hr.le hx 2
  have h := profile_decreases_to_D hq hp ⟨sq_nonneg _,hx₁.trans ht⟩ ⟨sq_nonneg _,ht⟩ hx₁
  rw [profile, profile, Real.sqrt_sq hx₀.le, Real.sqrt_sq hr.le, (first_zero hq).2.1] at h
  exact h

/-- On the left half, w increases because H starts at zero and H' = -D. -/
theorem energy_left_strict (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hp : ∀ t ∈ Icc 0 T, 0 ≤ profileSlope q t)
    {x y : ℝ} (hx : rho q ≤ x) (hy : x < y) (ht : y^2 ≤ T) :
    energy q x < energy q y := by
  have hx₀ := (first_zero hq).1.trans_le hx
  have hy₀ := hx₀.trans hy
  have hxy : x^2 < y^2 := by nlinarith
  have h₁ := nonpositive_left hq hp hx (hxy.le.trans ht)
  have h₂ := profile_strict_to_D hq hp ⟨sq_nonneg _,hxy.le.trans ht⟩ ⟨sq_nonneg _,ht⟩ hxy
  rw [profile, profile, Real.sqrt_sq hy₀.le, Real.sqrt_sq hx₀.le] at h₂
  unfold energy
  nlinarith

theorem energy_left (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hp : ∀ t ∈ Icc 0 T, 0 ≤ profileSlope q t)
    {x y : ℝ} (hx : rho q ≤ x) (hy : x ≤ y) (ht : y^2 ≤ T) :
    energy q x ≤ energy q y := by
  rcases hy.eq_or_lt with rfl | h
  · exact le_rfl
  exact (energy_left_strict hq hp hx h ht).le

/-- The upper evaluation point can lie beyond the first zero of D.
Only the comparison across the midpoint needs the Taylor reflection. -/
private theorem energy_order (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hp : ∀ t ∈ Icc 0 T, 0 ≤ profileSlope q t)
    {x y : ℝ} (hx : rho q ≤ x) (hy : x ≤ y) (hs : x^2+y^2 ≤ 2*T) :
    energy q x ≤ energy q y := by
  have hx₀ := (first_zero hq).1.trans_le hx
  have hy₀ := hx₀.trans_le hy
  have hy₁ := pow_le_pow_left₀ hx₀.le hy 2
  have h₁ := nonpositive_left hq hp hx (by linarith)
  have h₂ := profile_reflect hq hp (sq_nonneg _) hy₁ hs
  rw [profile, profile, Real.sqrt_sq hy₀.le, Real.sqrt_sq hx₀.le] at h₂
  unfold energy
  nlinarith

theorem precise_pair (hq : q ∈ Ioo (0:ℝ) (1/2)) (hd : 0 < d)
    (he : rho q*d = tailGap q (theta q)) (hn : rho q*d ≤ 1)
    (hc : centerBound (theta q) + rho q*d ≤ 3) (hb : (rho q+d)^2+d^2 ≤ T)
    (hp : ∀ t ∈ Icc 0 T, 0 ≤ profileSlope q t) :
    ∃ d, PairWindow q (theta q) d := by
  have hr := (first_zero hq).1
  refine ⟨d,hd,he,hn,hc,?_,?_⟩
  · intro x hx y hy hxy
    apply energy_left hq hp (by linarith [hy.2]) (by linarith)
    have h₂ : (rho q + d - x)^2 ≤ (rho q+d)^2 := by
      apply pow_le_pow_left₀ (by linarith [hx.2]) (by linarith [hx.1])
    linarith [sq_nonneg d]
  · intro t ht
    apply energy_order hq hp (by linarith [ht.2]) (by linarith [ht.1])
    linarith [pow_le_pow_left₀ ht.1 ht.2 2]

theorem ZeroBounds.pair (h : ZeroBounds q) (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hg : 0 < tailGap q (theta q)) :
    ∃ d, PairWindow q (theta q) d := by
  have hr := (first_zero hq).1
  let d := tailGap q (theta q) / rho q
  have hd : 0 < d := div_pos hg hr
  have he : rho q*d = tailGap q (theta q) := mul_div_cancel₀ _ hr.ne'
  obtain ⟨hn,hc,hb⟩ := d_arith (theta_range hq) hr hd h.first he
  exact precise_pair hq hd he hn hc hb h.slope

theorem ZeroBounds.mgf (h : ZeroBounds q) (hq : q ∈ Ioo (0:ℝ) (1/2))
    {u : ℝ} (hu : 0 < u) :
    expectation q (rho q) (fun t => exp (-u * Y (rho q) t)) ≤ mgfBound (theta q) u :=
  mgf_of_window hq (theta_range hq).1 (h.pair hq) hu

structure ArcBounds (m : ℕ) (q : ℝ) : Prop extends ZeroBounds q where
  strict : StrictConvexOn ℝ (Icc (coord m (theta q) 1) (coord m (theta q) 0))
    (major q (rho q) (theta q))

theorem ArcBounds.inputs {m : ℕ} (h : ArcBounds m q)
    (hq : q ∈ Ioo (0:ℝ) (1/2)) : ChordInputs m q where
  strict := h.strict
  mgf := fun _ hu => h.toZeroBounds.mgf hq hu

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.ZeroBounds.mgf


