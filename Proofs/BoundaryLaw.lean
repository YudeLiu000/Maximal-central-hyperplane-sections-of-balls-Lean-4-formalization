import SlopeRatio
import ExponentialLaw

/-! A log-concave density ratio crosses one exactly once, and equal masses
give the desired comparison of the two upper tails. -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail

variable {q R c s x : ℝ}

/-- Equal mass forces a crossing. The strict left-hand comparison comes
from log concavity of the density ratio and its initial value. -/
theorem density_crossing {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf₁ : (∫ t in (0:ℝ)..1, f t) = 1) (hg₁ : (∫ t in (0:ℝ)..1, g t) = 1)
    (h₀ : g 0 < f 0) (hleft : ∀ a b : ℝ, 0 < a → a < b → b ≤ 1 → g b ≤ f b → g a < f a) :
    ∃ w ∈ Ioo (0:ℝ) 1, g w = f w ∧ (∀ t ∈ Ioo 0 w, g t < f t) ∧
      (∀ t ∈ Ioc w 1, f t < g t) := by
  have hlow : ∃ b ∈ Ioc (0:ℝ) 1, f b < g b := by
    by_contra! hn
    have he := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one hg.continuousOn hf.continuousOn hn ⟨0,left_mem_Icc.mpr zero_le_one,h₀⟩
    exact (lt_irrefl (1:ℝ)) (by rwa [hf₁,hg₁] at he)
  obtain ⟨b,hb,hneg⟩ := hlow
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc hb.1.le (hg.sub hf).continuousOn
    (show (0:ℝ) ∈ Icc ((g-f) 0) ((g-f) b) from ⟨(sub_neg.mpr h₀).le,(sub_pos.mpr hneg).le⟩)
  have heq : g w = f w := sub_eq_zero.mp he
  have hw₀ := hw.1.lt_of_ne (by intro h; exact h₀.ne (h.symm ▸ heq))
  have hwb := hw.2.lt_of_ne (by intro h; exact hneg.ne' (h ▸ heq))
  have hw₁ := hwb.trans_le hb.2
  refine ⟨w,⟨hw₀,hw₁⟩,heq,fun t ht => hleft _ _ ht.1 ht.2 hw₁.le heq.le,?_⟩
  intro t ht
  exact lt_of_not_ge (fun h => heq.not_lt (hleft _ _ hw₀ ht.1 ht.2 h))

theorem density_tail_order {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf₁ : (∫ t in (0:ℝ)..1, f t) = 1) (hg₁ : (∫ t in (0:ℝ)..1, g t) = 1)
    (h₀ : g 0 < f 0) (hleft : ∀ a b : ℝ, 0 < a → a < b → b ≤ 1 → g b ≤ f b → g a < f a)
    (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ t in s..1, f t) ≤ ∫ t in s..1, g t := by
  obtain ⟨w,_,_,hl,hr⟩ := density_crossing hf hg hf₁ hg₁ h₀ hleft
  rcases le_total s w with h|h
  · have hi := intervalIntegral.integral_mono_on_of_le_Ioo hs.1
      (hg.intervalIntegrable _ _ (μ := volume)) (hf.intervalIntegrable _ _) (fun t ht =>
        (hl t ⟨ht.1,ht.2.trans_le h⟩).le)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 s)
      (hf.intervalIntegrable s 1)] at hf₁
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 s)
      (hg.intervalIntegrable s 1)] at hg₁
    linarith only [hf₁,hg₁,hi]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hs.2 (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) fun t ht => (hr t ⟨h.trans_lt ht.1,ht.2.le⟩).le

private def tilted (q R c x : ℝ) := R * profileSlope q (R*x) * exp (c*x)

private theorem tilted_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) (R c : ℝ) :
    Continuous (tilted q R c) := by
  have := profileSlope_cont hq
  unfold tilted
  fun_prop

private theorem tilted_diff (hq : q ∈ Ioo (0:ℝ) (1/2)) (hR : R = rho q ^ 2)
    (hx : x ∈ Ioo (0:ℝ) 1) (c : ℝ) :
    HasDerivAt (tilted q R c)
      (tilted q R c x * (c - R * slopeRate q (R*x))) x := by
  have hp : 0 < R := hR.symm ▸ sq_pos_of_pos (first_zero hq).1
  have hxx : R*x ∈ Icc (0:ℝ) (rho q ^ 2) := ⟨(mul_pos hp hx.1).le,
    (mul_le_of_le_one_right hp.le hx.2.le).trans_eq hR⟩
  have hJ := profileSlope_pos hq hxx
  have hd := ((profileSlope_deriv hq (mul_pos hp hx.1)).comp x
    ((hasDerivAt_id' x).const_mul R)).const_mul R
  convert hd.mul ((hasDerivAt_id' x).const_mul c).exp using 1
  simp only [Function.comp_apply, tilted, slopeRate]
  field_simp
  ring



private theorem tilted_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hR : R = rho q ^ 2)
    (hx : x ∈ Icc (0:ℝ) 1) (c : ℝ) : 0 < tilted q R c x := by
  have hp : 0 < R := hR.symm ▸ sq_pos_of_pos (first_zero hq).1
  have hxx : R*x ∈ Icc (0:ℝ) (rho q ^ 2) := ⟨mul_nonneg hp.le hx.1,
    (mul_le_of_le_one_right hp.le hx.2).trans_eq hR⟩
  exact mul_pos (mul_pos hp (profileSlope_pos hq hxx)) (exp_pos _)

/-- Log concavity of y_H D(y_H t)/ℓ_c(t) up to its constant normalization. -/
theorem log_tilt_concave (hq : q ∈ Ioo (0:ℝ) (1/2)) (hR : R = rho q ^ 2)
    (c : ℝ) : ConcaveOn ℝ (Icc (0:ℝ) 1) (fun t => log (tilted q R c t)) := by
  have hp : 0 < R := hR.symm ▸ sq_pos_of_pos (first_zero hq).1
  have hc : ContinuousOn (fun t => log (tilted q R c t)) (Icc (0:ℝ) 1) :=
    (tilted_cont hq R c).continuousOn.log fun _ hx => (tilted_pos hq hR hx c).ne'
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun z => log (tilted q R c z)) (c - R*slopeRate q (R*t)) t := by
    have hh := (tilted_pos hq hR (Ioo_subset_Icc_self ht) c).ne'
    exact ((tilted_diff hq hR ht c).log hh).congr_deriv (by field_simp)
  apply StrictConcaveOn.concaveOn
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _) hc
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(hd x hx).deriv,(hd y hy).deriv]
  have hh (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : R*t ∈ Icc (0:ℝ) (rho q^2) :=
    ⟨(mul_pos hp ht.1).le,(mul_le_of_le_one_right hp.le ht.2.le).trans_eq hR⟩
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left
    (slopeRate_strict_first hq (R:=rho q^2) (fun _ hu => profileSlope_pos hq hu)
      (hh x hx) (hh y hy) (mul_lt_mul_of_pos_left hxy hp)) hp) _

private theorem cross_log {f : ℝ → ℝ} {a b c : ℝ} (hf : ConcaveOn ℝ (Icc (0:ℝ) 1) f)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (h₀ : c < f 0) (hb' : c ≤ f b) : c < f a := by
  have hp := ha.trans hab
  have hv := div_pos ha hp
  have hu := sub_pos.mpr ((div_lt_one hp).mpr hab)
  have hj := hf.2 (left_mem_Icc.mpr zero_le_one) ⟨hp.le,hb⟩
    hu.le hv.le (show 1-a/b + a/b = 1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ hp.ne'] at hj
  refine lt_of_lt_of_le ?_ hj
  linarith only [mul_lt_mul_of_pos_left h₀ hu,mul_le_mul_of_nonneg_left hb' hv.le]

private theorem compare_exp (hq : q ∈ Ioo (0:ℝ) (1/2)) (hR : R = rho q ^ 2)
    (hR₂ : 1 < R/2) (hs : s ∈ Ioo (0:ℝ) 1) :
    profile q (R*s) ≤ expo (decay (R/2)) s := by
  let c := decay (R/2)
  have hc : 0 < c := decay_pos hR₂
  have hp : 0 < R := by linarith
  let f := fun t => R * profileSlope q (R*t)
  have hf : Continuous f :=
    continuous_const.mul ((profileSlope_cont hq).comp (continuous_const.mul continuous_id'))
  have hg : Continuous (ell c) := by unfold ell; fun_prop
  have hf_tail (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
      (∫ t in a..1, f t) = profile q (R*a) := by
    have hcont := (profile_cont hq.1).comp (continuous_const.mul continuous_id' :
      Continuous (fun t => R*t))
    have hd (t : ℝ) (ht : t ∈ Ioo a 1) :
        HasDerivAt (fun x => -profile q (R*x)) (f t) t := by
      apply (((profile_deriv hq (mul_pos hp (ha.1.trans_lt ht.1))).comp t
        ((hasDerivAt_id' t).const_mul R)).neg).congr_deriv
      unfold f
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2 hcont.neg.continuousOn
      hd (hf.intervalIntegrable _ _)]
    change -profile q (R*1) - -profile q (R*a) = _
    have hz : profile q (R*1) = 0 := by
      rw [mul_one,hR,profile,Real.sqrt_sq (first_zero hq).1.le,(first_zero hq).2.1]
    rw [hz,neg_zero,sub_neg_eq_add,zero_add]
  have hg_tail (a : ℝ) : (∫ t in a..1, ell c t) = expo c a := by
    have hd (t : ℝ) (_ : t ∈ uIcc a 1) :
        HasDerivAt (fun x => -expo c x) (ell c t) t :=
      (expo_deriv c t).neg.congr_deriv (neg_neg _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg.intervalIntegrable _ _)]
    simp [expo_one]
  have hf₁ : (∫ t in (0:ℝ)..1, f t) = 1 := by
    rw [hf_tail 0 (left_mem_Icc.mpr zero_le_one),mul_zero,profile_zero hq.1]
  have hg₁ : (∫ t in (0:ℝ)..1, ell c t) = 1 := by rw [hg_tail,expo_zero hc]
  have hlog := log_tilt_concave hq hR c
  have hstart : height c < tilted q R c 0 := by
    rw [tilted,mul_zero,mul_zero,exp_zero,mul_one,profileSlope_zero hq]
    exact (height_bound hR₂).trans_eq (by ring)
  have did (t : ℝ) : (ell c t - f t)*exp (c*t) = height c - tilted q R c t := by
    rw [sub_mul,ell,mul_assoc (height c),← exp_add,neg_add_cancel,exp_zero,mul_one]
    rfl
  have hgt (t : ℝ) (ht : height c < tilted q R c t) : ell c t < f t := by
    have he := sub_neg.mpr ht
    rw [← did] at he
    exact sub_neg.mp (lt_of_not_ge (fun hh => he.not_ge (mul_nonneg hh (exp_pos _).le)))
  have hleft (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (h : ell c b ≤ f b) :
      ell c a < f a := by
    have he := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (exp_pos (c*b)).le
    rw [did] at he
    have hh := cross_log hlog ha hab hb (log_lt_log (height_pos hc) hstart)
      (log_le_log (height_pos hc) (sub_nonpos.mp he))
    apply hgt
    exact lt_of_not_ge fun hl => hh.not_ge (log_le_log (tilted_pos hq hR ⟨ha.le,hab.le.trans hb⟩ c) hl)
  have he := density_tail_order hf hg hf₁ hg₁ (hgt 0 hstart) hleft (Ioo_subset_Icc_self hs)
  rw [hf_tail s (Ioo_subset_Icc_self hs),hg_tail] at he
  exact he

theorem boundary_of_radius (hq : q ∈ Ioo (0:ℝ) (1/2))
    (h : 1 < rho q ^ 2 / 2) : Boundary q := by
  intro s hs
  let R := rho q ^ 2
  have hR : 0 < R := sq_pos_of_pos (first_zero hq).1
  have he : √(R*s) = √s * rho q := by
    rw [Real.sqrt_mul hR.le, mul_comm, Real.sqrt_sq (first_zero hq).1.le]
  rw [← he]
  change profile q (R*s) ≤ (1-s) * exp (-s * delta (R/2))
  exact (compare_exp hq (R := R) rfl h hs).trans (expo_bound h hs)

/-- Two inequalities remain in the chord argument, one for the main
term and one for the Laplace transform on the tail. -/
structure ChordInputs (m : ℕ) (q : ℝ) : Prop where
  strict : StrictConvexOn ℝ (Icc (coord m (theta q) 1) (coord m (theta q) 0))
    (major q (rho q) (theta q))
  mgf : ∀ u : ℝ, 0 < u → expectation q (rho q)
    (fun t => exp (-u * Y (rho q) t)) ≤ mgfBound (theta q) u


end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.boundary_of_radius
