import OverlapGain

noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Lp.Overlap

variable {q r z s t : ℝ}


/-!
The continuous primitive P = N - qvL avoids differentiating either
inverse branch at the singular endpoints.  Verify the identity after
composing with each of the original powers.
-/

def P (q v : ℝ) := (1-q) - (1+q)*(∫ t in (1:ℝ)..v, L q t)

theorem P_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (v : ℝ) :
    HasDerivAt (P q) (-(1+q)*L q v) v := by
  have hl := L_cont hq.1 (by linarith [hq.2])
  have h := intervalIntegral.integral_hasDerivAt_right (hl.intervalIntegrable 1 v)
    hl.aestronglyMeasurable.stronglyMeasurableAtFilter hl.continuousAt
  rw [neg_mul]
  exact (h.const_mul (1+q)).const_sub (1-q)

theorem P_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) : Continuous (P q) :=
  continuous_iff_continuousAt.mpr (fun v => (P_deriv hq v).continuousAt)

theorem L_minus (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : z ∈ Icc (0:ℝ) 1) :
    L q (minus q z) = z := by
  have h := (minus_incr hq.1).monotoneOn
  have hm : minus q z ∈ Icc (0:ℝ) 1 := by
    simpa only [minus_zero,minus_one hq.1] using
      (show minus q z ∈ Icc (minus q 0) (minus q 1) from
        ⟨h (left_mem_Icc.mpr zero_le_one) hz hz.1,h hz (right_mem_Icc.mpr zero_le_one) hz.2⟩)
  exact (minus_incr hq.1).injOn (lower hq.1 hm).1 hz (lower hq.1 hm).2.1

theorem L_plus (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : z ∈ Icc (0:ℝ) 1) :
    L q (plus q z) = z := by
  have hq' : q < 1 := by linarith [hq.2]
  have h := (plus_decr hq.1 hq').antitoneOn
  have hm : plus q z ∈ Icc (1:ℝ) (b q) := by
    simpa only [plus_zero,plus_one hq.1] using
      (show plus q z ∈ Icc (plus q 1) (plus q 0) from
        ⟨h hz (right_mem_Icc.mpr zero_le_one) hz.2,h (left_mem_Icc.mpr zero_le_one) hz hz.1⟩)
  exact (plus_decr hq.1 hq').injOn (upper hq.1 hq' hm).1 hz (upper hq.1 hq' hm).2.1

def Dplus (q z : ℝ) := (2:ℝ)^(-q)*q*((1+z)^(q-1)-(1-z)^(q-1))

theorem Dplus_deriv (q : ℝ) (hz : z ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (plus q) (Dplus q z) z := by
  have hx : 0 < 1+z := by linarith [hz.1]
  have hy := sub_pos.mpr hz.2
  have hx' := ((hasDerivAt_id' z).const_add 1).rpow_const (p := q) (Or.inl hx.ne')
  have hy' := ((hasDerivAt_id' z).const_sub 1).rpow_const (p := q) (Or.inl hy.ne')
  convert (hx'.add hy').const_mul ((2:ℝ)^(-q)) using 1
  unfold Dplus
  ring

theorem Dplus_identity (q : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) :
    Dplus q z = q*minus q z - z*Dminus q z ∧
    Dminus q z = q*plus q z - z*Dplus q z := by
  have hx : 0 < 1+z := by linarith [hz.1]
  have hy := sub_pos.mpr hz.2
  unfold Dplus Dminus plus minus diff
  rw [Real.rpow_sub_one hx.ne',Real.rpow_sub_one hy.ne']
  constructor <;> field_simp <;> ring

theorem const_of_vanishing_derivative {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hc : Continuous f) (hd : ∀ z ∈ Ioo a b, HasDerivAt f 0 z) : f a = f b := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc.continuousOn
    (f' := fun _ => 0) hd intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h
  exact (sub_eq_zero.mp h.symm).symm

theorem P_branch (hq : q ∈ Ioo (0:ℝ) (1/2))
    {f g f' g' : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf₁ : f 1 = 1) (hg₁ : g 1 = 1)
    (hl : ∀ z ∈ Icc (0:ℝ) 1, L q (f z) = z)
    (hd : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt f (f' z) z ∧ HasDerivAt g (g' z) z ∧
      g' z = q*f z - z*f' z) (hz : z ∈ Icc (0:ℝ) 1) :
    P q (f z) = g z - q*f z*z := by
  let h := fun x => P q (f x) - (g x - q*f x*x)
  have hc : Continuous h := ((P_cont hq).comp hf).sub
    (hg.sub ((continuous_const.mul hf).mul continuous_id))
  have hh : h 1 = 0 := by simp [h,hf₁,hg₁,P]
  have he : h z = h 1 := by
    apply const_of_vanishing_derivative hz.2 hc
    intro x hx
    have hu : x ∈ Ioo (0:ℝ) 1 := ⟨hz.1.trans_lt hx.1,hx.2⟩
    obtain ⟨ha,hb,hc'⟩ := hd x hu
    apply (((P_deriv hq _).comp x ha).sub
      (hb.sub ((ha.const_mul q).mul (hasDerivAt_id' x)))).congr_deriv
    rw [hl x (Ioo_subset_Icc_self hu),hc']
    ring
  exact sub_eq_zero.mp (he.trans hh)

theorem P_formula (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 ≤ t) :
    P q t = N q t - q*t*L q t := by
  have hq' : q < 1 := by linarith [hq.2]
  have hb := b_gt hq'
  have ha (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : x ∈ Ioo (-1:ℝ) 1 :=
    ⟨neg_one_lt_zero.trans hx.1,hx.2⟩
  have h₁ {u : ℝ} (hu : u ∈ Icc (1:ℝ) (b q)) :
      P q u = N q u - q*u*L q u := by
    obtain ⟨hz,he,hn⟩ := upper hq.1 hq' hu
    have hh := P_branch hq (f' := Dplus q) (g' := Dminus q)
      (plus_cont hq.1) (minus_cont hq.1) (plus_one hq.1) (minus_one hq.1)
      (fun _ hx => L_plus hq hx) (fun x hx => ⟨Dplus_deriv q (ha _ hx),
        Dminus_deriv q (ha _ hx),(Dplus_identity q hx).2⟩) hz
    rwa [he,← hn] at hh
  rcases le_total t 1 with h|h
  · obtain ⟨hz,he,hn⟩ := lower hq.1 (show t ∈ Icc (0:ℝ) 1 from ⟨ht,h⟩)
    have hh := P_branch hq (f' := Dminus q) (g' := Dplus q)
      (minus_cont hq.1) (plus_cont hq.1) (minus_one hq.1) (plus_one hq.1)
      (fun _ hx => L_minus hq hx) (fun x hx => ⟨Dminus_deriv q (ha _ hx),
        Dplus_deriv q (ha _ hx),(Dplus_identity q hx).1⟩) hz
    rwa [he,← hn] at hh
  rcases le_total t (b q) with h'|h'
  · exact h₁ ⟨h,h'⟩
  have he : P q (b q) = P q t := by
    apply const_of_vanishing_derivative h' (P_cont hq)
    intro x hx
    simpa only [(vanish hq.1 hq' hx.1.le).1,mul_zero] using P_deriv hq x
  rw [← he,h₁ ⟨hb.le,le_rfl⟩,(vanish hq.1 hq' (le_refl _)).1,
    (vanish hq.1 hq' (le_refl _)).2,(vanish hq.1 hq' h').1,(vanish hq.1 hq' h').2,
    mul_zero,mul_zero]

theorem P_lipschitz (hq : q ∈ Ioo (0:ℝ) (1/2)) (hrt : r ≤ t) :
    ‖P q t - P q r‖ ≤ (1+q)*(t-r) := by
  refine norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun x => -(1+q)*L q x)
    (fun x _ => (P_deriv hq x).hasDerivWithinAt) ?_ _ (right_mem_Icc.mpr hrt)
  intro x _
  have hl := L_bounds hq.1 (by linarith [hq.2]) x
  rw [norm_mul,norm_neg,Real.norm_eq_abs,abs_of_pos (by linarith [hq.1] : 0 < 1+q),
    Real.norm_eq_abs,abs_of_nonneg hl.1]
  exact mul_le_of_le_one_right (by linarith [hq.1]) hl.2

end Lp.Overlap
end

