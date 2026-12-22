import PhiAnalytic

/-! Lines 1299 and 1420. Invert A₋ itself before separating the even powers. -/
noncomputable section
open Real Set Filter Topology
namespace Lp.Overlap.Manuscript
open LocalPhi
variable {q : ℝ}

theorem zero_L (hq : q ∈ Ioo (0:ℝ) (1/2)) : L q 0 = 0 := by
  obtain ⟨h,t,_⟩ := lower hq.1 (left_mem_Icc.mpr zero_le_one)
  exact (minus_incr hq.1).injOn h (left_mem_Icc.mpr zero_le_one) (t.trans (minus_zero q).symm)

def oddL (q v : ℝ) := if 0 ≤ v then L q v else -L q (-v)

theorem L_odd_inverse (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    AnalyticAt ℝ (oddL q) 0 ∧ HasDerivAt (oddL q) (b q*q)⁻¹ 0 ∧
    (∀ v, oddL q (-v) = -oddL q v) ∧ EqOn (oddL q) (L q) (Ici 0) ∧
    (∀ᶠ z in 𝓝 0, oddL q (minus q z) = z) ∧
    (∀ᶠ v in 𝓝 0, minus q (oddL q v) = v) := by
  have h₀ : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := ⟨neg_one_lt_zero,zero_lt_one⟩
  have hd₀ : Dminus q 0 = b q*q := by
    simp only [Dminus,add_zero,sub_zero,one_rpow]
    rw [b,sub_eq_add_neg,Real.rpow_add two_pos,Real.rpow_one]
    ring
  obtain ⟨g,hg,hd,hl,hr⟩ := analytic_inverse_exists (minus_analytic q)
    (Dminus_deriv q h₀) (Dminus_pos hq h₀).ne'
  rw [minus_zero] at hg hd hr
  rw [hd₀] at hd
  have ht : Tendsto (L q) (𝓝 0) (𝓝 0) := by
    simpa only [zero_L hq] using (L_cont hq.1 (by linarith [hq.2])).tendsto 0
  have hn : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.neg.tendsto (0:ℝ))
  have he : oddL q =ᶠ[𝓝 0] g := by
    filter_upwards [Ioo_mem_nhds h₀.1 h₀.2,ht.eventually hl,
      ((hn.comp ht).comp hn).eventually hl] with x hx hu hv
    rcases le_or_gt 0 x with h|h
    · rw [oddL,if_pos h]
      rw [(lower hq.1 (show x ∈ Icc (0:ℝ) 1 from ⟨h,hx.2.le⟩)).2.1] at hu
      exact hu.symm
    have ho (z : ℝ) : minus q (-z) = -minus q z := by
      simp only [minus,diff,sub_neg_eq_add,← sub_eq_add_neg]
      ring
    change g (minus q (-L q (-x))) = -L q (-x) at hv
    rw [ho,(lower hq.1 (show -x ∈ Icc (0:ℝ) 1 from
      ⟨neg_nonneg.mpr h.le, by linarith [hx.1]⟩)).2.1,neg_neg] at hv
    exact (if_neg h.not_ge).trans hv.symm
  refine ⟨hg.congr he.symm,hd.congr_of_eventuallyEq he,?_,fun _ hx => if_pos hx,?_,?_⟩
  · intro v
    rcases lt_trichotomy v 0 with h | h | h
    · simp [oddL,h.not_ge,neg_nonneg.mpr h.le]
    · simp [h,oddL,zero_L hq]
    · simp [oddL,h.le,not_le.mpr (neg_lt_zero.mpr h)]
  · have hm : Tendsto (minus q) (𝓝 0) (𝓝 0) := by
      simpa only [minus_zero] using (minus_analytic q).continuousAt.tendsto
    filter_upwards [hl,hm.eventually he] with z hz hu using hu.trans hz
  · filter_upwards [hr,he] with v hv ht'
    rw [ht',hv]

theorem L_odd_factor (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ B : ℝ → ℝ, AnalyticAt ℝ B 0 ∧ B 0 = 1/(b q*q) ∧
      ∀ᶠ v in 𝓝 0, 0 ≤ v → L q v = v*B (v^2) := by
  obtain ⟨ha,hd,ho,hL,_⟩ := L_odd_inverse hq
  obtain ⟨B,hB,he⟩ := analytic_odd_factor ha ho
  refine ⟨B,hB,?_,?_⟩
  · have ht : AnalyticAt ℝ B ((0:ℝ)^2) := by simpa using hB
    have h := (hasDerivAt_id' (0:ℝ)).mul
      (ht.differentiableAt.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).fun_pow 2) rfl)
    simpa only [Function.comp_apply,zero_pow (by decide : 2 ≠ 0),one_mul,zero_mul,
      add_zero,one_div] using (h.congr_of_eventuallyEq he).unique hd
  filter_upwards [he] with v hv
  exact fun h => (hL h).symm.trans hv

end Lp.Overlap.Manuscript
