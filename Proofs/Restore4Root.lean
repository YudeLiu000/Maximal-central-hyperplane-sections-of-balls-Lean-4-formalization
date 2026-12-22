import ArcTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds

/-! §4. The first positive root of tan u = u and the minimum of sinc. -/
noncomputable section
open Set Real
namespace Lp.Arc.Fourier.Root

variable {u x : ℝ}

/-- Numerator of -sinc' on the positive half-line. -/
def g (x : ℝ) : ℝ := sin x - x * cos x

theorem g_deriv (x : ℝ) : HasDerivAt g (x * sin x) x := by
  apply ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))).congr_deriv
  ring

private theorem sin_neg₂ (h : x ∈ Ioo π (2*π)) : sin x < 0 := by
  have h₁ := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h.1) (by linarith [h.2])
  rwa [← sub_add_cancel x π, sin_add_pi,neg_lt_zero]

private theorem g_mono : StrictMonoOn g (Icc 0 π) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold g; fun_prop)
  intro x hx
  rw [interior_Icc] at hx
  rw [(g_deriv x).deriv]
  exact mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)

private theorem g_anti : StrictAntiOn g (Icc π (2*π)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold g; fun_prop)
  intro x hx
  rw [interior_Icc] at hx
  rw [(g_deriv x).deriv]
  exact mul_neg_of_pos_of_neg (pi_pos.trans hx.1) (sin_neg₂ hx)

structure First (u : ℝ) : Prop where
  left : π < u
  right : u < 3*π/2
  zero : g u = 0

theorem exists_first : ∃ u, First u := by
  have ha := Real.pi_pos
  have hp : g π = π := by simp [g]
  have hq : g (3*π/2) = -1 := by
    rw [g,show 3*π/2=π/2+π by ring]
    simp
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' (by linarith : π ≤ 3*π/2)
    (show ContinuousOn g (Icc π (3*π/2)) by unfold g; fun_prop)
    (show (0:ℝ) ∈ Icc (g (3*π/2)) (g π) by rw [hp,hq]; exact ⟨by norm_num,ha.le⟩)
  refine ⟨u,lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_,he⟩
  · rintro rfl
    linarith
  rintro rfl
  linarith

namespace First
theorem pos (h : First u) : 0 < u := pi_pos.trans h.left

theorem mem (h : First u) : u ∈ Ioo π (2*π) := ⟨h.left,by linarith [h.right,pi_pos]⟩

theorem sine (h : First u) : sin u = u * cos u := sub_eq_zero.mp h.zero

theorem cosine (h : First u) : cos u < 0 := by
  have hs := sin_neg₂ h.mem
  rw [h.sine] at hs
  exact neg_of_mul_neg_right hs h.pos.le

theorem tangent (h : First u) : tan u = u := by
  rw [Real.tan_eq_sin_div_cos,div_eq_iff h.cosine.ne,h.sine]

theorem before (h : First u) (hx : x ∈ Ioo 0 u) : 0 < g x := by
  rcases le_total x π with hp|hp
  · have h' := g_mono (left_mem_Icc.mpr pi_pos.le) ⟨hx.1.le,hp⟩ hx.1
    simpa [show g 0 = 0 by simp [g]] using h'
  rw [← h.zero]
  exact g_anti ⟨hp,hx.2.le.trans h.mem.2.le⟩ ⟨h.left.le,h.mem.2.le⟩ hx.2

theorem minimal (h : First u) (hx : 0 < x) (he : tan x = x) : u ≤ x := by
  by_contra! hh
  rw [Real.tan_eq_sin_div_cos] at he
  by_cases hz : cos x = 0
  · rw [hz,div_zero] at he
    exact hx.ne he
  exact (h.before ⟨hx,hh⟩).ne' (sub_eq_zero.mpr ((div_eq_iff hz).mp he))

theorem arc (h : First u) : arctan u⁻¹ = 3*π/2 - u := by
  have ht : arctan u = u-π := by
    conv_lhs => rw [← h.tangent,← Real.tan_sub_pi]
    exact Real.arctan_tan (by linarith [h.left,pi_pos]) (by linarith [h.right])
  rw [arctan_inv_of_pos h.pos,ht]
  ring

theorem distance (h : First u) : 3*π/2 < u + u⁻¹ := by
  have ht := Real.lt_tan (show 0 < arctan u⁻¹ by rw [h.arc];linarith [h.right])
    (arctan_lt_pi_div_two _)
  rw [tan_arctan,h.arc] at ht
  linarith

theorem lower (h : First u) : √20 < u := by
  have hp : 1 < u := by linarith [h.left,pi_gt_d2]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 20 by norm_num)
  have h₀ : (4.47:ℝ) < √20 := by nlinarith [sqrt_nonneg (20:ℝ)]
  have h₁ : √20 < 4.473 := by nlinarith
  have h₂ : (√20)⁻¹ < 0.224 := (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr (by linarith)
  have h₃ : √20+(√20)⁻¹ < u+u⁻¹ := by linarith [h.distance,pi_gt_d2]
  by_contra! hu
  have h₄ : 1 < u * √20 := one_lt_mul_of_lt_of_le hp (by linarith)
  have hm := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h₄.le)
  have hu₀ := h.pos
  field_simp at h₃
  nlinarith

theorem square (h : First u) : 20 < u^2 := by
  nlinarith [h.lower,sq_sqrt (show (0:ℝ) ≤ 20 by norm_num),sqrt_nonneg (20:ℝ)]

theorem value (h : First u) : cos u = -(1 / √(1+u^2)) := by
  have hs := cos_sq_add_sin_sq u
  rw [h.sine,mul_pow] at hs
  have he : (cos u * √(1+u^2))^2 = 1 := by
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith
  rw [← neg_div,eq_div_iff (by positivity)]
  rcases sq_eq_one_iff.mp he with h₀|h₀
  · linarith [mul_neg_of_neg_of_pos h.cosine (show 0 < √(1+u^2) by positivity)]
  exact h₀

theorem bound (h : First u) : -lam < cos u := by
  rw [h.value,neg_lt_neg_iff,lam]
  exact one_div_lt_one_div_of_lt (by positivity) (sqrt_lt_sqrt (by norm_num) (by linarith [h.square]))

end First

private theorem sinc_diff (hx : 0 < x) :
    HasDerivAt (fun y => sin y / y) (-g x / x^2) x := by
  apply ((Real.hasDerivAt_sin x).div (hasDerivAt_id' x) hx.ne').congr_deriv
  unfold g
  ring


theorem sinc_critical_value (hx : 0 < x) (hc : g x = 0) :
    |sin x / x| = 1 / √(1+x^2) := by
  have he : sin x = x * cos x := sub_eq_zero.mp hc
  have hid := sin_sq_add_cos_sq x
  rw [he,mul_pow] at hid
  rw [he,mul_div_cancel_left₀ _ hx.ne']
  apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,div_pow,one_pow,sq_sqrt (by positivity),eq_div_iff (by positivity)]
  linarith

theorem First.minimum (h : First u) (hx : 0 < x) : cos u ≤ sin x / x := by
  let a := min x (π/2)
  let b := x + √(1+u^2)
  have ha : 0 < a := lt_min hx (by positivity)
  have hb : √(1+u^2) ≤ b := le_add_of_nonneg_left hx.le
  have hax : a ≤ x := min_le_left _ _
  have hxb : x ≤ b := le_add_of_nonneg_right (sqrt_nonneg _)
  have hc : ContinuousOn (fun t => sin t/t) (Icc a b) :=
    continuous_sin.continuousOn.div continuousOn_id (fun _ hy => (ha.trans_le hy.1).ne')
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (hax.trans hxb)) hc
  apply le_trans _ (hm (show x ∈ Icc a b from ⟨hax,hxb⟩))
  have hz₀ := ha.trans_le hz.1
  rcases hz.1.eq_or_lt with he|hl
  · rw [← he]
    have hπ := (min_le_right x (π/2)).trans_lt (half_lt_self Real.pi_pos)
    exact h.cosine.le.trans (div_pos (sin_pos_of_pos_of_lt_pi ha hπ) ha).le
  rcases hz.2.eq_or_lt with he|hr
  · rw [h.value,le_div_iff₀ hz₀]
    refine le_trans ?_ (Real.neg_one_le_sin z)
    rw [he,neg_mul,neg_le_neg_iff,one_div,inv_mul_eq_div]
    exact (one_le_div (by positivity)).mpr hb
  have hs : IsLocalMin (fun t => sin t/t) z :=
    hm.isLocalMin (Icc_mem_nhds hl hr)
  have hg : g z = 0 := by
    have hd := hs.deriv_eq_zero
    rw [(sinc_diff hz₀).deriv,div_eq_zero_iff] at hd
    exact neg_eq_zero.mp (hd.resolve_right (sq_pos_of_pos hz₀).ne')
  have hu : u ≤ z := le_of_not_gt fun hlt => (h.before ⟨hz₀,hlt⟩).ne' hg
  apply le_trans _ (neg_abs_le _)
  rw [sinc_critical_value hz₀ hg,h.value,neg_le_neg_iff]
  exact one_div_le_one_div_of_le (by positivity)
    (Real.sqrt_le_sqrt (by nlinarith [h.pos]))

theorem sin_lower (hx : 0 ≤ x) : -lam * x ≤ sin x := by
  rcases hx.eq_or_lt with rfl|ht
  · simp
  obtain ⟨u,h⟩ := exists_first
  exact (le_div_iff₀ ht).mp (h.bound.le.trans (h.minimum ht))

end Lp.Arc.Fourier.Root
end

#print axioms Lp.Arc.Fourier.Root.sin_lower


