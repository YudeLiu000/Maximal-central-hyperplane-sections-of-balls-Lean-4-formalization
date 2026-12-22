import MaximalSections
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Secant proof of the sign of W' in Lemma 6.1. -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Diagonal
variable {P Q : ℝ → ℝ} {a b x : ℝ}

theorem subtract_line (h : StrictConvexOn ℝ (Ici (0:ℝ)) P) (u v : ℝ) :
    StrictConvexOn ℝ (Ici (0:ℝ)) (fun y => P y - u*y - v) := by
  refine ⟨h.1,?_⟩
  intro y hy z hz hyz c d hc hd hcd
  have he := h.2 hy hz hyz hc hd hcd
  simp only [smul_eq_mul] at *
  linarith only [he, congrArg (fun r => r*v) hcd]

theorem chord (h : StrictConvexOn ℝ (Ici (0:ℝ)) P) (hab : a < b) :
    ∃ u v, (fun y => P y - u*y - v) a = 0 ∧ (fun y => P y - u*y - v) b = 0 ∧
      StrictConvexOn ℝ (Ici (0:ℝ)) (fun y => P y - u*y - v) := by
  let u := (P b-P a)/(b-a)
  refine ⟨u,P a-u*a,sub_self _,?_,subtract_line h _ _⟩
  have he : u*(b-a) = P b-P a := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  dsimp
  linarith

theorem convex_sign (h : StrictConvexOn ℝ (Ici (0:ℝ)) P)
    (ha : 0 ≤ a) (hab : a < b) (h₁ : P a = 0) (h₂ : P b = 0)
    (hx : 0 ≤ x) :
    (x < a → 0 < P x) ∧ (a < x → x < b → P x < 0) ∧ (b < x → 0 < P x) := by
  have hb := ha.trans hab.le
  refine ⟨?_,?_,?_⟩
  · intro hlt
    have hs := h.slope_strict_mono_adjacent hx hb hlt hab
    rw [h₁,h₂,sub_self,zero_div, div_lt_iff₀ (sub_pos.mpr hlt)] at hs
    linarith
  · intro hlt hgt
    have hs := h.slope_strict_mono_adjacent ha hb hlt hgt
    rw [h₁,h₂,sub_zero,zero_sub,div_lt_div_iff₀ (sub_pos.mpr hlt) (sub_pos.mpr hgt)] at hs
    by_contra! hn
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hab.le)]
  · intro hlt
    have hs := h.slope_strict_mono_adjacent ha hx hab hlt
    rw [h₁,h₂,sub_self,zero_div, lt_div_iff₀ (sub_pos.mpr hlt)] at hs
    linarith

def score (A B z : ℝ) := z * Real.log z - A*z + B

theorem score_convex (A B : ℝ) : StrictConvexOn ℝ (Ici (0:ℝ)) (score A B) := by
  simpa only [score,sub_neg_eq_add] using subtract_line Real.strictConvexOn_mul_log A (-B)

theorem score_cont (A B : ℝ) : Continuous (score A B) :=
  (Real.continuous_mul_log.sub (continuous_const.mul continuous_id)).add continuous_const

theorem score_large {A B : ℝ} (hb : 0 < B) {z : ℝ} (hz : Real.exp A < z) :
    0 < score A B z := by
  have hx := (exp_pos _).trans hz
  have hs := (lt_log_iff_exp_lt hx).mpr hz
  unfold score
  nlinarith [mul_pos hx (sub_pos.mpr hs)]

/-- The two crossings are obtained using the zero mass, continuity and
the explicit logarithmic score. No sign pattern is an input. -/
theorem score_zeros {Z D : ℝ → ℝ} {A B : ℝ} (hb : 0 < B)
    (hz : Z 0 = 0) (hc : ContinuousOn Z (Ici 0)) (ht : Tendsto Z atTop atTop)
    (hd : Continuous D) (hi : Integrable D) (hm : (∫ x, D x) = 0)
    (hw : ∀ x : ℝ, ∃ w : ℝ, 0 < w ∧ D x = w * score A B (Z (x^2))) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ score A B (Z a) = 0 ∧ score A B (Z b) = 0 := by
  have h₀ : 0 < score A B (Z 0) := by simpa [hz,score] using hb
  obtain ⟨x,hx⟩ : ∃ x, D x < 0 := by
    by_contra! hn
    obtain ⟨w,hp,hw'⟩ := hw 0
    have hd₀ : 0 < D 0 := by rw [hw',zero_pow (by decide : 2 ≠ 0)]; exact mul_pos hp h₀
    exact (integral_pos_of_integrable_nonneg_nonzero hd hi hn hd₀.ne').ne' hm
  obtain ⟨w,hp,hx'⟩ := hw x
  have hneg : score A B (Z (x^2)) < 0 := by
    rw [hx'] at hx
    exact neg_of_mul_neg_right hx hp.le
  obtain ⟨y,hy,hy'⟩ := ((eventually_gt_atTop (x^2)).and
    (ht.eventually (eventually_gt_atTop (Real.exp A)))).exists
  have hpos := score_large hb hy'
  let G := score A B ∘ Z
  have hg : ContinuousOn G (Ici 0) := (score_cont A B).comp_continuousOn hc
  obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc' (sq_nonneg x)
    (hg.mono Icc_subset_Ici_self) (show (0:ℝ) ∈ Icc (G (x^2)) (G 0) from ⟨hneg.le,h₀.le⟩)
  obtain ⟨b,hb',hb''⟩ := intermediate_value_Icc hy.le (hg.mono
    (show Icc (x^2) y ⊆ Ici (0:ℝ) from fun u hu => (sq_nonneg x).trans hu.1))
    (show (0:ℝ) ∈ Icc (G (x^2)) (G y) from ⟨hneg.le,hpos.le⟩)
  have hu : 0 < a := ha.1.lt_of_ne (by rintro rfl; exact h₀.ne ha'.symm)
  have hv : a < x^2 := ha.2.lt_of_ne (by rintro rfl; exact hneg.ne ha')
  exact ⟨a,b,hu,hv.trans_le hb'.1,ha',hb''⟩


end Lp.Diagonal
end
