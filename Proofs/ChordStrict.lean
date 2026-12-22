import ChordDerivative

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}


theorem support_strict (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) :
    StrictConvexOn ℝ (Ioi 1) (supportChord q v) := by
  have hc : ContinuousOn (supportChord q v) (Ioi 1) :=
    fun z hz => (chord_deriv hq hv hz).continuousAt.continuousWithinAt
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _) hc
  rw [interior_Ioi]
  intro z hz t ht h
  change 1 < z at hz
  change 1 < t at ht
  rw [(chord_deriv hq hv hz).deriv,(chord_deriv hq hv ht).deriv]
  apply div_lt_div_of_pos_right _ (gamma_pos hq)
  apply neg_lt_neg
  have hi : IntegrableOn (fun x => rescaled q v z x - rescaled q v t x) (Ioi 0) :=
    (rescaled_int hq hv hz).integrable.sub (rescaled_int hq hv ht).integrable
  rw [← sub_pos,← integral_sub (rescaled_int hq hv hz).integrable
    (rescaled_int hq hv ht).integrable]
  apply integral_pos_Ioi hi
  intro x hx
  rw [sub_pos,rescaled,rescaled]
  apply mul_lt_mul_of_pos_left _ (mul_pos (exp_pos _) hx)
  have hxz := mul_pos (zero_lt_one.trans hz) hx
  have hxt := mul_pos (zero_lt_one.trans ht) hx
  have h₁ := div_pos (mul_pos (sub_pos.mpr hz) hx) (gamma_pos hq)
  have h₂ := div_pos (mul_pos (sub_pos.mpr ht) hx) (gamma_pos hq)
  have hl := (tailJ_anti hq hv) (mem_Ioi.mpr hxz) (mem_Ioi.mpr hxt)
    (mul_lt_mul_of_pos_right h hx)
  have hp := (psiLobe_anti hq) (mem_Ici.mpr h₁.le) (mem_Ici.mpr h₂.le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_right h.le 1) hx.le) (gamma_pos hq).le)
  exact (mul_le_mul_of_nonneg_right hp (tailJ_pos hq hv hxt).le).trans_lt
    (mul_lt_mul_of_pos_left hl (psiLobe_pos hq _))

/-- Strict convexity of the integral in the z coordinate.  In fact the
argument applies on the whole open half line z > 1. -/
theorem major_strict (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictConvexOn ℝ (Ioi 1) (major q (rho q) (theta q)) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy hxy a b ha hb hab
  let z := a • x + b • y
  have hz : z ∈ Ioi (1:ℝ) := (convex_Ioi (1:ℝ) (𝕜 := ℝ)) hx hy ha.le hb.le hab
  let v := invCoord q z
  have hv : 0 < v := invCoord_pos hq hz
  have ht : supportChord q v z = √2 * major q (rho q) (theta q) z :=
    minor_equal hq hv
  have h₁ : supportChord q v x ≤ √2 * major q (rho q) (theta q) x :=
    minor_le hq (invCoord_pos hq hx) hv
  have h₂ : supportChord q v y ≤ √2 * major q (rho q) (theta q) y :=
    minor_le hq (invCoord_pos hq hy) hv
  have hh : supportChord q v z < a • supportChord q v x + b • supportChord q v y :=
    (support_strict hq hv).2 hx hy hxy ha hb hab
  rw [ht,smul_eq_mul,smul_eq_mul] at hh
  change major q (rho q) (theta q) z < _
  rw [smul_eq_mul,smul_eq_mul]
  apply lt_of_mul_lt_mul_left _ (sqrt_nonneg (2:ℝ))
  linarith only [hh,mul_le_mul_of_nonneg_left h₁ ha.le,mul_le_mul_of_nonneg_left h₂ hb.le]

/-- The strict field in ChordInputs. -/
theorem chord_strict (hq : q ∈ Ioo (0:ℝ) (1/2)) (m : ℕ) :
    StrictConvexOn ℝ (Icc (coord m (theta q) 1) (coord m (theta q) 0))
      (major q (rho q) (theta q)) := by
  have hθ := theta_range hq
  have ht : 0 < 1-2*theta q := by linarith [hθ.2]
  have hm : 0 ≤ (m:ℝ) := by positivity
  have he : fourth m 1 = 1/(2+(m:ℝ)) := by
    unfold fourth
    rw [one_pow,mul_one]
    norm_num
    field_simp
  have ha : 1 < coord m (theta q) 1 := by
    rw [coord,he]
    have h₀ : 0 < 1-(1-2*theta q)*(1/(2+(m:ℝ))) := by
      rw [← mul_div_assoc,mul_one,sub_pos,div_lt_one (by positivity)]
      linarith [hθ.1]
    rw [one_lt_div h₀]
    exact sub_lt_self _ (by positivity)
  have hs : Icc (coord m (theta q) 1) (coord m (theta q) 0) ⊆ Ioi 1 :=
    fun _ hx => ha.trans_le hx.1
  exact ⟨convex_Icc _ _,fun _ hx _ hy => (major_strict hq).2 (hs hx) (hs hy)⟩

end Lp.Arc.Fourier
end

#print axioms Lp.Arc.Fourier.chord_strict

