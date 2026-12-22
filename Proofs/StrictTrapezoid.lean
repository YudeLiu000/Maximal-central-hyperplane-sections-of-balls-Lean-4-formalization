import MaximalSections
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! A one-dimensional proof of the radial convolution step. -/
noncomputable section
open Set Real MeasureTheory
namespace Lp.Radial
variable {G : ℝ → ℝ} {a b : ℝ}

theorem strict_trapezoid (hc : Continuous G) (hv : StrictConvexOn ℝ (Ici 0) G)
    (ha : 0 ≤ a) (hab : a < b) :
    (∫ u in a..b, G u) < (b-a)/2*(G a + G b) := by
  have hb := ha.trans hab.le
  have hstrict (x : ℝ) (hx : x ∈ Ioo a b) :
      G x + G (a+b-x) < G a + G b := by
    let l := (b-x)/(b-a)
    let r := (x-a)/(b-a)
    have hl : 0 < l := div_pos (sub_pos.mpr hx.2) (sub_pos.mpr hab)
    have hr : 0 < r := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hab)
    have hd := sub_pos.mpr hab
    have he : l+r=1 := by dsimp [l,r]; field_simp; ring
    have h₁ := hv.2 (show a ∈ Ici 0 from ha) (show b ∈ Ici 0 from hb) hab.ne hl hr he
    have h₂ := hv.2 (show a ∈ Ici 0 from ha) (show b ∈ Ici 0 from hb) hab.ne hr hl
      ((add_comm r l).trans he)
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      show l*a+r*b=x by dsimp [l,r];field_simp;ring] at h₁
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      show r*a+l*b=a+b-x by dsimp [l,r];field_simp;ring] at h₂
    linarith only [h₁,h₂,congrArg (fun c => c*(G a + G b)) he]
  have hg : Continuous (fun x => G (a+b-x)) := by fun_prop
  obtain ⟨c,hc'⟩ := nonempty_Ioo.mpr hab
  have he := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (g := fun _ => G a + G b) hab (hc.add hg).continuousOn continuousOn_const
    (by
      intro x hx
      rcases hx.2.eq_or_lt with rfl|hx'
      · simp [add_comm]
      · exact (hstrict x ⟨hx.1,hx'⟩).le)
    ⟨c,Ioo_subset_Icc_self hc',hstrict c hc'⟩
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left G,add_sub_cancel_left,add_sub_cancel_right,
    intervalIntegral.integral_const,smul_eq_mul] at he
  linarith

end Lp.Radial
end
