import ShapeDerivative

/-! Joint continuity of the interval profiles, and measurability of
their conditional means (including when a denominator vanishes). -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Width
variable {ι X : Type*} [TopologicalSpace X]
  {s : Finset ι} {F : ℝ → ℝ} {M : ℝ} {w z v : X → ℝ} {y : X → ι → ℝ}

theorem integral_cont {f : X → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (hw : Continuous w) (hz : Continuous z) :
    Continuous (fun x => ∫ t in w x..z x, f x t) := by
  have h (x : X) : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  have he (x : X) : (∫ t in w x..z x, f x t) =
      (∫ t in (0:ℝ)..z x, f x t) - ∫ t in (0:ℝ)..w x, f x t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((h x).intervalIntegrable 0 (w x)) ((h x).intervalIntegrable (w x) (z x))]
    ring
  simp_rw [he]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf hz).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf hw)

theorem boxes_joint (h : Continuous F) (l : List ι) (hy : Continuous y) (hv : Continuous v) :
    Continuous fun x => boxes (l.map (y x)) F (v x) := by
  induction l generalizing X with
  | nil => exact h.comp hv
  | cons i l ih =>
    simp only [List.map_cons,boxes,box]
    have hi := (continuous_apply i).comp hy
    exact integral_cont (f := fun x => boxes (l.map (y x)) F)
      (ih (hy.comp continuous_fst) continuous_snd) (hv.sub hi) (hv.add hi)

namespace BoundedShape
variable (h : BoundedShape F M)
include h

theorem joint (s : Finset ι) (hy : Continuous y) (hw : Continuous w) (hz : Continuous z) :
    Continuous (fun x => H F (w x) (z x) (widths s (y x))) := by
  simp_rw [h.eval]
  exact (boxes_joint h.smooth.cont s.toList hy (hz.sub hw)).sub
    (boxes_joint h.smooth.cont s.toList hy (hz.add hw))

theorem jointW (s : Finset ι) (hy : Continuous y) (hw : Continuous w) (hz : Continuous z) :
    Continuous (fun x => partW F (w x) (z x) (widths s (y x))) := by
  simp_rw [h.formulaW]
  exact (boxes_joint h.smooth.cont1 s.toList hy (hz.sub hw)).neg.sub
    (boxes_joint h.smooth.cont1 s.toList hy (hz.add hw))

theorem jointZ (s : Finset ι) (hy : Continuous y) (hw : Continuous w) (hz : Continuous z) :
    Continuous (fun x => partZ F (w x) (z x) (widths s (y x))) := by
  simp_rw [h.formulaZ]
  exact (boxes_joint h.smooth.cont1 s.toList hy (hz.sub hw)).sub
    (boxes_joint h.smooth.cont1 s.toList hy (hz.add hw))

theorem joint_motion (s : Finset ι) (hy : Continuous y) (hw : Continuous w) (hz : Continuous z) :
    Continuous (fun x => motion F (w x) (z x) (widths s (y x))) :=
  (hz.mul (h.jointZ s hy hw hz)).sub (hw.mul (h.jointW s hy hw hz))

theorem jointY [DecidableEq ι] (s : Finset ι) (i : ι)
    (hy : Continuous y) (hw : Continuous w) (hz : Continuous z) :
    Continuous (fun x => partY F (w x) (z x) s (y x) i) := by
  change Continuous (fun x => partW F (y x i) (w x) (z x :: widths (s.erase i) (y x)))
  simp_rw [h.formulaW,boxes,box]
  have hv := (continuous_apply i).comp hy
  have ht := boxes_joint h.smooth.cont1 (s.erase i).toList (hy.comp continuous_fst)
    (continuous_snd : Continuous (fun z : X × ℝ => z.2))
  let G := fun x => boxes (widths (s.erase i) (y x)) (deriv F)
  exact (integral_cont (f := G) ht ((hw.sub hv).sub hz) ((hw.sub hv).add hz)).neg.sub
    (integral_cont (f := G) ht ((hw.add hv).sub hz) ((hw.add hv).add hz))
end BoundedShape

theorem box_joint (h : Continuous F) (s : Finset ι) (hy : Continuous y)
    (hz : Continuous z) (hv : Continuous v) :
    Continuous fun x => box (z x) (boxes (widths s (y x)) F) (v x) :=
  integral_cont (f := fun x => boxes (widths s (y x)) F)
    (boxes_joint h s.toList (hy.comp continuous_fst) continuous_snd) (hv.sub hz) (hv.add hz)

theorem moment_joint (h : Continuous F) (s : Finset ι) (hy : Continuous y)
    (hv : Continuous v) (hw : Continuous w) (hz : Continuous z) :
    Continuous fun x => widthMoment (boxes (widths s (y x)) F) (v x) (w x) (z x) :=
  integral_cont (f := fun x u => u * box (z x) (boxes (widths s (y x)) F) (v x-u))
    (continuous_snd.mul (box_joint h s (hy.comp continuous_fst) (hz.comp continuous_fst)
      ((hv.comp continuous_fst).sub continuous_snd))) hw.neg hw

theorem total_joint (h : Continuous F) (s : Finset ι) (hy : Continuous y)
    (hv : Continuous v) (hw : Continuous w) (hz : Continuous z) :
    Continuous fun x => totalWidth (boxes (widths s (y x)) F) (v x) (w x) (z x) := by
  simp_rw [totalWidth_box]
  exact integral_cont (f := fun x => box (z x) (boxes (widths s (y x)) F))
    (box_joint h s (hy.comp continuous_fst) (hz.comp continuous_fst) continuous_snd)
    (hv.sub hw) (hv.add hw)

theorem widthMean_meas [MeasurableSpace X] [OpensMeasurableSpace X]
    (h : Continuous F) (s : Finset ι) (hy : Continuous y)
    (hv : Continuous v) (hw : Continuous w) (hz : Continuous z) :
    Measurable fun x => widthMean (boxes (widths s (y x)) F) (v x) (w x) (z x) :=
  (moment_joint h s hy hv hw hz).measurable.div (total_joint h s hy hv hw hz).measurable

end Lp.Width
end
