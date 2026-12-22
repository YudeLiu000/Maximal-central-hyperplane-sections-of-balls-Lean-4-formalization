import FullDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Space

def split : E 3 ≃ᵐ ℝ × E 2 := (EuclideanSpace.measurableEquiv (Fin 3)).trans
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2+1) => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin 2)).symm))

theorem split_preserves : MeasurePreserving split := by
  have h₁ := EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)
  have h₂ := volume_preserving_piFinSuccAbove (fun _ : Fin (2+1) => ℝ) 0
  have h₃ := (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).symm
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod h₃).comp (h₂.comp h₁)

def pt (t : ℝ) (y : E 2) := split.symm (t,y)

theorem pt_first (t : ℝ) (y : E 2) : pt t y 0 = t := by
  exact congrArg Prod.fst (split.apply_symm_apply (t,y))

theorem pt_tail (t : ℝ) (y : E 2) (i : Fin 2) : pt t y (Fin.succ i) = y i := by
  have h := congrArg (fun z : ℝ × E 2 => z.2 i) (split.apply_symm_apply (t,y))
  change pt t y ((0:Fin 3).succAbove i) = y i at h
  simpa using h

theorem pt_norm (t : ℝ) (y : E 2) : ‖pt t y‖^2 = t^2+‖y‖^2 := by
  rw [norm_sq,norm_sq,Fin.sum_univ_succ,pt_first]
  simp_rw [pt_tail]

theorem pt_sub (s t : ℝ) (y z : E 2) : pt s y - pt t z = pt (s-t) (y-z) := by
  ext i
  cases i using Fin.cases with
  | zero => simp only [PiLp.sub_apply,pt_first]
  | succ i => simp only [PiLp.sub_apply,pt_tail]

theorem pt_cont : Continuous (Function.uncurry pt) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (f := fun z : ℝ × E 2 => (pt z.1 z.2).ofLp)
  apply continuous_pi
  intro i
  change Continuous (fun z : ℝ × E 2 => pt z.1 z.2 i)
  cases i using Fin.cases with
  | zero => simp only [pt_first];fun_prop
  | succ i => simp only [pt_tail];fun_prop

theorem across (t : ℝ) : Continuous (pt t) :=
  pt_cont.comp (continuous_const.prodMk continuous_id)

theorem plane_int (g : ℝ → ℝ) :
    Integrable (fun y : E 2 => g (‖y‖^2)) ↔ IntegrableOn g (Ioi 0) := by
  have h := integrable_fun_norm_addHaar (volume : Measure (E 2)) (f := fun r => g (r^2))
  have h' := integrableOn_Ioi_comp_rpow_iff' g (by norm_num : (2:ℝ) ≠ 0)
  norm_num [Real.rpow_two] at h h'
  exact h.trans h'

theorem plane_integral (g : ℝ → ℝ) :
    (∫ y : E 2, g (‖y‖^2)) = π * ∫ u in Ioi (0:ℝ), g u := by
  have h := integral_fun_norm_addHaar (volume : Measure (E 2)) (fun r => g (r^2))
  have h' := integral_comp_rpow_Ioi_of_pos (g := g) (by norm_num : (0:ℝ) < 2)
  norm_num [Real.rpow_two,Measure.real_def,Real.pi_pos.le,smul_eq_mul,nsmul_eq_mul] at h h'
  simp_rw [mul_assoc] at h'
  rw [integral_const_mul] at h'
  rw [h,← h']
  ring

end Lp.Space
end
