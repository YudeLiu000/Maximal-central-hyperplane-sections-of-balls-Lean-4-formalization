import OverlapSign
import BetaAverages

noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Overlap
variable {q x : ℝ}

theorem difference_maximum (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1)
    (hz : deriv (fun r => U q r - V q r) x = 0) :
    ∀ y ∈ Icc (0:ℝ) 1, y ≠ x → U q y - V q y < U q x - V q x := by
  let f := fun r => U q r - V q r
  have hc : ContinuousOn f (Icc 0 1) :=
    ((U_cont hq.1 hq.2).continuousOn.sub (V_continuous hq)).mono Icc_subset_Ici_self
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1)
      (h : deriv (fun r => -f r) t = 0) :
      0 < deriv (deriv (fun r => -f r)) t := by
    have he : deriv (fun r => -f r) = fun r => -deriv f r := funext fun _ => deriv.fun_neg
    rw [he,deriv.fun_neg]
    rw [he,neg_eq_zero] at h
    exact neg_pos.mpr ((Manuscript.unconditionalOverlapData hq).critical _ ht h)
  have hz' : deriv (fun r => -f r) x = 0 := by rw [deriv.fun_neg]; exact neg_eq_zero.mpr hz
  have h := Arc.criticalMinimum hc.neg hd hx hz'
  exact fun y hy hne => neg_lt_neg_iff.mp (h.least y hy hne)

end Lp.Overlap
end

#print axioms Lp.Overlap.beta_averages

#print axioms Lp.Overlap.V_positive
#print axioms Lp.Overlap.difference_maximum

