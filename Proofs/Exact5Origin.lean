import Restore5Bounds
import Restore5V

/-! §5, lines 1295–1301 and 1480–1491. Use the analytic continuation of δ
from Exact5Delta to prove uniform order-five estimates for the scaled density integral. -/

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace Lp.Overlap.Manuscript
variable {q r s d : ℝ}

theorem xi_radial (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    r * deriv (fun t => xi q t s) r = wStar q (r*s) * xi q r s := by
  have hv := scaled_unit hr hs
  have hp := star_pos hq hv
  have hd := ((star_diff hq _ hv).hasDerivAt.comp r
    ((hasDerivAt_id' r).mul_const s)).const_mul (s^2)
  rw [show deriv (fun t => xi q t s) r = _ from hd.deriv,wStar,xi]
  field_simp

theorem wStar_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    wStar q r ≤ 3 + |1 + 2*slope0 q| := by
  have hd := delta_range hq hr
  linarith only [wStar_upper hq hr,
    mul_le_mul_of_nonneg_right (neg_le_abs (1+2*slope0 q)) hd.1.le,
    mul_le_of_le_one_right (abs_nonneg (1+2*slope0 q)) hd.2.le]

/-- A single constant works simultaneously for every 0 < r ≤ d < 1
and every 0 < s < 1, for the function and its radial derivative. -/
theorem xi_fifth (hq : q ∈ Ioo (0:ℝ) (1/2)) (hd : d ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioc (0:ℝ) d, ∀ s ∈ Ioo (0:ℝ) 1,
      ‖xi q r s‖ ≤ C * s^5 ∧ ‖r * deriv (fun t => xi q t s) r‖ ≤ C * s^5 := by
  obtain ⟨D,H,_,_,_,he,ha,hD⟩ := delta_even_extension hq
  obtain ⟨G,hG,hM,_⟩ := M_extension hq
  have hc : ContinuousOn (fun u => H u * G u) (Icc 0 d) :=
    (ha.continuousOn.mul hG.continuousOn).mono (Icc_subset_Ico_right hd.2)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let K := 3 + |1+2*slope0 q|
  have hK : 1 ≤ K := by unfold K; linarith [abs_nonneg (1+2*slope0 q)]
  have hK' := zero_lt_one.trans_le hK
  refine ⟨K*(|B|+1),by positivity,?_⟩
  intro t ht z hz
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans_lt hd.2⟩
  have hv := scaled_unit ht' hz
  have hv' : t*z ∈ Icc (0:ℝ) d :=
    ⟨hv.1.le,(mul_le_of_le_one_right ht.1.le hz.2.le).trans ht.2⟩
  have he' : xi q t z = (H (t*z) * G (t*z)) * t^3 * z^5 := by
    rw [xi,LStar,← he hv,hD,hM hv.1.le,M,if_neg hv.1.ne']
    have ht₀ := ht.1
    have hz₀ := hz.1
    field_simp
  have hx : ‖xi q t z‖ ≤ (|B|+1)*z^5 := by
    rw [he',norm_mul,norm_mul,Real.norm_of_nonneg (pow_nonneg ht.1.le 3),
      Real.norm_of_nonneg (pow_nonneg hz.1.le 5)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht'.1.le ht'.2.le)).trans
        ((hB _ hv').trans (by linarith [le_abs_self B]))) (pow_nonneg hz.1.le _)
  rw [xi_radial hq ht' hz,norm_mul,Real.norm_of_nonneg (wStar_pos hq hv).le,mul_assoc K]
  exact ⟨hx.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hx) hK),
    mul_le_mul (wStar_bound hq hv) hx (norm_nonneg _) hK'.le⟩

end Lp.Overlap.Manuscript
end
#print axioms Lp.Overlap.Manuscript.delta_even_extension
#print axioms Lp.Overlap.Manuscript.xi_fifth
