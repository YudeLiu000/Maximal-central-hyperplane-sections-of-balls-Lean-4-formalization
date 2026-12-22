import FamilyPower
import FamilyZeros
import Restore4Peak
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! The two intervals cited in §4, lines 804–805. These are consequences
of the estimates in the paper and use no external hypothesis. -/
noncomputable section
open Set Real
namespace Lp.Arc.Fourier
open LobeFamily
variable {q y : ℝ}

private theorem variance_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    sigma q ^ 2 ≤ 2/3 := by
  have hq₀ := hq.1
  have hg := Real.Gamma_pos_of_pos (by positivity : 0 < 1+q)
  have hj : Gamma (1+q) ≤ 1 := by
    have h := Real.convexOn_Gamma.2 (show (1:ℝ) ∈ Ioi (0:ℝ) from mem_Ioi.mpr zero_lt_one)
      (show (2:ℝ) ∈ Ioi (0:ℝ) by norm_num) (show 0 ≤ 1-q by linarith [hq.2]) hq₀.le
      (by ring)
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      show (1-q)*1+q*2 = 1+q by ring, Gamma_one,show (2:ℝ)=1+1 by norm_num,
      Gamma_add_one one_ne_zero,Gamma_one] at h
    linarith
  have hc := Moments.C_strict (Ioo_subset_Icc_self hq) (right_mem_Icc.mpr
    (show (0:ℝ) ≤ 1/2 by norm_num)) hq.2
  rw [Moments.C_eq hq₀,Moments.endpoints.2.1,div_lt_iff₀ hg] at hc
  have hs := hc.le.trans (mul_le_of_le_one_right (sqrt_nonneg _) hj)
  have hsq := pow_le_pow_left₀ (by unfold sigma; positivity) hs 2
  rw [sq_sqrt (by positivity : (0:ℝ) ≤ 2/π)] at hsq
  apply hsq.trans
  exact div_le_div_of_nonneg_left zero_le_two (by norm_num) (by linarith [pi_gt_three])

theorem power_to_three (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : y ∈ Icc (0:ℝ) 3) :
    H q y ≤ (max 0 (1 - theta q*y))^(1/theta q) := by
  rcases le_total y (rho q^2/2) with h|h
  · have hb := power_lobe hq (x:=2*y) ⟨by linarith [hy.1],by linarith⟩
    rw [show theta q*(2*y)/2 = theta q*y by ring] at hb
    exact hb
  obtain ⟨R,hR,he,hf,-⟩ := slope_first hq
  have hD := slope_first_bound hq ((sq_nonneg _).trans_lt hR) he hf
  have h13 := (fourzeros hq).2.1
  have hp : ∀ z ∈ Ico 0 (R/2), 0 < D q z :=
    fun z hz => mul_pos two_pos (hf _ ⟨mul_nonneg zero_le_two hz.1,by linarith [hz.2]⟩)
  rw [show 16/((1-theta q)*(2+5*theta q)) =
    2*(8/((1-theta q)*(2+5*theta q))) by ring] at hD
  exact (H_through_min hq (show rho q^2/2<R/2 by linarith) hp
    ⟨h,by linarith [hy.2]⟩).trans (Real.rpow_nonneg (le_max_left _ _) _)

/-- Both bounds quoted from Brazitikos and Eskenazis, Proposition 9. -/
theorem BE_proposition_nine (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    (∀ y ∈ Icc (0:ℝ) 1, H q y ≤ (max 0 (1-theta q*y))^(1/theta q)) ∧
    (3 ≤ 1/q → ∀ y ∈ Icc (0:ℝ) (9/2*sigma q^2),
      H q y ≤ (max 0 (1-theta q*y))^(1/theta q)) := by
  refine ⟨fun _ hy => power_to_three hq ⟨hy.1,by linarith [hy.2]⟩,?_⟩
  intro _ y hy
  exact power_to_three hq ⟨hy.1,by linarith [variance_bound hq,hy.2]⟩

end Lp.Arc.Fourier
end
#print axioms Lp.Arc.Fourier.BE_proposition_nine
