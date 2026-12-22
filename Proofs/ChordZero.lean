import ChordFamily

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}


theorem comparison_lower (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : y ∈ Ioo (0:ℝ) 1) :
    1 - 2/√π * comparison q (rho q) y < 3*theta q/8 * y/(1-y) := by
  have hp := sqrt_pos.mpr pi_pos
  have ht := (theta_range hq).1
  have hg : gammaLobe q ≤ 1 := by unfold gammaLobe; linarith
  have hv := sub_pos.mpr hy.2
  let z := 1/(1-y)
  have hz : 1 < z := (one_lt_div hv).mpr (sub_lt_self _ hy.1)
  have hz' : chart 1 z = y := by
    rw [chart,show 1/z = 1-y from one_div_one_div _,sub_sub_cancel,div_one]
  have hl := (curve_strict hq hg).lt_slope_of_hasDerivWithinAt
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz.le) hz (curve_deriv hq one_pos)
  rw [slope_def_field,curve,curve,hz',comparisonExt_pos q hy.1,
    chart_one,comparisonExt_zero,lt_div_iff₀ (sub_pos.mpr hz)] at hl
  have he : z-1 = y/(1-y) := by
    unfold z
    field_simp
    ring
  rw [he] at hl
  field_simp at hl ⊢
  linarith only [hl]

theorem comparison_lower_n (hq : q ∈ Ioo (0:ℝ) (1/2)) {n : ℕ} (hn : 3 ≤ n) :
    1 - 2/√π * comparison q (rho q) (1/(n:ℝ)) < 3*theta q/8 / ((n:ℝ)-1) := by
  have h₁ : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have h₀ := zero_lt_one.trans h₁
  have hy : 1/(n:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨one_div_pos.mpr h₀,(div_lt_one h₀).mpr h₁⟩
  apply (comparison_lower hq hy).trans_eq
  rw [show 1-1/(n:ℝ) = ((n:ℝ)-1)/n by field_simp]
  field_simp

end Lp.Arc.Fourier
end

#print axioms Lp.Arc.Fourier.comparisonExt_deriv
#print axioms Lp.Arc.Fourier.comparison_lower_n

