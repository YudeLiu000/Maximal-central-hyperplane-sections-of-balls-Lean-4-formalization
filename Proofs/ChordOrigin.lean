import ChordSpeed

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}


def comparisonExt (q y : ℝ) := if y = 0 then √π/2 else comparison q (rho q) y

def layerDiff (q y u : ℝ) := exp (-u) * ((lens q y u - √(2*u))/y)

theorem lens_limit (hq : q ∈ Ioo (0:ℝ) (1/2)) (hu : 0 < u) :
    Tendsto (fun y => lens q y u) (𝓝[>] 0) (𝓝 (√(2*u))) := by
  have hi : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := ((normSq_limit hq hu).mul hi).add_const (2*u)
  rw [mul_zero,zero_add] at hh
  apply hh.sqrt.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : 0 < y := hy
  rw [normSqDiff,div_mul_cancel₀ _ hy'.ne',sub_add_cancel,
    sqrt_sq (lens_pos hq hy' hu).le]

theorem lens_slope (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (hu : 0 < u) :
    (lens q y u - √(2*u))/y = normSqDiff q y u/(lens q y u + √(2*u)) := by
  have hl := lens_pos hq hy hu
  have he : 0 < lens q y u + √(2*u) := by positivity
  rw [normSqDiff,eq_div_iff he.ne',div_mul_eq_mul_div,mul_comm (_ - _),← sq_sub_sq,sq_sqrt (by positivity)]

theorem power_identity (hu : 0 < u) :
    u^(5/2-1:ℝ)*√(2*u) = √2 * u^2 := by
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),mul_left_comm,Real.sqrt_eq_rpow u,
    ← Real.rpow_add hu,show ((5:ℝ)/2-1)+1/2 = 2 by norm_num,Real.rpow_two]

theorem layerDiff_limit (hq : q ∈ Ioo (0:ℝ) (1/2)) (hu : 0 < u) :
    Tendsto (fun y => layerDiff q y u) (𝓝[>] 0)
      (𝓝 ((-√2*theta q/4) * Mixing.gammaWeight (5/2) u)) := by
  have hp : 0 < √(2*u) := by positivity
  have hh := ((normSq_limit hq hu).div ((lens_limit hq hu).add_const (√(2*u)))
    (add_pos hp hp).ne').const_mul (exp (-u))
  have he : exp (-u) * ((-theta q*u^2)/(√(2*u)+√(2*u))) =
      (-√2*theta q/4) * Mixing.gammaWeight (5/2) u := by
    unfold Mixing.gammaWeight
    rw [← mul_div_assoc,div_eq_iff (add_pos hp hp).ne']
    have h := power_identity hu
    have h₁ := congrArg (fun t => exp (-u)*theta q*√2*t) h
    simp only at h₁
    have h₂ := congrArg (fun t => exp (-u)*theta q*u^2*t) (sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
    simp only at h₂
    linarith only [h₁,h₂]
  rw [he] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [layerDiff,lens_slope hq (show 0 < y from hy) hu]
  rfl

theorem layerDiff_meas (hq : q ∈ Ioo (0:ℝ) (1/2)) (y : ℝ) : Measurable (layerDiff q y) := by
  have hc := lens_cont hq y
  unfold layerDiff
  fun_prop

theorem normZero_int :
    IntegrableOn (fun u => exp (-u)*√(2*u)) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), exp (-u)*√(2*u)) = √2 * (√π/2) := by
  have hh : (fun u => exp (-u)*√(2*u)) =
      fun u => √2 * Mixing.gammaWeight (3/2) u := by
    ext u
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Mixing.gammaWeight,
      show (3:ℝ)/2-1=1/2 by norm_num]
    rw [← Real.sqrt_eq_rpow]
    ring
  rw [hh, integral_const_mul,show (∫ u in Ioi (0:ℝ), Mixing.gammaWeight (3/2) u) =
    Gamma (3/2) from (Gamma_eq_integral (by norm_num : (0:ℝ) < 3/2)).symm]
  refine ⟨(Mixing.gamma_int (by norm_num : (0:ℝ)<3/2)).integrable.const_mul _,?_⟩
  rw [show (3:ℝ)/2 = 1/2 + 1 by norm_num,Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
    Gamma_one_half_eq]
  ring

theorem layerDiff_integral (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) :
    (∫ u in Ioi (0:ℝ), layerDiff q y u) =
      √2 * slope (comparisonExt q) 0 y := by
  have he : (fun u => layerDiff q y u) =
      fun u => (exp (-u) * lens q y u - exp (-u)*√(2*u))/y := by
    ext u
    unfold layerDiff
    ring
  rw [he,integral_div,integral_sub (lens_int hq hy).integrable normZero_int.1.integrable,
    normZero_int.2,← comparison_layer hq hy,slope_def_field,comparisonExt,comparisonExt,
    if_neg hy.ne',if_pos rfl, sub_zero]
  ring

theorem comparisonExt_zero (q : ℝ) : comparisonExt q 0 = √π/2 := by
  simp [comparisonExt]

theorem comparisonExt_pos (q : ℝ) (hy : 0 < y) :
    comparisonExt q y = comparison q (rho q) y := if_neg hy.ne'

end Lp.Arc.Fourier
end



