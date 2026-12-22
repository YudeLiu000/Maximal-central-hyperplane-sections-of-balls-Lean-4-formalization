import LowScale
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Algebra.Module.Determinant

/-! Appendix, Step 2. Product exponential law and the simultaneous
change of the r exponential coordinates, conditional on E₁ = t. -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Low.AllDim
variable {p t : ℝ} {r : ℕ}

def orthant (r : ℕ) : Set (Fin r → ℝ) := Set.univ.pi fun _ => Ioi 0

theorem orthant_meas (r : ℕ) : MeasurableSet (orthant r) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)

theorem orthant_pos {x : Fin r → ℝ} (hx : x ∈ orthant r) (i : Fin r) :
    0 < x i := Set.mem_univ_pi.mp hx i

/-- Product law in Lebesgue coordinates on the positive orthant. -/
theorem sample_density (r : ℕ) :
    samples r = (volume.restrict (orthant r)).withDensity
      (fun e => ENNReal.ofReal (∏ i, exp (-(e i)))) := by
  have hint : Integrable (fun t : ℝ => exp (-t)) Curv.posVol :=
    integrableOn_exp_neg_Ioi 0
  apply Measure.pi_eq
  intro S hS
  have hi (i : Fin r) : Integrable (fun t : ℝ => exp (-t)) (Curv.posVol.restrict (S i)) :=
    hint.restrict
  have hprod := Integrable.fintype_prod (f := fun _ : Fin r => fun t : ℝ => exp (-t))
    (μ := fun i => Curv.posVol.restrict (S i)) hi
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS),orthant,volume_pi,
    Measure.restrict_pi_pi,Measure.restrict_pi_pi]
  change (∫⁻ e : Fin r → ℝ, ENNReal.ofReal (∏ i, exp (-(e i)))
    ∂Measure.pi (fun i => Curv.posVol.restrict (S i))) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hprod
    (Eventually.of_forall fun _ => Finset.prod_nonneg (fun _ _ => (exp_pos _).le)),
    integral_fintype_prod_eq_prod (E := fun _ : Fin r => ℝ)
      (fun _ : Fin r => fun t : ℝ => exp (-t)),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg fun _ => (exp_pos _).le)]
  apply Finset.prod_congr rfl
  intro i _
  rw [exponential,withDensity_apply _ (hS i),
    ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall fun _ => (exp_pos _).le)]

theorem sample_formula (g : (Fin r → ℝ) → ℝ) :
    (∫ e, g e ∂samples r) = ∫ e in orthant r, exp (-(∑ i, e i)) * g e := by
  have hm : Measurable (fun e : Fin r → ℝ => ENNReal.ofReal (∏ i, exp (-(e i)))) := by
    fun_prop
  rw [sample_density,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg (fun _ _ => (exp_pos _).le)),
    ← Real.exp_sum,Finset.sum_neg_distrib,smul_eq_mul]

def ratio_map (p t : ℝ) (x : Fin r → ℝ) : Fin r → ℝ := fun i => t * x i ^ p

open ContinuousLinearMap in
def ratio_linear (p t : ℝ) (x : Fin r → ℝ) : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) :=
  pi (fun i => ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv (fun z : ℝ => t*z^p) (x i))).comp (proj i))

theorem ratio_differential (p t : ℝ) {x : Fin r → ℝ} (hx : x ∈ orthant r) :
    HasFDerivAt (ratio_map p t) (ratio_linear p t x) x := by
  rw [ratio_linear]
  apply hasFDerivAt_pi.mpr
  intro i
  have hi := HasFDerivAt.comp x (ratio_deriv p t (orthant_pos hx i)).differentiableAt.hasDerivAt.hasFDerivAt
    (hasFDerivAt_apply (𝕜 := ℝ) i x)
  exact hi

theorem ratio_det (p t : ℝ) {x : Fin r → ℝ} (hx : x ∈ orthant r) :
    (ratio_linear p t x).det = (p*t)^r * ∏ i, x i ^ (p-1) := by
  rw [ratio_linear,ContinuousLinearMap.det_pi]
  simp_rw [ContinuousLinearMap.det_one_smulRight]
  exact ratio_jacobian p t (orthant_pos hx)

theorem ratio_injective (hp : 2 < p) (ht : 0 < t) :
    InjOn (ratio_map p t) (orthant r) := by
  intro x hx y hy he
  ext i
  have h₁ : x i ^ p = y i ^ p := mul_left_cancel₀ ht.ne' (congrFun he i)
  have hp₀ : 0 < p := by linarith
  exact (Real.rpow_left_inj (orthant_pos hx i).le (orthant_pos hy i).le hp₀.ne').mp h₁

theorem ratio_image (hp : 2 < p) (ht : 0 < t) :
    ratio_map p t '' orthant r = orthant r := by
  have hp₀ : 0 < p := by linarith
  ext e
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact Set.mem_univ_pi.mpr fun i =>
      mul_pos ht (Real.rpow_pos_of_pos (orthant_pos hx i) p)
  intro he
  refine ⟨fun i => (e i / t) ^ (1/p),Set.mem_univ_pi.mpr ?_,?_⟩
  · exact fun i => Real.rpow_pos_of_pos (div_pos (orthant_pos he i) ht) _
  ext i
  change t * ((e i / t) ^ (1/p)) ^ p = e i
  rw [← Real.rpow_mul (div_pos (orthant_pos he i) ht).le, one_div_mul_cancel hp₀.ne',
    Real.rpow_one,mul_div_cancel₀ _ ht.ne']

/-- The change of variables is in one r-dimensional integral. -/
theorem ratio_substitution (hp : 2 < p) (ht : 0 < t) (g : (Fin r → ℝ) → ℝ) :
    (∫ e, g e ∂samples r) = ∫ x in orthant r,
      ((p*t)^r * ∏ i, x i ^ (p-1)) * (exp (-(t * ∑ i, x i ^ p)) * g (ratio_map p t x)) := by
  have hp₀ : 0 < p := by linarith
  rw [sample_formula, ← ratio_image hp ht (r := r),
    integral_image_eq_integral_abs_det_fderiv_smul volume (orthant_meas r)
      (fun x hx => (ratio_differential p t hx).hasFDerivWithinAt) (ratio_injective hp ht),
    ratio_image hp ht]
  apply setIntegral_congr_fun (orthant_meas r)
  intro x hx
  have hprod : 0 < ∏ i, x i ^ (p-1) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (orthant_pos hx i) _
  dsimp only
  rw [ratio_det p t hx,abs_of_pos (mul_pos (pow_pos (mul_pos hp₀ ht) _) hprod),smul_eq_mul]
  simp only [ratio_map,Finset.mul_sum]

end Lp.Low.AllDim
end

#print axioms Lp.Low.AllDim.ratio_substitution
