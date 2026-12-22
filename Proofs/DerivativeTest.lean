import TestDensity
import ZeroMoments
import Mathlib.MeasureTheory.Integral.Pi

/-! The secant test for the convolution of the remaining coordinates. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Density
open Diagonal
variable {q : ℝ} {n : ℕ}

theorem g_density (hq : q ∈ Ioo (0:ℝ) (1/2)) : FourierTail.Density (g q) := by
  rw [standard_eq hq]
  exact FourierTail.standard_density hq.1

theorem g_maximum (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) : g q x ≤ Real.exp (logNormal q) := by
  apply Real.exp_le_exp.mpr
  exact sub_le_self _ (Real.rpow_nonneg
    (mul_nonneg (Diagonal.sigma_pos hq.1).le (Real.sqrt_nonneg _)) _)

def marg (n : ℕ) (q : ℝ) (z : Fin n → ℝ) := ∏ i, g q (z i)

theorem marg_one (n : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    (∫ z, marg n q z) = 1 := by
  unfold marg
  rw [integral_fintype_prod_volume_eq_pow,(g_density hq).mass,one_pow]

theorem marg_int (n : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) : Integrable (marg n q) := by
  by_contra hh
  exact one_ne_zero ((marg_one n hq).symm.trans (integral_undef hh))

def sliceKernel (n : ℕ) (q y : ℝ) (z : Fin n → ℝ) := marg n q z * g q (√y - ∑ i, z i)

theorem slice_meas (n : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) (y : ℝ) :
    AEStronglyMeasurable (sliceKernel n q y) volume := by
  have hg := (g_density hq).cont
  exact (marg_int n hq).aestronglyMeasurable.mul
    (hg.comp (show Continuous (fun z : Fin n → ℝ => √y - ∑ i, z i) by fun_prop)).aestronglyMeasurable

theorem slice_dom (hq : q ∈ Ioo (0:ℝ) (1/2)) (y : ℝ) (z : Fin n → ℝ) :
    ‖sliceKernel n q y z‖ ≤ Real.exp (logNormal q) * marg n q z := by
  have hg := (g_density hq).pos
  have hm : 0 ≤ marg n q z := Finset.prod_nonneg fun i _ => (hg _).le
  rw [sliceKernel,Real.norm_of_nonneg (mul_nonneg hm (hg _).le),mul_comm]
  exact mul_le_mul_of_nonneg_right (g_maximum hq _) hm

theorem test_continuous (n : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) : Continuous (test n q) := by
  apply continuous_of_dominated (slice_meas n hq)
    (fun y => Eventually.of_forall (slice_dom hq y)) ((marg_int n hq).const_mul (Real.exp (logNormal q)))
  exact Eventually.of_forall fun z => continuous_const.mul
    ((g_density hq).cont.comp (Real.continuous_sqrt.sub continuous_const))

theorem test_bounded (n : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) (y : ℝ) :
    ‖test n q y‖ ≤ Real.exp (logNormal q) := by
  refine (norm_integral_le_of_norm_le ((marg_int n hq).const_mul (Real.exp (logNormal q)))
    (Eventually.of_forall (slice_dom hq y))).trans_eq ?_
  rw [integral_const_mul,marg_one n hq,mul_one]

theorem dg_moment_zero (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Integrable (dg q) ∧ (∫ x, dg q x) = 0 := by
  simpa only [pow_zero,one_mul] using dg_zero_moment hq (j := 0) (Or.inl rfl)

theorem test_integrable (n : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Integrable (fun x => test n q (x^2) * dg q x) := by
  refine ((dg_moment_zero hq).1.norm.const_mul (Real.exp (logNormal q))).mono'
    (((test_continuous n hq).comp (show Continuous (fun x : ℝ => x^2) by fun_prop)).mul
      (dg_cont hq)).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (test_bounded n hq _) (norm_nonneg _)

theorem test_positive (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hc : StrictConvexOn ℝ (Ici 0) (test n q)) :
    0 < ∫ x, test n q (x^2) * dg q x := by
  have h₂ := dg_zero_moment hq (j := 2) (Or.inr rfl)
  have hh : MomentData (dg q) (test n q) (powerCoord q) (slopeSigma q) (q*slopeC q) :=
    ⟨mul_pos hq.1 (slopeC_pos hq),power_zero hq.1,(Diagonal.power_cont hq.1).continuousOn,
      power_increases hq.1,power_unbounded hq.1,dg_cont hq,
      fun x => ⟨_,div_pos ((g_density hq).pos x) hq.1,dg_formula hq x⟩,
      hc,(test_continuous n hq).continuousOn,(dg_moment_zero hq).1,h₂.1,
      test_integrable n hq,(dg_moment_zero hq).2,h₂.2⟩
  exact hh.positive

end Lp.Density
end
#print axioms Lp.Density.test_positive
