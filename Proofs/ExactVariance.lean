import FourierTail
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.FourierTail
variable {q : ℝ}

theorem standard_scale (q : ℝ) : standard q = Layers.f (1/q) (1 / sigma q) := by
  funext x
  unfold standard Layers.f Layers.c Overlap.J
  rw [one_div_one_div,add_comm 1 q,one_div (sigma q),div_inv_eq_mul,div_inv_eq_mul,
    mul_comm x (sigma q),mul_comm _ (sigma q),div_eq_mul_inv]

theorem standard_law (hq : 0 < q) (T : ℝ → ℝ) :
    (∫ x, T (x / sigma q) * Layers.f (1/q) 1 x) = ∫ x, T x * standard q x := by
  have hσ := sigma_positive hq
  let F := fun x => T (x / sigma q) * Layers.f (1/q) 1 x
  have he (x : ℝ) : T x * standard q x = sigma q * F (sigma q * x) := by
    simp only [F,mul_div_cancel_left₀ _ hσ.ne',standard,Layers.f,Layers.c,div_one,
      Overlap.J,one_div_one_div,add_comm (1:ℝ) q]
    ring
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left,smul_eq_mul,abs_inv,abs_of_pos hσ,
    mul_inv_cancel_left₀ hσ.ne']

theorem chi_expectation (hq : 0 < q) (t : ℝ) :
    chi q t = ∫ x, Real.cos (t * (x / sigma q)) * Layers.f (1/q) 1 x :=
  (standard_law hq (fun x => Real.cos (t*x))).symm

theorem origin_density (hq : 0 < q) :
    2 * standard q 0 = sigma q / Overlap.J (1/q) := by
  rw [standard,mul_zero,abs_zero,Real.zero_rpow (one_div_pos.mpr hq).ne',neg_zero,exp_zero,
    mul_one,Overlap.J,one_div_one_div,add_comm (1:ℝ) q]
  ring

end Lp.FourierTail
end
