import ChordCurvature

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}


def lens (q y u : ℝ) := √(invLobe q (y*u) / y)

theorem lens_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) (y : ℝ) : Continuous (lens q y) :=
  (((invLobe_cont hq).comp (continuous_const.mul continuous_id')).div_const y).sqrt

theorem lens_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (hu : 0 < u) :
    0 < lens q y u := sqrt_pos.mpr (div_pos (invLobe_inside hq (mul_pos hy hu)).1 hy)

theorem lens_sq (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (u : ℝ) :
    (lens q y u)^2 = invLobe q (y*u)/y :=
  sq_sqrt (div_nonneg (invLobe_range hq _).1 hy.le)

theorem lens_mono (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) :
    StrictMonoOn (lens q y) (Ioi 0) := by
  intro u hu v hv huv
  have ha : 0 < y*u := mul_pos hy hu
  have hb : 0 < y*v := mul_pos hy hv
  exact sqrt_lt_sqrt (div_nonneg (invLobe_range hq _).1 hy.le)
    (div_lt_div_of_pos_right (invLobe_mono hq ha.le hb.le (mul_lt_mul_of_pos_left huv hy)) hy)

theorem lens_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (u : ℝ) :
    lens q y u ≤ √(rho q^2 / y) :=
  sqrt_le_sqrt (div_le_div_of_nonneg_right (invLobe_spec hq _).1.2 hy.le)

theorem lens_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) :
    IntegrableOn (fun u => exp (-u)*lens q y u) (Ioi 0) := by
  apply ((integrableOn_exp_neg_Ioi 0).integrable.mul_const (√(rho q^2/y))).mono'
    (((continuous_id.neg.rexp).mul (lens_cont hq y)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change ‖exp (-u)*lens q y u‖ ≤ _
  rw [Real.norm_of_nonneg (mul_pos (exp_pos _) (lens_pos hq hy (show 0 < u from hu))).le]
  exact mul_le_mul_of_nonneg_left (lens_bound hq hy _) (exp_pos _).le

theorem phi_square_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (y u : ℝ) :
    IntegrableOn (fun t => (phiLobe q (y*t))^2) (Ioo 0 u) :=
  (((phiLobe_cont hq).comp (continuous_const.mul continuous_id')).pow 2).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self

theorem lens_norm (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (hu : 0 < u) :
    (∫ t in Ioo (0:ℝ) u, (phiLobe q (y*t))^2) = (lens q y u)^2 := by
  have hc : Continuous (fun t => invLobe q (y*t)/y) :=
    ((invLobe_cont hq).comp (continuous_const.mul continuous_id')).div_const y
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) u) :
      HasDerivAt (fun t => invLobe q (y*t)/y) ((phiLobe q (y*t))^2) t := by
    apply (((invLobe_deriv hq (mul_pos hy ht.1)).comp t
      ((hasDerivAt_id' t).const_mul y)).div_const y).congr_deriv
    rw [phi_sq hq,mul_one,mul_div_cancel_right₀ _ hy.ne']
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.le hc.continuousOn
    (f' := fun t => (phiLobe q (y*t))^2) hd
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hu.le).mpr (phi_square_int hq y u))
  rw [intervalIntegral.integral_of_le hu.le,integral_Ioc_eq_integral_Ioo,mul_zero,
    invLobe_zero hq,zero_div,sub_zero] at he
  exact he.trans (lens_sq hq hy u).symm

theorem lens_lower (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (hu : 0 < u) :
    √u*phiLobe q (y*u) ≤ lens q y u := by
  have hh : IntegrableOn (fun _ : ℝ => (phiLobe q (y*u))^2) (Ioo (0:ℝ) u) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have he := setIntegral_mono_on hh (phi_square_int hq y u) measurableSet_Ioo
    (fun t ht => pow_le_pow_left₀ (phiLobe_pos hq _).le
      ((phiLobe_anti hq).antitoneOn (mul_pos hy ht.1).le (mul_pos hy hu).le
        (mul_le_mul_of_nonneg_left ht.2.le hy.le)) 2)
  rw [lens_norm hq hy hu,setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioo,
    sub_zero,ENNReal.toReal_ofReal hu.le] at he
  apply (sq_le_sq₀ (mul_pos (sqrt_pos.mpr hu) (phiLobe_pos hq _)).le (lens_pos hq hy hu).le).mp
  rwa [mul_pow,sq_sqrt hu.le]

theorem phi_cross_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (y v u : ℝ) :
    IntegrableOn (fun t => phiLobe q (y*t)*phiLobe q (v*t)) (Ioo 0 u) :=
  (((phiLobe_cont hq).comp (continuous_const.mul continuous_id')).mul
    ((phiLobe_cont hq).comp (continuous_const.mul continuous_id'))).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self

theorem lens_cross (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (hv : 0 < v) (hu : 0 < u) :
    (∫ t in Ioo (0:ℝ) u, phiLobe q (y*t)*phiLobe q (v*t)) ≤ lens q y u*lens q v u := by
  have h₁ := lens_pos hq hy hu
  have h₂ := lens_pos hq hv hu
  have hi := (phi_square_int hq y u).integrable.const_mul ((lens q v u)^2)
  have hj := (phi_square_int hq v u).integrable.const_mul ((lens q y u)^2)
  have hk := (phi_cross_int hq y v u).integrable.const_mul (2*lens q y u*lens q v u)
  have he := integral_mono hk (hi.add hj) (fun t => by
    simp only [Pi.add_apply]
    linarith only [sq_nonneg (lens q v u*phiLobe q (y*t)-lens q y u*phiLobe q (v*t))])
  simp only [Pi.add_apply] at he
  rw [integral_add hi hj,integral_const_mul, integral_const_mul,integral_const_mul,
    lens_norm hq hy hu,lens_norm hq hv hu] at he
  apply le_of_mul_le_mul_left _ (mul_pos h₁ h₂)
  linarith only [he]

end Lp.Arc.Fourier
end

