import NormalSlice
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The rank-one Gaussian comparison used for the citations in the opening
section. A diagonal change of variables followed by orthogonal slicing
reduces the directional dependence to the convex function t ↦ 1/√t. -/
noncomputable section
open MeasureTheory Real Set
open scoped RealInnerProductSpace
namespace Lp.Cited

variable {n m : ℕ}

private def gaussian (b : E m) (K : ℝ) (z : E m) :=
  exp (-K * ⟪b,z⟫^2) * exp (-‖z‖^2)

private theorem gaussian_cont (b : E m) (K : ℝ) : Continuous (gaussian b K) := by
  unfold gaussian
  fun_prop

private theorem gaussian_int (b : E (n+1)) {K : ℝ} (hK : 0 ≤ K) :
    Integrable (gaussian b K) := by
  have hg : Integrable (fun z : E (n+1) => exp (-‖z‖^2)) := by
    have hi := integrable_fun_norm_addHaar (volume : Measure (E (n+1)))
      (f := fun t : ℝ => exp (-t^2))
    norm_num [smul_eq_mul] at hi
    apply hi.mpr
    have ht := integrableOn_rpow_mul_exp_neg_mul_sq (show (0:ℝ) < 1 by norm_num)
      (show (-1:ℝ) < n by exact lt_of_lt_of_le neg_one_lt_zero (Nat.cast_nonneg _))
    simpa using ht
  apply hg.mono' (gaussian_cont b K).aestronglyMeasurable
  filter_upwards with z
  rw [gaussian,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (exp_pos _).le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) (sq_nonneg _)))

private def normalMass (n : ℕ) := √π * ∫ x : E n, exp (-‖x‖^2)

private theorem gaussian_slice (b : E (n+1)) (hb : b ≠ 0) {K : ℝ} (hK : 0 ≤ K) :
    (∫ z, gaussian b K z) = normalMass n / √(1 + K*‖b‖^2) := by
  have hp := norm_pos_iff.mpr hb
  let u := ‖b‖⁻¹ • b
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have hbu : ‖b‖ • u = b := smul_inv_smul₀ hp.ne' b
  let e := Density.frame u (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  have hinner (s : ℝ) (x : E n) : ⟪b,Density.shift e s x⟫ = ‖b‖ * s := by
    calc
      _ = ⟪‖b‖ • u,Density.shift e s x⟫ := by rw [hbu]
      _ = _ := by rw [real_inner_smul_left,Density.inner_shift e hu]
  have he (s : ℝ) (x : E n) :
      gaussian b K (Density.shift e s x) =
        exp (-(1+K*‖b‖^2)*s^2) * exp (-‖x‖^2) := by
    rw [gaussian,hinner,Density.norm_shift_sq e hu,← exp_add,← exp_add]
    congr 1
    ring
  rw [Density.integral_shift e hu (gaussian_int b hK)]
  simp_rw [he,integral_const_mul]
  rw [integral_mul_const,integral_gaussian,Real.sqrt_div Real.pi_pos.le,normalMass]
  ring

private def stretch (r : Fin m → ℝ) (hr : ∀ i, 0 < r i) : E m ≃ₗ[ℝ] E m where
  toFun z := WithLp.toLp 2 (fun i => √(r i) * z i)
  invFun z := WithLp.toLp 2 (fun i => z i / √(r i))
  left_inv z := by
    ext i
    exact mul_div_cancel_left₀ (z i) (Real.sqrt_pos.mpr (hr i)).ne'
  right_inv z := by
    ext i
    exact mul_div_cancel₀ (z i) (Real.sqrt_pos.mpr (hr i)).ne'
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp [mul_left_comm]

private def dualStretch (r : Fin m → ℝ) (a : E m) : E m :=
  WithLp.toLp 2 (fun i => a i / √(r i))

private theorem stretched_gaussian (a : E m) (r : Fin m → ℝ) (hr : ∀ i, 0 < r i)
    (K : ℝ) (z : E m) :
    exp (-K * ⟪a,z⟫^2) * (∏ i, exp (-r i * (z i)^2)) =
      gaussian (dualStretch r a) K (stretch r hr z) := by
  have hdot : ⟪dualStretch r a,stretch r hr z⟫ = ⟪a,z⟫ := by
    rw [PiLp.inner_apply,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [RCLike.inner_apply,conj_trivial]
    change (√(r i)*z i)*(a i/√(r i)) = z i*a i
    rw [mul_comm,← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hr i)).ne',mul_comm]
  rw [gaussian,hdot,← Real.exp_sum,Lp.norm_sq,← Finset.sum_neg_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  change -r i * (z i)^2 = -(√(r i) * z i)^2
  rw [mul_pow,Real.sq_sqrt (hr i).le,neg_mul]

private theorem gaussian_model (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : E (n+1), ‖a‖ = 1 →
      (∫ z : E (n+1), Real.exp (-K * ⟪a,z⟫^2) * ∏ i, Real.exp (-r i * (z i)^2)) =
        C * (√(1 + K * ∑ i, (a i)^2/r i))⁻¹ := by
  let D : E (n+1) →ₗ[ℝ] E (n+1) := (stretch r hr).toLinearMap
  have hD : LinearMap.det D ≠ 0 := (stretch r hr).isUnit_det'.ne_zero
  have hM : 0 ≤ normalMass n :=
    mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => (exp_pos _).le)
  refine ⟨|(LinearMap.det D)⁻¹| * normalMass n,mul_nonneg (abs_nonneg _) hM,?_⟩
  intro a ha
  let b := dualStretch r a
  have hne : b ≠ 0 := by
    intro h
    have he : a = 0 := by
      ext i
      have hi := congrArg (fun x : E (n+1) => x i) h
      change a i / √(r i) = 0 at hi
      exact (div_eq_zero_iff.mp hi).resolve_right (Real.sqrt_pos.mpr (hr i)).ne'
    simp [he] at ha
  have hs : ‖b‖^2 = ∑ i, (a i)^2/r i := by
    rw [Lp.norm_sq]
    apply Finset.sum_congr rfl
    intro i _
    change (a i / √(r i))^2 = _
    rw [div_pow,Real.sq_sqrt (hr i).le]
  have hmap : (∫ z, gaussian b K (D z)) =
      ∫ z, gaussian b K z ∂Measure.map D volume :=
    (integral_map D.continuous_of_finiteDimensional.measurable.aemeasurable
      (gaussian_cont b K).aestronglyMeasurable).symm
  simp_rw [stretched_gaussian a r hr K]
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hD,
    integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (abs_nonneg _),
    gaussian_slice b hne hK,hs] at hmap
  change (∫ z, gaussian b K (D z)) = _
  rw [hmap]
  ring

private theorem invsqrt_support {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    3*u - x ≤ 2*u*√u * (√x)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (Real.sqrt_pos.mpr hx)]
  have aux (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (3*b^2 - a^2)*a ≤ 2*b^2*b := by
    nlinarith only [mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ a+2*b by positivity)]
  simpa only [Real.sq_sqrt hx.le,Real.sq_sqrt hu.le] using
    aux (√x) (√u) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Jensen's inequality for the inverse square root, via its supporting line. -/
private theorem invsqrt_jensen (w t : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (ht : ∀ i, 0 < t i) {u : ℝ} (hu : 0 < u)
    (he : ∑ i, w i * t i = u) :
    (√u)⁻¹ ≤ ∑ i, w i * (√(t i))⁻¹ := by
  have hb : (∑ i, w i * (3*u - t i)) ≤
      ∑ i, (2*u*√u) * (w i * (√(t i))⁻¹) := by
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm (2*u*√u)]
    exact mul_le_mul_of_nonneg_left (invsqrt_support (ht i) hu) (hw i)
  simp_rw [mul_sub] at hb
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul,he,← Finset.mul_sum] at hb
  apply le_of_mul_le_mul_left _ (show 0 < 2*u*√u by positivity)
  rw [mul_assoc (2*u),mul_inv_cancel₀ (Real.sqrt_pos.mpr hu).ne',mul_one]
  exact (show 2*u = 3*u-u by ring).le.trans hb

theorem gauss_compare (a : E (n+1)) (ha : ‖a‖ = 1) (r : Fin (n+1) → ℝ)
    (hr : ∀ i, 0 < r i) (K : ℝ) (hK : 0 ≤ K) :
    (∫ z : E (n+1), Real.exp (-K * ⟪a,z⟫^2) * ∏ i, Real.exp (-r i * (z i)^2)) ≤
      ∑ i, (a i)^2 * ∫ z : E (n+1), Real.exp (-K * ⟪EuclideanSpace.single i (1:ℝ),z⟫^2) *
        ∏ j, Real.exp (-r j * (z j)^2) := by
  obtain ⟨C,hC,h⟩ := gaussian_model r hr K hK
  have hs : ∑ i, (a i)^2 = 1 := by rw [← Lp.norm_sq,ha,one_pow]
  have hc (i : Fin (n+1)) :
      (∫ z : E (n+1), Real.exp (-K * ⟪EuclideanSpace.single i (1:ℝ),z⟫^2) *
        ∏ j, Real.exp (-r j * (z j)^2)) = C * (√(1 + K * (1/r i)))⁻¹ := by
    rw [h (EuclideanSpace.single i (1:ℝ)) (by simp),Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [EuclideanSpace.single_apply,hj]
    · simp
  have ht (i : Fin (n+1)) : 0 < 1 + K * (1/r i) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hK (one_div_pos.mpr (hr i)).le)
  have hu : 0 < 1 + K * ∑ i, (a i)^2/r i := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hK (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hr i).le))
  have he : ∑ i, (a i)^2*(1 + K*(1/r i)) = 1 + K * ∑ i, (a i)^2/r i := by
    simp_rw [mul_add,mul_one]
    rw [Finset.sum_add_distrib,hs,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h a ha]
  have fac (i : Fin (n+1)) (t : ℝ) : (a i)^2 * (C*t) = C*((a i)^2*t) := by ring
  simp_rw [hc,fac]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (invsqrt_jensen _ _ (fun i => sq_nonneg (a i)) hs ht hu he) hC

end Lp.Cited
end

