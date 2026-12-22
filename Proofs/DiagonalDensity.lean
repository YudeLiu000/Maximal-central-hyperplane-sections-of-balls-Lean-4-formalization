import GeneralDensity

/-!
## One-dimensional normalization and the diagonal derivative

Separate the power sums in the full space and normalize using the
two-coordinate section. Its explicit logarithmic derivative cancels
the derivative of the factor 2^q.
-/
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Lp.Density

variable {n : ℕ} {q : ℝ}

private theorem prod_kernel (g : ℝ → ℝ) (n : ℕ) :
    (∫ x : Fin n → ℝ, ∏ i, g (x i)) = (∫ s, g s)^n := by
  induction n with
  | zero =>
    change (∫ x : Fin 0 → ℝ, ∏ i, g (x i) ∂Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))) = _
    simp [measureReal_def]
  | succ n ih =>
    let μ := fun _ : Fin (n+1) => (volume : Measure ℝ)
    change (∫ x : Fin (n+1) → ℝ, ∏ i, g (x i) ∂Measure.pi μ) = _
    have hm := (measurePreserving_piFinSuccAbove μ 0).symm
    calc
      _ = ∫ x : ℝ × (Fin n → ℝ), g x.1 * ∏ i, g (x.2 i) := by
        rw [← hm.integral_comp']
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
          Fin.zero_succAbove, cast_eq, Fin.cons_zero]
        rfl
      _ = _ := by rw [Measure.volume_eq_prod, pow_succ', ← ih, ← integral_prod_mul]

private theorem line_integral (hq : 0 < q) :
    (∫ x : ℝ, exp (-|x| ^ (1/q))) = 2 * Gamma (q+1) := by
  let f := fun x : ℝ => exp (-|x| ^ (1/q))
  have hm : Measurable f := by unfold f; fun_prop
  have he : (Neg.neg : ℝ → ℝ) ⁻¹' Iio 0 = Ioi 0 := by ext x; simp
  have h := Measure.restrict_map (μ := (volume : Measure ℝ))
    (measurable_neg : Measurable (Neg.neg : ℝ → ℝ)) (measurableSet_Iio (a := 0))
  rw [Measure.map_neg_eq_self, he, restrict_Iio_eq_restrict_Iic] at h
  have hhalf : (∫ x in Ioi (0:ℝ), f x) = Gamma (q+1) := by
    have hΓ := integral_exp_neg_rpow (one_div_pos.mpr hq)
    rw [one_div_one_div] at hΓ
    rw [← hΓ]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact congrArg (fun t : ℝ => exp (-t ^ (1/q))) (abs_of_pos hx)
  have hpos : ∀ x, 0 ≤ f x := fun x => (Real.exp_pos _).le
  change (∫ x, f x) = _
  rw [← hhalf, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hpos)
    hm.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hpos)
    hm.aestronglyMeasurable, ← lintegral_add_compl _ measurableSet_Ioi, compl_Ioi, h,
    lintegral_map hm.ennreal_ofReal measurable_neg]
  simp only [f, abs_neg, ← two_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat]

theorem kernel_volume (n : ℕ) (hq : 0 < q) :
    Gamma (1 + (n:ℝ)*q) * (volume (ballP n (1/q))).toReal =
      (2 * Gamma (q+1)) ^ n := by
  have h := Z_volume (LinearIsometry.id : E n →ₗᵢ[ℝ] E n) hq
  change Z (LinearIsometry.id : E n →ₗᵢ[ℝ] E n) q = Gamma (1+(n:ℝ)*q) * (volume (ballP n (1/q))).toReal at h
  rw [← h, ← line_integral hq, ← prod_kernel]
  have hm := EuclideanSpace.volume_preserving_measurableEquiv (Fin n)
  rw [← hm.integral_comp']
  apply integral_congr_ae
  filter_upwards with x
  change exp (-(∑ i, |x i| ^ (1/q))) = ∏ i, exp (-|x i| ^ (1/q))
  rw [← Finset.sum_neg_distrib, Real.exp_sum]

theorem ball_volume_formula (n : ℕ) (hq : 0 < q) :
    (volume (ballP n (1/q))).toReal =
      (2 * Gamma (q+1)) ^ n / Gamma (1 + (n:ℝ)*q) := by
  rw [← kernel_volume n hq, mul_div_cancel_left₀ _ (Real.Gamma_pos_of_pos (by positivity)).ne']

variable {a : E (n+1)} (e : E n ≃ₗᵢ[ℝ] plane a)

def normalized (a : E (n+1)) (q : ℝ) := sectionVol (1/q) a / scale (n+1) (1/q)

theorem normalized_formula (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    normalized a q = W 2 q * Z (embed e) q * factor (1/q) / (2 * Gamma (q+1)) ^ n := by
  have hq₀ := hq.1
  have hw : W 2 q = (factor (1/q))⁻¹ / G (1/q) := planar_pair (q_domain hq)
  have hs : scale (n+1) (1/q) = (volume (ballP n (1/q))).toReal * G (1/q) := rfl
  have hΓ := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + (n:ℝ)*q)
  have hΓ' := Real.Gamma_pos_of_pos (by positivity : 0 < q+1)
  have hg := G_pos (q_domain hq)
  have hf := factor_pos (1/q)
  rw [normalized, section_integral e hq₀, hs, ball_volume_formula n hq₀, hw]
  field_simp

include e in
theorem normalized_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) : 0 < normalized a q := by
  have hq₀ := hq.1
  have hΓ := Real.Gamma_pos_of_pos (by positivity : 0 < q+1)
  rw [normalized_formula e hq]
  exact div_pos (mul_pos (mul_pos (W_two_positive hq) (Z_pos _ hq)) (factor_pos _))
    (by positivity)

theorem normalized_log (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    log (normalized a q) = log (W 2 q) + log (Z (embed e) q) +
      (q * log 2 - log (√2)) - (n:ℝ) * (log 2 + log (Gamma (q+1))) := by
  have hq₀ := hq.1
  have hΓ := Real.Gamma_pos_of_pos (by positivity : 0 < q+1)
  have hw := W_two_positive hq
  have hz := Z_pos (embed e) hq
  have hf := factor_pos (1/q)
  rw [normalized_formula e hq, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) hf.ne', Real.log_mul hw.ne' hz.ne',
    Real.log_pow, Real.log_mul (by positivity) hΓ.ne', factor, one_div_one_div,
    Real.log_div (by positivity) (by positivity), Real.log_rpow two_pos]


/-- The normalized section as the trace of the product of the standardized
one-dimensional densities on the hyperplane. -/
theorem normalized_product (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    normalized a q = √(2 * Real.pi) * ∫ x : E n, ∏ i,
      (sigma q / (2 * Gamma (q+1)) * exp (-|sigma q * embed e x i| ^ (1/q))) := by
  let c := sigma q / (2 * Gamma (q+1))
  have hq₀ := hq.1
  have hΓ := Real.Gamma_pos_of_pos (by positivity : 0 < q+1)
  have hσ : 0 < sigma q := by
    unfold sigma
    exact Real.sqrt_pos.mpr (div_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos hq₀))
  have hk (x : E n) :
      (∏ i, (sigma q / (2 * Gamma (q+1)) * exp (-|sigma q * embed e x i| ^ (1/q)))) =
        c^(n+1) * K (embed e) q (sigma q • x) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      K, A, map_smul, ← Finset.sum_neg_distrib, Real.exp_sum]
    rfl
  have hc : √(2 * Real.pi) * √(2 / Real.pi) = 2 := by
    rw [← Real.sqrt_mul (by positivity), show 2 * Real.pi * (2 / Real.pi) = 2^2 by
      field_simp, Real.sqrt_sq (by norm_num)]
  have hw : W 2 q = (factor (1/q))⁻¹ / G (1/q) := planar_pair (q_domain hq)
  have hf := factor_pos (1/q)
  have hr : 0 < √(2 / Real.pi) := by positivity
  simp_rw [hk]
  rw [normalized_formula e hq, hw, G, one_div_one_div, add_comm (1:ℝ) q, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume _ (sigma q) (hR := hσ.le),
    smul_eq_mul, show Module.finrank ℝ (E n) = n by simp [E]]
  unfold c Z
  rw [show √(2 * Real.pi) = 2 / √(2 / Real.pi) from (eq_div_iff hr.ne').mpr hc, pow_succ, div_pow]
  field_simp

def slope (L : E n →ₗᵢ[ℝ] E (n+1)) (q : ℝ) :=
  Z₁ L q / Z L q + 3*q*Bounds.S (2*q) (q^2) - (n:ℝ) * LogDerivative.psi (q+1)

theorem normalized_log_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (fun s => log (normalized a s)) (slope (embed e) q) q := by
  have hq₀ := hq.1
  have hΓ : HasDerivAt (fun s => log (Gamma (s+1))) (LogDerivative.psi (q+1)) q := by
    simpa only [mul_one, Function.comp_def] using
      (LogDerivative.psi_deriv (by positivity : 0 < q+1)).comp q ((hasDerivAt_id' q).add_const 1)
  have hd := (((log_deriv_full hq).add (log_Z_deriv (embed e) hq)).add
    (((hasDerivAt_id' q).mul_const (log 2)).sub_const (log (√2)))).sub
      ((hΓ.const_add (log 2)).const_mul (n:ℝ))
  have he : 3*q*Bounds.S (2*q) (q^2) - log 2 + Z₁ (embed e) q / Z (embed e) q +
      1 * log 2 - (n:ℝ) * LogDerivative.psi (q+1) = slope (embed e) q := by
    unfold slope
    ring
  rw [he] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hq.1 hq.2] with s hs
  exact normalized_log e hs

theorem normalized_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (normalized a) (normalized a q * slope (embed e) q) q :=
  of_log_deriv hq (fun _ hs => normalized_pos e hs) (normalized_log_deriv e hq)

def diagonalFrame (n : ℕ) (hn : 1 ≤ n) : E n ≃ₗᵢ[ℝ] plane (diag (n+1) (n+1)) :=
  frame _ (by
    have hd : ‖diag (n+1) (n+1)‖ = 1 := by
      simpa only [arc_one] using arc_unit (show 2 ≤ n+1 by omega) zero_le_one
    exact norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero))

theorem W_deriv (hn : 1 ≤ n) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (W (n+1)) (W (n+1) q * slope (embed (diagonalFrame n hn)) q) q :=
  normalized_deriv (diagonalFrame n hn) hq

theorem deriv_pos_iff (hn : 1 ≤ n) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    0 < deriv (W (n+1)) q ↔
      ((n:ℝ) * LogDerivative.psi (q+1) - 3*q*Bounds.S (2*q) (q^2)) *
        Z (embed (diagonalFrame n hn)) q < Z₁ (embed (diagonalFrame n hn)) q := by
  have hW : 0 < W (n+1) q := normalized_pos (diagonalFrame n hn) hq
  rw [(W_deriv hn hq).deriv, mul_pos_iff_of_pos_left hW, slope,
    ← lt_div_iff₀ (Z_pos _ hq)]
  constructor <;> intro h <;> linarith

end Lp.Density
end
