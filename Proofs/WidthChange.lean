import WidthCharge

/-! Scaling a width and changing its base density commute with the
Bochner integral. The common-law formula extends to the product of
all the remaining widths. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Width
variable {p a b t : ℝ} {m : ℕ}

theorem law_change (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (G : ℝ → ℝ) :
    (∫ x, G x ∂law p b) = ∫ x, ratio p a b x * G x ∂law p a := by
  rw [Layers.width_integral hp ha, Layers.width_integral hp hb]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  have hx₀ : 0 < x := hx
  rw [Layers.d_power hp ha hx₀,Layers.d_power hp hb hx₀,ratio,
    div_rpow ha.le hb.le,Real.rpow_neg ha.le,Real.rpow_neg hb.le]
  rw [show -(b^(-p))*x^p = -(b^(-p)-a^(-p))*x^p + -(a^(-p))*x^p by ring, exp_add]
  field_simp

theorem width_density_unit (p a x : ℝ) :
    Layers.d p a x = (a^2)⁻¹ * Layers.d p 1 (x/a) := by
  unfold Layers.d
  rw [div_one,one_pow]
  ring

theorem law_scale (hp : 2 < p) (ha : 0 < a) (ht : 0 < t) (G : ℝ → ℝ) :
    (∫ x, G x ∂law p (a*t)) = t⁻¹ * ∫ x, G (t*x) ∂law p a := by
  rw [Layers.width_integral hp ha, Layers.width_integral hp (mul_pos ha ht)]
  have he (x : ℝ) :
      Layers.d p a x * G (t*x) = t^2 * (Layers.d p (a*t) (t*x) * G (t*x)) := by
    rw [width_density_unit p a,width_density_unit p (a*t),
      show t*x/(a*t) = x/a by field_simp,mul_pow]
    field_simp
  simp_rw [he]
  rw [integral_const_mul, Curv.posVol, integral_comp_mul_left_Ioi
    (fun u => Layers.d p (a*t) u * G u) 0 ht, mul_zero, smul_eq_mul]
  field_simp

theorem ratio_int (hp : 2 < p) (hb : 0 < b) (hle : b ≤ a) :
    Integrable (ratio p a b) (law p a) := by
  have ha := hb.trans_le hle
  letI := Layers.width_finite hp ha
  apply (integrable_const ((a/b)^(p+1))).mono' (ratio_meas _ _ _).aestronglyMeasurable
  filter_upwards [law_positive p a] with x hx
  rw [Real.norm_of_nonneg (ratio_pos ha hb p _).le]
  exact ratio_max hp hb hle hx

theorem ratio_set (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (s : Set ℝ) (hs : MeasurableSet s) :
    ENNReal.ofReal (∫ x in s, ratio p a b x ∂law p a) = law p b s := by
  letI := Layers.width_finite hp hb
  have h := law_change hp ha hb (s.indicator (fun _ => 1))
  simp_rw [← Set.indicator_mul_right, mul_one, integral_indicator hs] at h
  rw [← h,setIntegral_const,smul_eq_mul,mul_one,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

def ratios (p a : ℝ) (d : Fin m → ℝ) (y : Fin m → ℝ) := ∏ i, ratio p a (d i) (y i)

theorem ratios_pos (ha : 0 < a) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) (p : ℝ) (y : Fin m → ℝ) :
    0 < ratios p a d y :=
  Finset.prod_pos fun i _ => ratio_pos ha (hd i) _ _

theorem ratios_meas (p a : ℝ) (d : Fin m → ℝ) : Measurable (ratios p a d) := by
  unfold ratios ratio
  fun_prop

theorem body_change_measure (hp : 2 < p) (ha : 0 < a)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i ∧ d i ≤ a) :
    bodyLaw p d = (bodyLaw p (fun _ => a)).withDensity (fun y => ENNReal.ofReal (ratios p a d y)) := by
  letI : ∀ i, IsFiniteMeasure (law p (d i)) := fun i => Layers.width_finite hp (hd i).1
  letI := Layers.width_finite hp ha
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),bodyLaw,Measure.restrict_pi_pi]
  have hf (i : Fin m) : Integrable (ratio p a (d i)) ((law p a).restrict (s i)) :=
    (ratio_int hp (hd i).1 (hd i).2).integrableOn
  have hi : Integrable (ratios p a d) (Measure.pi fun i => (law p a).restrict (s i)) :=
    Integrable.fintype_prod (f := fun i => ratio p a (d i)) hf
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun y => (ratios_pos ha (fun i => (hd i).1) p y).le)]
  unfold ratios
  rw [integral_fintype_prod_eq_prod (E := fun _ => ℝ) (fun i => ratio p a (d i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun x =>
      (ratio_pos ha (hd i).1 p x).le)]
  exact Finset.prod_congr rfl fun i _ => ratio_set hp ha (hd i).1 (s i) (hs i)

theorem body_change (hp : 2 < p) (ha : 0 < a)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i ∧ d i ≤ a) (G : (Fin m → ℝ) → ℝ) :
    (∫ y, G y ∂bodyLaw p d) = ∫ y, ratios p a d y * G y ∂bodyLaw p (fun _ => a) := by
  rw [body_change_measure hp ha hd,integral_withDensity_eq_integral_toReal_smul
    (ratios_meas _ _ _).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (ratios_pos ha (fun i => (hd i).1) p y).le,smul_eq_mul]

end Lp.Width
end
