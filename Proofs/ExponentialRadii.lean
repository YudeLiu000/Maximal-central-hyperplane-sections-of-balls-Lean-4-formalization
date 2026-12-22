import LowMove

/-! Appendix, lines 1829–1833. Each integration uses a fresh independent
unit exponential. The radius inside a normalized box is E^(1/p)/J. -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Low
open Curv Layers Overlap
variable {p : ℝ}

def exponential : Measure ℝ := posVol.withDensity fun e => ENNReal.ofReal (exp (-e))

theorem exp_integral (g : ℝ → ℝ) :
    (∫ e, g e ∂exponential) = ∫ e in Ioi (0:ℝ), exp (-e)*g e := by
  have hm : Measurable (fun e : ℝ => ENNReal.ofReal (exp (-e))) := by fun_prop
  rw [exponential,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [posVol,ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]

instance exponential_prob : IsProbabilityMeasure exponential := by
  have h : (∫ _ : ℝ, (1:ℝ) ∂exponential) = 1 := by
    rw [exp_integral]
    simp only [mul_one,integral_exp_neg_Ioi_zero]
  simp only [integral_const,smul_eq_mul,mul_one,measureReal_def] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

theorem exponential_pos : ∀ᵐ t ∂exponential, 0 < t := by
  rw [ae_iff,exponential]
  exact withDensity_absolutelyContinuous _ _ (ae_iff.mp
    (show ∀ᵐ t ∂posVol, 0 < t from ae_restrict_mem measurableSet_Ioi))

theorem exponential_radii (hp : 2 < p) (g : ℝ → ℝ) :
    (∫ x, g x ∂radii p) = ∫ t, g (t^(1/p)) ∂exponential := by
  have hp₀ : 0 < p := by linarith
  rw [exp_integral,← integral_comp_rpow_Ioi_of_pos hp₀,radii_eq hp]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr₀ : 0 < r := hr
  rw [dens,smul_eq_mul,← Real.rpow_mul hr₀.le,mul_one_div_cancel hp₀.ne',Real.rpow_one]
  ring

theorem exp_power_map (hp : 2 < p) :
    exponential.map (fun e => e^(1/p)) = radii p := by
  letI := prob hp
  have hm : Measurable (fun r : ℝ => r^(1/p)) := by fun_prop
  ext s hs
  have hi := exponential_radii hp (s.indicator (fun _ => (1:ℝ)))
  rw [← integral_map hm.aemeasurable
    ((measurable_const.indicator hs).aestronglyMeasurable)] at hi
  simp only [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one,measureReal_def] at hi
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hi.symm

def R (p t : ℝ) := t^(1/p) / J p

theorem R_moment (hp : 2 < p) (j : ℕ) :
    (∫ e, R p e ^ j ∂exponential) = m p j := by
  simp only [R,div_pow]
  rw [integral_div,← exponential_radii hp (fun x => x^j),moment hp,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (Jpos hp).ne')]

theorem radius_tail (hp : 2 < p) (x : ℝ) :
    (∫ t, (Ici |x|).indicator (fun _ => (1:ℝ)) (R p t) ∂exponential) =
      exp (-|J p*x|^p) := by
  have hj := Jpos hp
  have hp₀ : 0 < p := by linarith
  have ht : 0 ≤ |J p*x|^p := by positivity
  rw [exp_integral]
  have he : (∫ t in Ioi (0:ℝ), exp (-t) *
      (Ici |x|).indicator (fun _ => (1:ℝ)) (R p t)) =
      ∫ t in Ioi (0:ℝ), (Ici (|J p*x|^p)).indicator (fun t => exp (-t)) t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht'
    have ht₀ : 0 < t := ht'
    have hiff : |x| ≤ R p t ↔ |J p*x|^p ≤ t := by
      rw [R,le_div_iff₀ hj,abs_mul,abs_of_pos hj,mul_comm |x|,
        ← Real.rpow_le_rpow_iff (by positivity : 0 ≤ J p * |x|)
          (by positivity : 0 ≤ t^(1/p)) hp₀,
        ← Real.rpow_mul ht₀.le,one_div_mul_cancel hp₀.ne',Real.rpow_one]
    simp only [Set.indicator,mem_Ici,hiff]
    split <;> simp
  rw [he,integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  have h : (Ici (|J p*x|^p) ∩ Ioi 0 : Set ℝ) =ᵐ[volume] Ioi (|J p*x|^p) := by
    filter_upwards [show ∀ᵐ t ∂(volume : Measure ℝ), t ≠ |J p*x|^p by
      simp [ae_iff,measure_singleton]] with t hne
    change ((|J p*x|^p ≤ t) ∧ 0 < t) = (|J p*x|^p < t)
    exact propext ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm hne),
      fun h => ⟨h.le,ht.trans_lt h⟩⟩
  rw [setIntegral_congr_set h,integral_exp_neg_Ioi]

theorem radius_probability (hp : 2 < p) (x : ℝ) :
    exponential.real {e | |x| ≤ R p e} = exp (-|J p*x|^p) := by
  have hm : MeasurableSet {e | |x| ≤ R p e} :=
    measurableSet_le measurable_const (by unfold R; fun_prop)
  have h := radius_tail hp x
  change (∫ e, ({e | |x| ≤ R p e} : Set ℝ).indicator (fun _ => (1:ℝ)) e
    ∂exponential) = _ at h
  simpa only [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] using h

theorem scaled_density (hp : 2 < p) (x : ℝ) :
    J p * f p 1 (J p*x) = (1/2) * exponential.real {t | |x| ≤ R p t} := by
  rw [radius_probability hp,f,c,div_one]
  have hj := Jpos hp
  field_simp

theorem box_mixture (hp : 2 < p) (x : ℝ) :
    f p 1 x = c p * (∫ r, (Ici |x|).indicator (fun _ => (1:ℝ)) r ∂radii p) := by
  have hj := Jpos hp
  have h := scaled_density hp (x/J p)
  have hm : MeasurableSet {e | |x/J p| ≤ R p e} :=
    measurableSet_le measurable_const (by unfold R; fun_prop)
  have hi : (∫ t, ({e | |x/J p| ≤ R p e} : Set ℝ).indicator (fun _ => (1:ℝ)) t ∂exponential) =
      exponential.real {e | |x/J p| ≤ R p e} := by
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
  rw [mul_div_cancel₀ _ hj.ne',← hi] at h
  rw [exponential_radii hp,c]
  have he (t : ℝ) : |x/J p| ≤ R p t ↔ |x| ≤ t^(1/p) := by
    rw [R,abs_div,abs_of_pos hj,div_le_div_iff_of_pos_right hj]
  simp only [Set.indicator,mem_setOf_eq,he] at h
  simp only [Set.indicator,mem_Ici]
  field_simp
  linarith only [h]

end Lp.Low
end
#print axioms Lp.Low.radius_probability
#print axioms Lp.Low.box_mixture
