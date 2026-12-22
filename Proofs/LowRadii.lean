import BoxLayers

/-! The radii E^(1/p) before division by J, and their moments. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Low
open Layers Overlap Curv
variable {p : ℝ}

def m (p : ℝ) (j : ℕ) := Real.Gamma (1+(j:ℝ)/p)/(J p)^j

theorem Jpos (hp : 2 < p) : 0 < J p := by
  have : 0 < p := by linarith
  exact Real.Gamma_pos_of_pos (by positivity)

theorem m_pos (hp : 2 < p) (j : ℕ) : 0 < m p j := by
  have : 0 < p := by linarith
  exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (pow_pos (Jpos hp) _)

theorem m_one (hp : 2 < p) : m p 1 = 1 := by
  simp only [m,Nat.cast_one,pow_one]
  exact div_self (Jpos hp).ne'

def radii (p : ℝ) : Measure ℝ := ENNReal.ofReal (c p)⁻¹ • Width.law p 1

def dens (p x : ℝ) := p*x^(p-1)*exp (-x^p)

theorem radii_pos (_hp : 2 < p) : ∀ᵐ x ∂radii p, 0 < x := by
  unfold radii
  rw [ae_iff, Measure.smul_apply, ae_iff.mp (Triple.law_pos p 1)]
  simp

theorem to_width (hp : 2 < p) (g : ℝ → ℝ) :
    (∫ x, g x ∂Width.law p 1) = c p * (∫ x, g x ∂radii p) := by
  have hc := c_pos hp
  rw [radii, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,← mul_assoc, mul_inv_cancel₀ hc.ne',one_mul]

theorem radii_eq (hp : 2 < p) (g : ℝ → ℝ) :
    (∫ x, g x ∂radii p) = ∫ x, dens p x * g x ∂posVol := by
  apply mul_left_cancel₀ (c_pos hp).ne'
  rw [← to_width hp, width_integral hp one_pos, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  rw [d_power hp one_pos hx,dens]
  simp only [Real.one_rpow,neg_one_mul]
  ring

theorem moment (hp : 2 < p) (j : ℕ) :
    (∫ x, x^j ∂radii p) = m p j * (J p)^j := by
  have hp₀ : 0 < p := by linarith
  rw [radii_eq hp,m,div_mul_cancel₀ _ (pow_ne_zero _ (Jpos hp).ne')]
  calc
    _ = p * ∫ x, wt p 1 (p-1+j) x ∂posVol := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
      rw [dens,wt,Real.rpow_add (show 0 < x from hx),Real.rpow_natCast,neg_one_mul]
      ring
    _ = _ := by
      rw [wt_integral hp₀ one_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]),Real.one_rpow,
        show (p-1+j+1)/p = 1+j/p by field_simp; ring]
      field_simp

theorem power_int (hp : 2 < p) (j : ℕ) : Integrable (fun x => x^j) (radii p) := by
  by_contra hn
  have h := moment hp j
  rw [integral_undef hn] at h
  exact (mul_pos (m_pos hp j) (pow_pos (Jpos hp) j)).ne h

theorem prob (hp : 2 < p) : IsProbabilityMeasure (radii p) := by
  have hi := power_int hp 0
  simp only [pow_zero] at hi
  letI := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp hi
  have h := moment hp 0
  simp [m,measureReal_def] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

theorem mean (hp : 2 < p) : (∫ x, x ∂radii p) = J p := by
  simpa [m_one hp] using moment hp 1

theorem fourth_int (hp : 2 < p) : Integrable (fun r => (1+|r|)^4) (radii p) := by
  letI := prob hp
  refine ((integrable_const (16:ℝ)).add ((power_int hp 4).const_mul 16)).mono'
    (by fun_prop) ?_
  filter_upwards [radii_pos hp] with x hx
  rw [Pi.add_apply,Real.norm_of_nonneg (by positivity),abs_of_pos hx]
  rcases le_total x 1 with h|h
  · nlinarith [pow_le_pow_left₀ (by positivity) (show 1+x ≤ 2 by linarith) 4,
      show 0 ≤ x^4 by positivity]
  nlinarith [pow_le_pow_left₀ (by positivity) (show 1+x ≤ 2*x by linarith) 4]

end Lp.Low
end
#print axioms Lp.Low.moment
#print axioms Lp.Low.prob
