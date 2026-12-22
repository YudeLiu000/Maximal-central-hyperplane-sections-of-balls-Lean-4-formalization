import ArcFourier

/-! # Interpolation of the first lobe (§4)

The two distinct squared coordinates of the arc permit the two-point
form of Jensen's inequality. The resulting majorant is the manuscript's
integral I in the common z-coordinate. -/
noncomputable section
open MeasureTheory Set Real Filter Topology

namespace Lp.Arc.Fourier
open Lp.FourierTail

variable {m : ℕ} {q θ s ρ : ℝ}

def potential (q x : ℝ) := -Real.log (chi q (√x)) / x

def comparison (q ρ y : ℝ) :=
  (√(2 * y))⁻¹ * ∫ t in Ioc (0 : ℝ) ρ, chi q t ^ (1 / y)

def major (q ρ θ z : ℝ) :=
  comparison q ρ ((1 - 1 / z) / (1 - 2 * θ))

theorem major_coord (hθ : θ ∈ Ioo (0 : ℝ) (2/5)) :
    major q ρ θ (coord m θ s) = comparison q ρ (fourth m s) := by
  have hg : 0 < 1 - 2 * θ := by linarith [hθ.2]
  unfold major coord
  rw [one_div_one_div, sub_sub_cancel, mul_div_cancel_left₀ _ hg.ne']

theorem major_left (hq : 0 < q) (hθ : θ ∈ Ioo (0 : ℝ) (2/5)) :
    major q ρ θ (coord m θ 0) = P m q ρ 0 := by
  have h0 : chi q 0 = 1 := (standard_density hq).transform_zero
  rw [major_coord hθ]
  norm_num [comparison, fourth, P, F, U, h0, Real.rpow_two]

theorem major_right (hθ : θ ∈ Ioo (0 : ℝ) (2/5)) :
    major q ρ θ (coord m θ 1) = P m q ρ 1 := by
  rw [major_coord hθ]
  have h : fourth m 1 = 1 / (2 + (m : ℝ)) := by
    unfold fourth
    rw [one_pow, mul_one]
    field_simp
  have hr : (√(2 * (1 / (2 + (m : ℝ)))))⁻¹ = √(U m 1) := by
    rw [← Real.sqrt_inv]
    congr 1
    unfold U
    field_simp
  rw [comparison, h, one_div_one_div, hr, P]
  congr 1
  have he (t : ℝ) : chi q t ^ (2 + (m : ℝ)) = F m q 1 t := by
    rw [show (2 : ℝ) + m = ((2 + m : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
      pow_add, F, Real.sqrt_one, one_mul]
  simp_rw [he]

private def v (m : ℕ) (s : ℝ) := (2 + (m : ℝ) * s ^ 2) / (2 + (m : ℝ) * s)

private theorem v_pos (m : ℕ) (hs : 0 ≤ s) : 0 < v m s := by unfold v; positivity

private theorem v_le (m : ℕ) (hs : s ∈ Icc (0 : ℝ) 1) : v m s ≤ 1 := by
  have hs0 := hs.1
  unfold v
  apply (div_le_one (by positivity)).mpr
  gcongr
  nlinarith [hs.2]

private theorem sqrt_mem {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) ρ)
    (hu : u ∈ Ioc (0 : ℝ) 1) : √u * t ∈ Ioo (0 : ℝ) ρ := by
  exact ⟨mul_pos (Real.sqrt_pos.mpr hu.1) ht.1,
    (mul_le_of_le_one_left ht.1.le (Real.sqrt_le_one.mpr hu.2)).trans_lt ht.2⟩

private theorem pot_le (m : ℕ) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hpot : ConvexOn ℝ (Ioo 0 (ρ ^ 2)) (potential q))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) ρ) :
    2 * Real.log (chi q t) + m * Real.log (chi q (√s * t)) ≤
      (1 / fourth m s) * Real.log (chi q (√(v m s) * t)) := by
  have hs0 := hs.1
  have ht0 := ht.1
  have hv := v_pos m hs0.le
  have ht' : t ^ 2 ∈ Ioo (0 : ℝ) (ρ ^ 2) :=
    ⟨by positivity, by nlinarith [ht.2]⟩
  have hst : s * t ^ 2 ∈ Ioo (0 : ℝ) (ρ ^ 2) :=
    ⟨by positivity, (mul_le_of_le_one_left (sq_nonneg _) hs.2.le).trans_lt ht'.2⟩
  have ha : 0 ≤ 2 / (2 + (m : ℝ) * s) := by positivity
  have hb : 0 ≤ (m : ℝ) * s / (2 + (m : ℝ) * s) := by positivity
  have hab : 2 / (2 + (m : ℝ) * s) + (m : ℝ) * s / (2 + (m : ℝ) * s) = 1 := by
    rw [← add_div, div_self (by positivity)]
  have hj := hpot.2 ht' hst ha hb hab
  simp only [smul_eq_mul] at hj
  have hev : 2 / (2 + (m : ℝ) * s) * t ^ 2 +
      (m : ℝ) * s / (2 + (m : ℝ) * s) * (s * t ^ 2) = v m s * t ^ 2 := by
    unfold v
    field_simp
  rw [hev] at hj
  simp only [potential, Real.sqrt_mul hs0.le, Real.sqrt_mul hv.le,
    Real.sqrt_sq ht0.le] at hj
  have hj' := mul_le_mul_of_nonneg_left hj
    (show 0 ≤ (2 + (m : ℝ) * s) * t ^ 2 by positivity)
  rw [show 1 / fourth m s = (2 + (m : ℝ) * s) / v m s by
    unfold fourth v; field_simp]
  field_simp at hj' ⊢
  linarith only [hj']

theorem pointwise_major (m : ℕ) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) ρ, 0 < chi q t)
    (hpot : ConvexOn ℝ (Ioo 0 (ρ ^ 2)) (potential q))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) ρ) :
    F m q s t ≤ chi q (√(v m s) * t) ^ (1 / fourth m s) := by
  have hv : v m s ∈ Ioc (0 : ℝ) 1 :=
    ⟨v_pos m hs.1.le, v_le m ⟨hs.1.le, hs.2.le⟩⟩
  have hct := hpos _ ht
  have hcs := hpos _ (sqrt_mem ht (show s ∈ Ioc (0 : ℝ) 1 from ⟨hs.1, hs.2.le⟩))
  have hcv := hpos _ (sqrt_mem ht hv)
  have h := Real.exp_le_exp.mpr (pot_le m hs hpot ht)
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hcs,
    two_mul, Real.exp_add, Real.exp_log hct, ← sq,
    mul_comm (1 / fourth m s), ← Real.rpow_def_of_pos hcv] at h
  exact h

private theorem comparison_scaled (m : ℕ) (q : ℝ) (hρ : 0 < ρ) (hs : 0 ≤ s) :
    comparison q ρ (fourth m s) = √(U m s) *
      ∫ t in Ioo (0 : ℝ) (ρ / √(v m s)), chi q (√(v m s) * t) ^ (1 / fourth m s) := by
  have hv := Real.sqrt_pos.mpr (v_pos m hs)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (div_pos hρ hv).le,
    intervalIntegral.integral_comp_mul_left (fun t => chi q t ^ (1 / fourth m s)) hv.ne',
    mul_zero, mul_div_cancel₀ _ hv.ne', intervalIntegral.integral_of_le hρ.le, smul_eq_mul,
    ← mul_assoc]
  have he : √(U m s) * (√(v m s))⁻¹ = (√(2 * fourth m s))⁻¹ := by
    rw [← div_eq_mul_inv, ← Real.sqrt_div (by unfold U; positivity), ← Real.sqrt_inv]
    congr 1
    unfold U v fourth
    field_simp
  rw [he, comparison]

theorem majorant (m : ℕ) (hq : 0 < q) (hρ : 0 < ρ)
    (hθ : θ ∈ Ioo (0 : ℝ) (2/5)) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) ρ, 0 < chi q t)
    (hpot : ConvexOn ℝ (Ioo 0 (ρ ^ 2)) (potential q)) :
    P m q ρ s ≤ major q ρ θ (coord m θ s) := by
  rw [major_coord hθ, comparison_scaled m q hρ hs.1.le, P, integral_Ioc_eq_integral_Ioo]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hs0 := hs.1
  have hv := Real.sqrt_pos.mpr (v_pos m hs.1.le)
  have hsub : Ioo (0 : ℝ) ρ ⊆ Ioo 0 (ρ / √(v m s)) := by
    have hv1 := Real.sqrt_le_one.mpr (v_le m ⟨hs.1.le, hs.2.le⟩)
    exact Ioo_subset_Ioo_right ((le_div_iff₀ hv).mpr (mul_le_of_le_one_right hρ.le hv1))
  have hc : Continuous (chi q) := (standard_density hq).transform_cont
  have hg : Continuous (fun t => chi q (√(v m s) * t) ^ (1 / fourth m s)) :=
    (hc.comp (continuous_const.mul continuous_id)).rpow_const
      (fun _ => Or.inr (by unfold fourth; positivity))
  have hi : IntegrableOn (fun t => chi q (√(v m s) * t) ^ (1 / fourth m s))
      (Ioo 0 (ρ / √(v m s))) :=
    hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine (setIntegral_mono_on (F_integrable m hq s).integrableOn (hi.mono_set hsub)
    measurableSet_Ioo (fun _ ht => pointwise_major m hs hpos hpot ht)).trans ?_
  refine setIntegral_mono_set hi ?_ (Eventually.of_forall fun _ hx => hsub hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hlt := (lt_div_iff₀ hv).mp ht.2
  have hmem : √(v m s) * t ∈ Ioo (0 : ℝ) ρ :=
    ⟨mul_pos hv ht.1, by rwa [mul_comm]⟩
  exact Real.rpow_nonneg (hpos _ hmem).le _

end Lp.Arc.Fourier

end

