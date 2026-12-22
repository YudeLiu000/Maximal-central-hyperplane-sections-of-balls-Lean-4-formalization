import CriticalBeta

/-! Initial copy, lines 1459–1478. The strict secant comparison for the two
Beta laws, using the manuscript's integral representation of ψ. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap.Manuscript

variable {q r s t x y z : ℝ}

def mass (q : ℝ) := (1-2*q)/(2-3*q)*betaMean q (-q)
def density (q x : ℝ) := weight q (-q) x*(1-x)
def reference (q x : ℝ) := 2*mass q*(1-x)

theorem mass_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) : 0 < mass q :=
  mul_pos (div_pos (by linarith [hq.2]) (by linarith [hq.2]))
    (betaMean_pos hq (by linarith [hq.2]))

theorem weight_mul_pow (hx : x ∈ Ioo (0:ℝ) 1) (q r s : ℝ) :
    weight q r x * x^s = weight q (r+s) x := by
  rw [weight,weight,Real.rpow_add hx.1]
  ring

theorem density_moments (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    IntegrableOn (density q) (Ioo 0 1) ∧
    (∫ x in Ioo (0:ℝ) 1, density q x) = mass q ∧
    IntegrableOn (fun x => density q x*x) (Ioo 0 1) ∧
    (∫ x in Ioo (0:ℝ) 1, density q x*x) = mass q/3 := by
  have h₀ : -1 < -q := by linarith [hq.2]
  have h₁ : -1 < -q+1 := by linarith
  have h₂ : -1 < -q+1+1 := by linarith
  have hi := (weight_integrable hq.2 h₀).integrable
  have hj := (weight_integrable hq.2 h₁).integrable
  have hk := (weight_integrable hq.2 h₂).integrable
  have he : density q =ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      (fun x => weight q (-q) x - weight q (-q+1) x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [density,← weight_mul_pow hx,Real.rpow_one]
    ring
  have hf : (fun x => density q x*x) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      (fun x => weight q (-q+1) x - weight q (-q+1+1) x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,he] with x hx h
    rw [h,← weight_mul_pow hx q (-q+1),← weight_mul_pow hx q (-q)]
    simp only [Real.rpow_one]
    ring
  have h₃ : 0 < 2-3*q := by linarith [hq.2]
  have h₄ : 0 < 1-q := by linarith [hq.2]
  refine ⟨(hi.sub hj).congr he.symm,?_,(hj.sub hk).congr hf.symm,?_⟩
  · rw [integral_congr_ae he,integral_sub hi hj]
    change betaMean q (-q) - betaMean q (-q+1) = _
    rw [beta_rec hq h₀,mass,show -q+1+(1-2*q) = 2-3*q by ring]
    rw [sub_eq_iff_eq_add,← add_mul,← add_div,show 1-2*q+(-q+1) = 2-3*q by ring,
      div_self h₃.ne',one_mul]
  · rw [integral_congr_ae hf,integral_sub hj hk]
    change betaMean q (-q+1) - betaMean q (-q+1+1) = _
    rw [beta_rec hq h₁,beta_rec hq h₀,mass,show -q+1+(1-2*q) = 2-3*q by ring,
      show -q+1+1+(1-2*q) = 3*(1-q) by ring]
    field_simp
    ring

theorem unit_power (hr : 0 ≤ r) :
    IntegrableOn (fun x : ℝ => x^r) (Ioo 0 1) ∧
    (∫ x in Ioo (0:ℝ) 1, x^r) = 1/(r+1) := by
  refine ⟨(Real.continuous_rpow_const hr).continuousOn.integrableOn_Icc.mono_set
    Ioo_subset_Icc_self,?_⟩
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith)),Real.one_rpow,
    Real.zero_rpow (by positivity : r+1 ≠ 0),sub_zero]

theorem reference_moments (q : ℝ) :
    IntegrableOn (reference q) (Ioo 0 1) ∧
    (∫ x in Ioo (0:ℝ) 1, reference q x) = mass q ∧
    IntegrableOn (fun x => reference q x*x) (Ioo 0 1) ∧
    (∫ x in Ioo (0:ℝ) 1, reference q x*x) = mass q/3 := by
  obtain ⟨hi,he⟩ := unit_power (show (0:ℝ) ≤ 0 from le_rfl)
  obtain ⟨hj,hf⟩ := unit_power (show (0:ℝ) ≤ 1 from zero_le_one)
  obtain ⟨hk,hg⟩ := unit_power (show (0:ℝ) ≤ 2 by norm_num)
  simp only [Real.rpow_zero] at hi he
  simp only [Real.rpow_one] at hj hf
  simp only [Real.rpow_two] at hk hg
  have h : (fun x => reference q x*x) = fun x => 2*mass q*(x-x^2) := by
    ext x
    unfold reference
    ring
  rw [h]
  unfold reference
  refine ⟨(hi.integrable.sub hj).const_mul _,?_,(hj.integrable.sub hk).const_mul _,?_⟩
  · rw [integral_const_mul,integral_sub hi.integrable hj.integrable,he,hf]
    ring
  · rw [integral_const_mul,integral_sub hj.integrable hk.integrable,hf,hg]
    ring

def signedDensity (q x : ℝ) := density q x-reference q x

theorem signed_moments (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    IntegrableOn (signedDensity q) (Ioo 0 1) ∧
    (∫ x in Ioo (0:ℝ) 1, signedDensity q x) = 0 ∧
    IntegrableOn (fun x => signedDensity q x*x) (Ioo 0 1) ∧
    (∫ x in Ioo (0:ℝ) 1, signedDensity q x*x) = 0 := by
  obtain ⟨hi,he,hj,hf⟩ := density_moments hq
  obtain ⟨hk,hg,hl,hh⟩ := reference_moments q
  simp only [signedDensity,sub_mul]
  refine ⟨hi.integrable.sub hk,?_,hj.integrable.sub hl,?_⟩
  · rw [integral_sub hi.integrable hk.integrable,he,hg,sub_self]
  · rw [integral_sub hj.integrable hl.integrable,hf,hh,sub_self]


end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.signed_moments
