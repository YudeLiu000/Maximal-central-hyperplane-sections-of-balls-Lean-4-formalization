import Restore5Crossings
import Restore5Secant

/-! Initial copy, lines 1459–1478. The strict secant comparison for the two
Beta laws, using the manuscript's integral representation of ψ. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap.Manuscript

variable {q r s t x y z : ℝ}

theorem density_psi (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    IntegrableOn (fun x => density q x*psi x) (Ioo 0 1) ∧
    (∫ x in Ioo (0:ℝ) 1, density q x*psi x) =
      betaMean q (-q)-betaMean q (-q+d) := by
  have hi := (weight_integrable hq.2 (show -1 < -q by linarith [hq.2])).integrable
  have hj := (weight_integrable hq.2 (show -1 < -q+d by linarith [hq.2,d_pos])).integrable
  have he : (fun x => density q x*psi x) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      (fun x => weight q (-q) x - weight q (-q+d) x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [density,psi,← weight_mul_pow hx,mul_assoc,← mul_div_assoc,mul_div_cancel_left₀ _ (sub_pos.mpr hx.2).ne']
    ring
  refine ⟨(hi.sub hj).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub hi hj]
  rfl

theorem reference_psi (q : ℝ) :
    IntegrableOn (fun x => reference q x*psi x) (Ioo 0 1) ∧
    (∫ x in Ioo (0:ℝ) 1, reference q x*psi x) = (13/15)*mass q := by
  obtain ⟨hi,he⟩ := unit_power (show (0:ℝ) ≤ 0 from le_rfl)
  obtain ⟨hj,hf⟩ := unit_power d_pos.le
  simp only [Real.rpow_zero] at hi he
  have hg : (fun x => reference q x*psi x) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      (fun x => 2*mass q*(1-x^d)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [reference,psi,mul_assoc,← mul_div_assoc,mul_div_cancel_left₀ _ (sub_pos.mpr hx.2).ne']
  refine ⟨((hi.integrable.sub hj).const_mul (2*mass q)).congr hg.symm,?_⟩
  rw [integral_congr_ae hg,integral_const_mul,integral_sub hi.integrable hj.integrable,he,hf,d]
  ring

theorem signed_psi (hq : q ∈ Ioo (0:ℝ) (1/2)) (u v : ℝ) :
    IntegrableOn (fun x => signedDensity q x*(psi x-u*x-v)) (Ioo 0 1) ∧
    (∫ x in Ioo (0:ℝ) 1, signedDensity q x*(psi x-u*x-v)) =
      betaMean q (-q)-betaMean q (-q+d)-(13/15)*mass q := by
  obtain ⟨hi,he,hj,hf⟩ := signed_moments hq
  obtain ⟨hk,hg⟩ := density_psi hq
  obtain ⟨hl,hh⟩ := reference_psi q
  have h : (fun x => signedDensity q x*(psi x-u*x-v)) =
      (fun x => (density q x*psi x-reference q x*psi x) - u*(signedDensity q x*x) -
        v*signedDensity q x) := by
    ext x
    unfold signedDensity
    ring
  have h₁ : Integrable (fun x => density q x*psi x-reference q x*psi x)
      (volume.restrict (Ioo (0:ℝ) 1)) := hk.integrable.sub hl
  have h₂ : Integrable (fun x => density q x*psi x-reference q x*psi x-u*(signedDensity q x*x))
      (volume.restrict (Ioo (0:ℝ) 1)) := h₁.sub (hj.integrable.const_mul u)
  rw [h]
  refine ⟨h₂.sub (hi.integrable.const_mul v),?_⟩
  rw [integral_sub h₂ (hi.integrable.const_mul v),integral_sub h₁ (hj.integrable.const_mul u),
    integral_sub hk.integrable hl.integrable,integral_const_mul,integral_const_mul,he,hf,hg,hh]
  ring

theorem beta_comparison (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    (13/15)*mass q < betaMean q (-q)-betaMean q (-q+d) := by
  obtain ⟨a,b,ha,hb,hab,hs⟩ := crossings hq
  obtain ⟨u,v,h₁,h₂,hc⟩ := chord psi_convex hab
  obtain ⟨hi,he⟩ := signed_psi hq u v
  apply sub_pos.mp
  rw [← he]
  have hm : Ioo a b ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo ha.1.le hb.2.le
  have hp (x : ℝ) (hx : x ∈ Ioo a b) :
      0 < signedDensity q x*(psi x-u*x-v) :=
    mul_pos_of_neg_of_neg ((hs x (hm hx)).2.1 hx.1 hx.2)
      ((convex_sign hc ha hb hab h₁ h₂ (hm hx)).2.1 hx.1 hx.2)
  refine integral_positive hi ?_ hab hm hp
  intro x hx
  have h := convex_sign hc ha hb hab h₁ h₂ hx
  rcases lt_trichotomy x a with h₃|rfl|h₃
  · exact (mul_pos ((hs x hx).1 h₃) (h.1 h₃)).le
  · dsimp only at h₁
    rw [h₁,mul_zero]
  rcases lt_trichotomy x b with h₄|rfl|h₄
  · exact (hp x ⟨h₃,h₄⟩).le
  · dsimp only at h₂
    rw [h₂,mul_zero]
  exact (mul_pos ((hs x hx).2.2 h₄) (h.2.2 h₄)).le

theorem weight_decr_strict (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : -1 < r) (hs : r < s) :
    betaMean q s < betaMean q r := by
  have hi := (weight_integrable hq.2 hr).integrable
  have hj := (weight_integrable hq.2 (hr.trans hs)).integrable
  have hp (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < weight q r x-weight q s x :=
    sub_pos.mpr (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
      (Real.rpow_lt_rpow_of_exponent_gt hx.1 hx.2 hs)
      (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)) (by linarith [hq.2]))
  rw [← sub_pos,betaMean,betaMean,← integral_sub hi hj]
  exact integral_positive (hi.sub hj) (fun x hx => (hp x hx).le) zero_lt_one (Subset.refl _) hp

theorem second_moment_direct (hq : q ∈ Ioo (0:ℝ) (1/2)) (hq' : 5/17 < q) :
    betaMean q (5*q-1) < (1-(1-2*q)/(1+q)) * betaMean q (-q) := by
  have h₁ : 0 < 1-2*q := by linarith [hq.2]
  have hp : -1 < -q := by linarith
  have h₂ : 0 < 2-3*q := by linarith
  have h₃ : 0 < 1+q := by linarith
  have h₄ : 17 < 58*q := by linarith
  have h₅ : (1-2*q)/(1+q) < 13/15*((1-2*q)/(2-3*q)) := by
    rw [← mul_div_assoc,div_lt_div_iff₀ h₃ h₂]
    nlinarith only [mul_pos h₁ (sub_pos.mpr h₄)]
  have h₆ := beta_comparison hq
  rw [mass,← mul_assoc] at h₆
  have h₇ := weight_decr_strict hq (by unfold d; linarith : -1 < -q+d)
    (by unfold d; linarith : -q+d < 5*q-1)
  linarith only [h₆,h₇,mul_lt_mul_of_pos_right h₅ (betaMean_pos hq hp)]


end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.second_moment_direct
