import ScalarLaw
import Conditioning
import GeneralDensity

/-! Section 2. A continuous density of the sum, valid for every nonzero
coordinate chosen for conditioning. -/
noncomputable section
open Set MeasureTheory Real
namespace Lp.Layers
open Introduction
variable {n : ℕ} {p : ℝ} {a : E (n+1)} {i : Fin (n+1)}

theorem prelim_density (hp : 2 < p) (ha : ‖a‖ = 1) (hi : a i ≠ 0) :
    Continuous (phi p a i) ∧
    remainder p (fun k => a k) = volume.withDensity (fun t => ENNReal.ofReal (phi p a i t)) ∧
    (2*Overlap.J p)^(n+1) * phi p a i 0 =
      Gamma (1 + (n:ℝ)*(1/p)) * sectionVol p a ∧
    A p a/(2*Overlap.J p) = phi p a i 0 ∧
    phi p a i 0 = ∫ y, tensor p y * f p |a i| (dot (omitCoord a i) y) := by
  have h := density_identity hp ha hi
  refine ⟨density_continuous hp hi _,?_,?_,h⟩
  · let v : Fin (n+1) → ℝ := fun k => a k
    have he : v ∘ Equiv.swap 0 i = Fin.cons (a i) (omitCoord a i) := by
      ext k
      cases k using Fin.cases with
      | zero => simp [v]; rw [Equiv.swap_apply_left]
      | succ => simp [v,omitCoord]
    change remainder p v = _
    rw [← remainder_perm hp v (Equiv.swap 0 i),he]
    exact remainder_cons_density hp hi _
  · rw [← h.1,density_scale hp,factor,c,inv_pow,← mul_assoc,← mul_assoc]
    have hz : 2 * Overlap.J p ≠ 0 := by
      have hh := (c_pos hp).ne'
      exact fun h' => hh (by rw [c,h',inv_zero])
    rw [mul_inv_cancel₀ (pow_ne_zero (n+1) hz),one_mul]

end Lp.Layers
end
#print axioms Lp.Layers.prelim_density
