import AreaDef
import ProductLaw
/-! Equation (density) in the saved manuscript. The distinguished coordinate can
be any nonzero entry of a real unit normal, of either sign. -/
noncomputable section
open Set MeasureTheory Real
namespace Lp.Layers
open Introduction
variable {n : ℕ} {p : ℝ} {a : E (n+1)} {i : Fin (n+1)}

def omitCoord (a : E (n+1)) (i : Fin (n+1)) (k : Fin n) := a (Equiv.swap 0 i k.succ)

theorem pivot_one_entry (ha : ‖a‖ = 1) (i : Fin (n+1)) :
    Orbit a (prepend |a i| (omitCoord a i)) ∧ |a i|^2 + ∑ j, omitCoord a i j ^ 2 = 1 := by
  constructor
  · refine ⟨Equiv.swap 0 i, fun k => ?_⟩
    cases k using Fin.cases with
    | zero => rw [Equiv.swap_apply_left]; simp [prepend]
    | succ k => simp [prepend,omitCoord]
  have h := (Equiv.sum_comp (Equiv.swap 0 i) (fun k => (a k)^2)).trans (Lp.norm_sq a).symm
  rw [Fin.sum_univ_succ,Equiv.swap_apply_left,ha,one_pow] at h
  rw [sq_abs]
  exact h

/-- The first coordinate normal and its orthogonal slice. -/
def firstAxis (n : ℕ) : E (n+1) := prepend 1 0

theorem axis_volume (n : ℕ) (hp : 2 < p) :
    sectionVol p (firstAxis n) = (volume (ballP n p)).toReal := by
  have hw : (1:ℝ)^2 + ∑ i : Fin n, (0 : Fin n → ℝ) i ^ 2 = 1 := by simp
  let e := areaFrame one_pos hw
  have hid (x : E n) : (areaEquiv one_pos hw).symm (WithLp.ofLp x) = WithLp.ofLp x := by
    apply (areaEquiv one_pos hw).injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    change (WithLp.ofLp x) i = areaRoot 1 0 (WithLp.ofLp x) i
    simp [areaRoot_apply]
  let S := {x : plane (firstAxis n) | (x : E (n+1)) ∈ ballP (n+1) p}
  have hs : e.toMeasurableEquiv ⁻¹' S = ballP n p := by
    ext x
    change (∑ i, |point 1 0 ((areaEquiv one_pos hw).symm (WithLp.ofLp x)) i|^p) ≤ 1 ↔ _
    rw [hid,Fin.sum_univ_succ]
    simp [point,prepend,dot,ballP,Real.zero_rpow (by linarith : p ≠ 0)]
  change (volume S).toReal = _
  exact congrArg ENNReal.toReal ((measure_change e.toMeasurableEquiv e.measurePreserving S).symm.trans
    (congrArg (volume : Measure (E n)) hs))

/-- Evaluating the common section factor at e₁ leaves just f(0). -/
theorem axis_density (n : ℕ) (hp : 2 < p) :
    factor p n * sectionVol p (firstAxis n) = c p := by
  have hw : (1:ℝ)^2 + ∑ i : Fin n, (0 : Fin n → ℝ) i ^ 2 = 1 := by simp
  have hm : (∫ y : Fin n → ℝ, tensor p y) = 1 := by
    unfold tensor
    rw [integral_fintype_prod_volume_eq_pow, f_mass hp, one_pow]
  have hf (y : Fin n → ℝ) : f p 1 (dot 0 y) = c p := by
    simp [f,dot,Real.zero_rpow (by linarith : p ≠ 0)]
  rw [firstAxis,← (section_density hp one_pos hw).2]
  simp_rw [hf]
  rw [integral_mul_const,hm,one_mul]

theorem density_scale (hp : 2 < p) (a : E (n+1)) :
    A p a / (2*Overlap.J p) = factor p n * sectionVol p a := by
  have hb := axis_density n hp
  rw [axis_volume n hp] at hb
  change sectionVol p a / (volume (ballP n p)).toReal / (2*Overlap.J p) = _
  rw [div_eq_mul_inv _ (2*Overlap.J p),← c,← hb]
  have hv := ballVolume_pos n (by linarith : 0 < p)
  field_simp

def phi (p : ℝ) (a : E (n+1)) (i : Fin (n+1)) :=
  offset (remainder p (omitCoord a i)) (f p |a i|)

theorem density_identity (hp : 2 < p) (ha : ‖a‖ = 1) (hi : a i ≠ 0) :
    A p a / (2*Overlap.J p) = phi p a i 0 ∧
    phi p a i 0 = ∫ y, tensor p y * f p |a i| (dot (omitCoord a i) y) := by
  obtain ⟨ho,hw⟩ := pivot_one_entry ha i
  have he := (section_density hp (abs_pos.mpr hi) hw).2
  have hx : phi p a i 0 = ∫ y, tensor p y * f p |a i| (dot (omitCoord a i) y) := by
    simp_rw [phi,offset_remainder hp _ _ (f_cont hp _).measurable,zero_add]
  exact ⟨by rw [density_scale hp,ho.volume_eq p,hx,he],hx⟩

end Lp.Layers
end
#print axioms Lp.Layers.density_identity
