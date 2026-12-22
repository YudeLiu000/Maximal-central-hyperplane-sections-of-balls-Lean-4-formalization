import DensityChart

/-!
The graph over the last n coordinates of a unit normal with positive
first coordinate. A rank-one square root of the Gram matrix computes
the exact Haar Jacobian 1/b, including the zero-dimensional case.
-/
noncomputable section
open MeasureTheory Filter Set Real
open scoped RealInnerProductSpace
namespace Lp.Layers
variable {n : ℕ} {b : ℝ} {w : Fin n → ℝ}

def dot (w y : Fin n → ℝ) := ∑ i, w i * y i
def prepend (b : ℝ) (w : Fin n → ℝ) : E (n+1) := WithLp.toLp 2 (Fin.cons b w)
def point (b : ℝ) (w y : Fin n → ℝ) := prepend (-(dot w y)/b) y

theorem in_plane (b : ℝ) (w : Fin n → ℝ) (x : E (n+1)) :
    x ∈ plane (prepend b w) ↔ b*x 0 + dot w (fun i => x i.succ) = 0 := by
  change ⟪prepend b w, x⟫ = 0 ↔ _
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp [prepend, RCLike.inner_apply, dot, mul_comm]

def graph (hb : 0 < b) (w : Fin n → ℝ) :
    (Fin n → ℝ) ≃ₗ[ℝ] plane (prepend b w) where
  toFun y := ⟨point b w y,(in_plane _ _ _).mpr (by simp [point,prepend]; field_simp; ring)⟩
  invFun x i := (x : E (n+1)) i.succ
  left_inv y := by ext i; simp [point,prepend]
  right_inv x := by
    apply Subtype.ext
    ext i
    have hx := (in_plane _ _ _).mp x.property
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [point,prepend]
    field_simp
    linarith
  map_add' y z := by
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [point,prepend,dot,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' r y := by
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [point,prepend,dot]
    simp_rw [mul_left_comm (w _) r, ← Finset.mul_sum]
    ring

def adjustment (b : ℝ) := (b*(1+b))⁻¹

def areaRoot (b : ℝ) (w : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.toLin' ((1 : Matrix (Fin n) (Fin n) ℝ) +
    Matrix.replicateCol Unit (fun i => adjustment b * w i) * Matrix.replicateRow Unit w)

theorem areaRoot_det (hb : 0 < b) (hw : b^2 + ∑ i, w i ^ 2 = 1) :
    LinearMap.det (areaRoot b w) = b⁻¹ := by
  rw [areaRoot, LinearMap.det_toLin', Matrix.det_one_add_replicateCol_mul_replicateRow]
  have he : ∑ i, w i * (adjustment b * w i) = adjustment b * ∑ i, w i^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [dotProduct, he, show ∑ i, w i ^ 2 = 1-b^2 by linarith, adjustment]
  field_simp
  ring

theorem areaRoot_apply (y : Fin n → ℝ) (i : Fin n) :
    areaRoot b w y i = y i + adjustment b * w i * dot w y := by
  rw [areaRoot, Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec]
  simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, dot, Finset.mul_sum, mul_assoc]

theorem areaRoot_norm (hb : 0 < b) (hw : b^2 + ∑ i, w i ^ 2 = 1) (y : Fin n → ℝ) :
    ‖WithLp.toLp 2 (areaRoot b w y)‖ = ‖point b w y‖ := by
  have h : ‖WithLp.toLp 2 (areaRoot b w y)‖^2 = ‖point b w y‖^2 := by
    rw [Lp.norm_sq, Lp.norm_sq, Fin.sum_univ_succ (n := n)]
    simp [point, prepend, areaRoot_apply]
    let s := adjustment b * dot w y
    have he (i : Fin n) :
        (y i + adjustment b * w i * dot w y)^2 = (y i)^2 + (2*s)*(w i*y i) + s^2 * w i^2 := by
      unfold s; ring
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show ∑ i, w i ^ 2 = 1-b^2 by linarith, ← show dot w y = ∑ i, w i*y i from rfl]
    unfold s adjustment
    field_simp
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem areaRoot_bij (hb : 0 < b) (hw : b^2 + ∑ i, w i ^ 2 = 1) : Function.Bijective (areaRoot b w) := by
  have hi : Function.Injective (areaRoot b w) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h : ‖point b w x‖ = 0 := by rw [← areaRoot_norm hb hw, hx]; simp
    apply (graph hb w).injective
    rw [map_zero]
    exact Subtype.ext (norm_eq_zero.mp h)
  exact ⟨hi, LinearMap.surjective_of_injective hi⟩

def areaEquiv (hb : 0 < b) (hw : b^2 + ∑ i, w i ^ 2 = 1) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.ofBijective _ (areaRoot_bij hb hw)

def areaFrame (hb : 0 < b) (hw : b^2 + ∑ i, w i ^ 2 = 1) : E n ≃ₗᵢ[ℝ] plane (prepend b w) where
  toLinearEquiv := ((EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.trans
    (areaEquiv hb hw).symm).trans (graph hb w)
  norm_map' x := by
    change ‖point b w ((areaEquiv hb hw).symm (WithLp.ofLp x))‖ = ‖x‖
    rw [← areaRoot_norm hb hw]
    change ‖WithLp.toLp 2 (areaEquiv hb hw ((areaEquiv hb hw).symm (WithLp.ofLp x)))‖ = ‖x‖
    rw [LinearEquiv.apply_symm_apply]
    rfl

theorem chart_integral (hb : 0 < b) (hw : b^2 + ∑ i, w i ^ 2 = 1) {f : E (n+1) → ℝ}
    (hf : Integrable (fun x => f (Density.embed (areaFrame hb hw) x))) :
    Integrable (fun y => f (point b w y)) ∧
    (∫ x, f (Density.embed (areaFrame hb hw) x)) = b⁻¹ * ∫ y, f (point b w y) := by
  let e := EuclideanSpace.measurableEquiv (Fin n)
  have hm : MeasurePreserving e := EuclideanSpace.volume_preserving_measurableEquiv _
  let h := fun x => f (Density.embed (areaFrame hb hw) (e.symm x))
  have hh : Integrable h := (hm.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  have he : (fun y => f (point b w y)) = h ∘ areaRoot b w := by
    funext y
    change f (point b w y) = f (point b w ((areaEquiv hb hw).symm (areaEquiv hb hw y)))
    rw [LinearEquiv.symm_apply_apply]
  have hemb : MeasurableEmbedding (areaRoot b w) :=
    (areaEquiv hb hw).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hd : LinearMap.det (areaRoot b w) ≠ 0 := by rw [areaRoot_det hb hw]; positivity
  have hμ := Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd
  rw [areaRoot_det hb hw, abs_of_pos (by positivity)] at hμ
  rw [he]
  constructor
  · rw [← hemb.integrable_map_iff, hμ]
    exact hh.smul_measure ENNReal.ofReal_ne_top
  · rw [← hm.symm.integral_comp']
    change (∫ x, h x) = b⁻¹ * ∫ y, h (areaRoot b w y)
    rw [← hemb.integral_map, hμ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

end Lp.Layers
end
