import DiagonalDensity
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Euclidean area of the graph of the negative sum. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped RealInnerProductSpace
namespace Lp.Density
variable {n : ℕ}

def chart (y : Fin n → ℝ) : E (n+1) :=
  WithLp.toLp 2 (Fin.cons (-(∑ j, y j)) y)

/-- The first k coordinates in the manuscript, with indices starting at 0. -/
def initial (n k : ℕ) := Finset.univ.filter (fun i : Fin n => i.val < k)

theorem initial_card {k : ℕ} (hkn : k ≤ n) : (initial n k).card = k := by
  let f : Fin k ↪ Fin n := ⟨fun i => ⟨i.val,lt_of_lt_of_le i.isLt hkn⟩,
    fun _ _ h => Fin.ext (congrArg (fun z : Fin n => z.val) h)⟩
  have he : initial n k = Finset.univ.map f := by
    ext j
    simp only [initial,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro h
      exact ⟨⟨j.val,h⟩,rfl⟩
    rintro ⟨i,rfl⟩
    exact i.isLt
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem diag_inner (k : ℕ) (x : E n) :
    ⟪diag n k, x⟫ = (∑ j ∈ initial n k, x j) * (1 / √(k:ℝ)) := by
  rw [PiLp.inner_apply, Finset.sum_mul, initial, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val < k <;> simp [diag, RCLike.inner_apply, h]

theorem diag_unit {k : ℕ} (hk : 0 < k) (hkn : k ≤ n) : ‖diag n k‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,diag_inner]
  have hh (i : Fin n) (hi : i ∈ initial n k) : diag n k i = 1/√(k:ℝ) :=
    if_pos (Finset.mem_filter.mp hi).2
  rw [Finset.sum_congr rfl hh,Finset.sum_const,initial_card hkn,nsmul_eq_mul,
    mul_assoc,← sq,div_pow,Real.sq_sqrt (by positivity)]
  have : 0 < (k:ℝ) := by exact_mod_cast hk
  field_simp

theorem diag_prefix_plane {k : ℕ} (hk : 0 < k) (x : E n) :
    x ∈ plane (diag n k) ↔ ∑ j ∈ initial n k, x j = 0 := by
  change ⟪diag n k, x⟫ = 0 ↔ _
  rw [diag_inner, mul_eq_zero]
  have h : 0 < 1/√(k:ℝ) := by positivity
  exact or_iff_left h.ne'

theorem diag_plane (x : E (n+1)) :
    x ∈ plane (diag (n+1) (n+1)) ↔ ∑ j, x j = 0 := by
  simpa [initial] using diag_prefix_plane (Nat.succ_pos n) x

def graph (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] plane (diag (n+1) (n+1)) where
  toFun y := ⟨chart y, (diag_plane _).mpr (by rw [Fin.sum_univ_succ]; simp [chart])⟩
  invFun x i := (x : E (n+1)) i.succ
  left_inv y := by ext i; simp [chart]
  right_inv x := by
    apply Subtype.ext
    ext i
    have hx := (diag_plane _).mp x.property
    rw [Fin.sum_univ_succ] at hx
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [chart]
    linarith
  map_add' y z := by
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [chart, Finset.sum_add_distrib]
    ring
  map_smul' r y := by
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [chart, Finset.mul_sum]

def graphCoeff (n : ℕ) := (√((n:ℝ)+1)+1)⁻¹

def gramRoot (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.toLin' ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.replicateCol Unit (fun _ : Fin n => graphCoeff n) *
    Matrix.replicateRow Unit (fun _ : Fin n => (1:ℝ)))

theorem gramRoot_det (n : ℕ) : LinearMap.det (gramRoot n) = √((n:ℝ)+1) := by
  rw [gramRoot, LinearMap.det_toLin', Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, graphCoeff]
  field_simp
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1)]

theorem gramRoot_apply (y : Fin n → ℝ) (i : Fin n) :
    gramRoot n y i = y i + graphCoeff n * (∑ j, y j) := by
  rw [gramRoot, Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec]
  simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Finset.mul_sum]

theorem gramRoot_norm (y : Fin n → ℝ) :
    ‖WithLp.toLp 2 (gramRoot n y)‖ = ‖chart y‖ := by
  have hc : (n:ℝ) * graphCoeff n ^ 2 + 2 * graphCoeff n = 1 := by
    unfold graphCoeff
    field_simp
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1)]
  let a := graphCoeff n * (∑ i, y i)
  have h : ‖WithLp.toLp 2 (gramRoot n y)‖^2 = ‖chart y‖^2 := by
    rw [Lp.norm_sq, Lp.norm_sq, Fin.sum_univ_succ (n := n)]
    simp [chart, gramRoot_apply]
    change (∑ j, (y j + a)^2) = _
    simp_rw [add_sq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold a
    nlinarith only [congrArg (fun x => x * (∑ i, y i)^2) hc]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem gramRoot_bij (n : ℕ) : Function.Bijective (gramRoot n) := by
  have hi : Function.Injective (gramRoot n) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h : ‖chart x‖ = 0 := by rw [← gramRoot_norm, hx]; simp
    apply (graph n).injective
    rw [map_zero]
    exact Subtype.ext (norm_eq_zero.mp h)
  exact ⟨hi, LinearMap.surjective_of_injective hi⟩

def gramEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.ofBijective _ (gramRoot_bij n)

def chartFrame (n : ℕ) : E n ≃ₗᵢ[ℝ] plane (diag (n+1) (n+1)) where
  toLinearEquiv := ((EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.trans
    (gramEquiv n).symm).trans (graph n)
  norm_map' x := by
    change ‖chart ((gramEquiv n).symm (WithLp.ofLp x))‖ = ‖x‖
    rw [← gramRoot_norm]
    change ‖WithLp.toLp 2 (gramEquiv n ((gramEquiv n).symm (WithLp.ofLp x)))‖ = ‖x‖
    rw [LinearEquiv.apply_symm_apply]
    rfl

theorem chart_integral {f : E (n+1) → ℝ}
    (hf : Integrable (fun x => f (embed (chartFrame n) x))) :
    Integrable (fun y => f (chart y)) ∧
    (∫ x, f (embed (chartFrame n) x)) = √((n:ℝ)+1) * ∫ y, f (chart y) := by
  let e := EuclideanSpace.measurableEquiv (Fin n)
  have hm : MeasurePreserving e := EuclideanSpace.volume_preserving_measurableEquiv _
  let h := fun x => f (embed (chartFrame n) (e.symm x))
  have hh : Integrable h := (hm.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  have he : (fun y => f (chart y)) = h ∘ gramRoot n := by
    funext y
    change f (chart y) = f (chart ((gramEquiv n).symm (gramEquiv n y)))
    rw [LinearEquiv.symm_apply_apply]
  have hb : MeasurableEmbedding (gramRoot n) :=
    (gramEquiv n).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hd : LinearMap.det (gramRoot n) ≠ 0 := by rw [gramRoot_det]; positivity
  have hμ := Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd
  rw [gramRoot_det, abs_of_pos (by positivity)] at hμ
  rw [he]
  constructor
  · rw [← hb.integrable_map_iff, hμ]
    exact hh.smul_measure ENNReal.ofReal_ne_top
  · rw [← hm.symm.integral_comp']
    change (∫ x, h x) = √((n:ℝ)+1) * ∫ y, h (gramRoot n y)
    rw [← hb.integral_map, hμ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

end Lp.Density
end
