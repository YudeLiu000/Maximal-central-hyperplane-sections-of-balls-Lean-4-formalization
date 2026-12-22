import ProductDensity
import DensityChart

/-! All differentiated coordinates give identical contributions.
The graph parameterization then reduces each to a one-dimensional test. -/
noncomputable section
open MeasureTheory Filter Set Real
namespace Lp.Density
open Diagonal
variable {n : ℕ} {q : ℝ}

def permVec (σ : Equiv.Perm (Fin (n+1))) (x : E (n+1)) : E (n+1) :=
  WithLp.toLp 2 (fun i => x (σ i))

theorem perm_mem (σ : Equiv.Perm (Fin (n+1))) {x : E (n+1)}
    (hx : x ∈ plane (diag (n+1) (n+1))) : permVec σ x ∈ plane (diag (n+1) (n+1)) := by
  rw [diag_plane] at hx ⊢
  exact (Equiv.sum_comp σ (fun i => x i)).trans hx

def permPlane (σ : Equiv.Perm (Fin (n+1))) :
    plane (diag (n+1) (n+1)) ≃ₗᵢ[ℝ] plane (diag (n+1) (n+1)) where
  toFun x := ⟨permVec σ x, perm_mem σ x.property⟩
  invFun x := ⟨permVec σ.symm x, perm_mem σ.symm x.property⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    exact congrArg (fun k => (x : E (n+1)) k) (σ.apply_symm_apply i)
  right_inv x := by
    apply Subtype.ext
    ext i
    exact congrArg (fun k => (x : E (n+1)) k) (σ.symm_apply_apply i)
  map_add' _ _ := by apply Subtype.ext; ext i; rfl
  map_smul' _ _ := by apply Subtype.ext; ext i; rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖permVec σ x‖^2 = ‖(x : E (n+1))‖^2
    rw [Lp.norm_sq, Lp.norm_sq]
    exact Equiv.sum_comp σ (fun i => ((x : E (n+1)) i)^2)

theorem dotG_same (e : E n ≃ₗᵢ[ℝ] plane (diag (n+1) (n+1))) (i j : Fin (n+1)) :
    (∫ x, dotG (embed e) i q x) = ∫ x, dotG (embed e) j q x := by
  let σ := Equiv.swap i j
  let f := (e.trans (permPlane σ)).trans e.symm
  have hm : MeasurePreserving f.toMeasurableEquiv := f.measurePreserving
  rw [← hm.integral_comp' (dotG (embed e) i q)]
  apply integral_congr_ae
  filter_upwards with x
  have hx (k : Fin (n+1)) : embed e (f x) k = embed e x (σ k) := by
    change ((e (e.symm (permPlane σ (e x)))) : E (n+1)) k = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  change dotG (embed e) i q (f x) = _
  unfold dotG prodG
  simp_rw [hx]
  rw [show σ i = j from Equiv.swap_apply_left i j,
    Equiv.prod_comp σ (fun k => g q (embed e x k))]

theorem W_sum_deriv (n : ℕ) (j : Fin (n+1)) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    deriv (W (n+1)) q =
      √(2 * Real.pi) * (((n:ℝ)+1) * ∫ x, dotG (embed (chartFrame n)) j q x) := by
  change deriv (normalized (diag (n+1) (n+1))) q = _
  rw [(normalized_sum_deriv (chartFrame n) hq).deriv]
  rw [Finset.sum_congr rfl (fun i _ => dotG_same (q := q) (chartFrame n) i j)]
  simp

theorem g_neg (q x : ℝ) : g q (-x) = g q x := by simp [g]

theorem test_abs (n : ℕ) (q x : ℝ) :
    (∫ z : Fin n → ℝ, (∏ i, g q (z i)) * g q (-(x + ∑ i, z i))) = test n q (x^2) := by
  rw [test, Real.sqrt_sq_eq_abs]
  rcases le_total x 0 with hx | hx
  · rw [abs_of_nonpos hx]
    simp_rw [neg_add, sub_eq_add_neg]
  · rw [abs_of_nonneg hx, ← MeasureTheory.integral_neg_eq_self]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Pi.neg_apply, g_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]

def piece (i : Fin (n+1)) (q : ℝ) (y : E (n+1)) :=
  factorScore q (y i) * (∏ j, g q (y j))

theorem piece_chart (n : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) (z : Fin n → ℝ) :
    piece (Fin.succ 0) q (chart (Fin.cons x z)) =
      ((∏ i, g q (z i)) * g q (-(x + ∑ i, z i))) * dg q x := by
  rw [piece, dg_score hq, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp [chart, Fin.sum_univ_succ]
  ring

theorem dotG_test (n : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    (∫ x, dotG (embed (chartFrame (n+1))) (Fin.succ 0) q x) =
      √((n:ℝ)+2) * ∫ x, test n q (x^2) * dg q x := by
  have hi := (prodG_integral (embed (chartFrame (n+1))) hq).1 (Fin.succ 0)
  have hc := chart_integral (f := piece (n := n+1) (Fin.succ 0) q) hi
  refine hc.2.trans ?_
  rw [Nat.cast_succ, show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
  congr 1
  let μ := fun _ : Fin (n+1) => (volume : Measure ℝ)
  have hm := (measurePreserving_piFinSuccAbove μ 0).symm
  let F := fun p : ℝ × (Fin n → ℝ) =>
    ((∏ i, g q (p.2 i)) * g q (-(p.1 + ∑ i, p.2 i))) * dg q p.1
  let H := fun y : Fin (n+1) → ℝ => piece (Fin.succ 0) q (chart y)
  have he : H ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm = F := by
    funext p
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq]
    exact piece_chart n hq _ _
  have hi' := (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) (g := H)).mpr hc.1
  rw [he] at hi'
  refine (hm.integral_comp' H).symm.trans ?_
  change (∫ p, (H ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm) p
    ∂(volume.prod volume)) = _
  change Integrable F (volume.prod volume) at hi'
  rw [he, integral_prod _ hi']
  apply integral_congr_ae
  filter_upwards with x
  rw [← test_abs, ← integral_mul_const]

theorem W_test_deriv (n : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    deriv (W (n+2)) q = ((n:ℝ)+2)*√(2*Real.pi*((n:ℝ)+2)) *
      ∫ x, test n q (x^2) * dg q x := by
  rw [W_sum_deriv (n+1) (Fin.succ 0) hq, dotG_test n hq,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Nat.cast_succ]
  ring

end Lp.Density
end
#print axioms Lp.Density.W_test_deriv
