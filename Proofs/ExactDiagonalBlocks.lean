import Restore3Geometry
import TripleConvex
import DerivativeTest
noncomputable section
open MeasureTheory Set Real
namespace Lp.Space
open Layers
variable {a p q : ℝ}

/-- Peel off equal pairs until two or three coefficients remain. -/
theorem equal_bundle (p : ℝ) (ha : 0 < a) (n : ℕ) :
    Bundle p (List.replicate (n+2) a) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact .pair ha .nil
    | succ n =>
      cases n with
      | zero =>
        apply Bundle.triple ha ha ha _ .nil
        unfold Triangle
        dsimp only
        have h := Real.rpow_pos_of_pos ha (p/(p-1))
        exact ⟨by linarith,by linarith,by linarith⟩
      | succ n => exact .pair ha (ih n (by omega))

theorem diagonal_block (hq : q ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    marginal (block (1/q) (List.replicate n (1/sigma q)) (1/sigma q)) =
    Density.profile n q := by
  have hp := q_domain hq
  have ha := one_div_pos.mpr (Diagonal.sigma_pos hq.1)
  induction n with
  | zero =>
    funext x
    rw [List.replicate_zero,block,(plane_mass hp ha x).2,Density.profile_zero hq,
      Triple.scaled_standard hq]
  | succ n ih =>
    have hv := (block_ok (l := List.replicate n (1/sigma q)) hp ha
      (fun b hb => (List.mem_replicate.mp hb).2.symm ▸ ha)).1
    rw [List.replicate_succ,block,marginal_convolve (vector_valid hp ha) hv,ih,
      funext (fun t => (plane_mass hp ha t).2),← Triple.scaled_standard hq]
    exact funext (fun x => (Density.profile_succ n hq x).symm)

theorem diagonal_test_convex (hq : q ∈ Ioo (0:ℝ) (1/2)) {m : ℕ} (hm : 1 ≤ m) :
    StrictConvexOn ℝ (Ici 0) (Density.test m q) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hp := q_domain hq
  have ha := one_div_pos.mpr (Diagonal.sigma_pos hq.1)
  have he := equal_bundle (1/q) ha k
  rw [List.replicate_succ] at he
  have hc := (blocks_permuted hp ⟨_,List.Perm.refl _,he⟩).2.2.2.2
  rw [diagonal_block hq] at hc
  have h : (fun y => Density.profile (k+1) q (√y)) = Density.test (k+1) q := by
    funext y
    simp only [Density.profile,Density.test,Real.sqrt_sq (Real.sqrt_nonneg y)]
  rwa [h] at hc

end Lp.Space
end