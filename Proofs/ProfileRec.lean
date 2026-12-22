import PairOverlap
import Mathlib.Analysis.Convolution

noncomputable section
open Set Real MeasureTheory Filter
namespace Lp.Density
open Diagonal
variable {q : ℝ}
def profile (n : ℕ) (q x : ℝ) := test n q (x^2)

theorem profile_zero (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) : profile 0 q x = g q x := by
  rw [profile,← test_abs]
  have hm := marg_one 0 hq
  simp [marg] at hm
  simp [g_neg,hm]

theorem profile_succ (n : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    profile (n+1) q x = ∫ t : ℝ, g q t * profile n q (x-t) := by
  let μ := fun _ : Fin (n+1) => (volume : Measure ℝ)
  have hm := (measurePreserving_piFinSuccAbove μ 0).symm
  let F := fun p : ℝ × (Fin n → ℝ) =>
    g q p.1 * ((∏ i, g q (p.2 i)) * g q (-((x+p.1) + ∑ i, p.2 i)))
  have hi : Integrable F (volume.prod volume) := by
    have hc := (g_density hq).cont
    apply ((((g_density hq).integrable.mul_prod (marg_int n hq)).mul_const
      (Real.exp (logNormal q)))).mono'
    · apply Continuous.aestronglyMeasurable
      unfold F
      fun_prop
    filter_upwards with p
    have h₁ := (g_density hq).pos
    have h₂ : 0 ≤ marg n q p.2 := Finset.prod_nonneg fun i _ => (h₁ _).le
    unfold marg at h₂
    dsimp only [F]
    rw [← mul_assoc,Real.norm_of_nonneg (mul_nonneg (mul_nonneg (h₁ _).le h₂) (h₁ _).le)]
    exact mul_le_mul_of_nonneg_left (g_maximum hq _) (mul_nonneg (h₁ _).le h₂)
  let H := fun z : Fin (n+1) → ℝ => (∏ i, g q (z i)) * g q (-(x + ∑ i, z i))
  rw [profile,← test_abs]
  refine (hm.integral_comp' H).symm.trans ?_
  change (∫ p, (H ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm) p
    ∂(volume.prod volume)) = _
  have he : H ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm =
      F := by
    funext p
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq]
    simp [F,H,Fin.sum_univ_succ,Fin.prod_univ_succ,add_assoc,mul_assoc]
  rw [he, integral_prod _ hi]
  symm
  rw [← MeasureTheory.integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with t
  rw [profile,← test_abs,← integral_const_mul,g_neg,sub_neg_eq_add]

end Lp.Density
end
