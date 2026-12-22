import SumDensity
import Mathlib.Analysis.Convolution

noncomputable section
open Set Real MeasureTheory Filter
namespace Lp.Triple
open Layers Curv
variable {p β γ : ℝ}

theorem sum_integrable (hp : 2 < p) (hb : 0 < β) (hc : 0 < γ) :
    Integrable (sumDensity p β γ) posVol := by
  have h := integrable_posConvolution
    ((d_int hp hb).integrableOn (s := Ioi 0)) ((d_int hp hc).integrableOn (s := Ioi 0))
    (ContinuousLinearMap.mul ℝ ℝ)
  unfold posConvolution at h
  exact (integrable_indicator_iff measurableSet_Ioi).mp h

theorem tested_convolution {f g H : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hm : Measurable H) (hb : ∀ x, ‖H x‖ ≤ 1) :
    (∫ s, (∫ t, f t * g (s-t)) * H s) =
      ∫ t, f t * ∫ y, g y * H (t+y) := by
  let A := fun s t => f t * g (s-t) * H s
  have hi : Integrable (Function.uncurry A) (volume.prod volume) := by
    have h₁ : Integrable (fun z : ℝ × ℝ => f z.2 * g (z.1-z.2)) (volume.prod volume) :=
      hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg
    refine h₁.norm.mono' (h₁.aestronglyMeasurable.mul
      (hm.comp measurable_fst).aestronglyMeasurable) ?_
    filter_upwards with z
    simp only [Function.uncurry,A,norm_mul]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg (f z.2)) (norm_nonneg (g (z.1-z.2)))) (hb z.1)
  simp_rw [← integral_mul_const]
  apply (integral_integral_swap (f := A) hi).trans
  apply integral_congr_ae
  filter_upwards with t
  rw [← integral_add_left_eq_self _ t,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp [A,mul_assoc]

theorem mod_test (f g : ℝ → ℝ) :
    (∫ s in Ioi (0:ℝ), f s * g s) = ∫ s, (Ioi 0).indicator f s * g s := by
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with s
  by_cases h : s ∈ Ioi (0:ℝ) <;> simp [h]

theorem pos_test {f g H : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hm : Measurable H) (hH : ∀ x, ‖H x‖ ≤ 1) :
    (∫ s in Ioi (0:ℝ), (∫ t in (0:ℝ)..s, f t*g (s-t)) * H s) =
      ∫ b in Ioi (0:ℝ), f b * ∫ c in Ioi (0:ℝ), g c * H (b+c) := by
  rw [mod_test _ H,mod_test f]
  have he := posConvolution_eq_convolution_indicator f g (ContinuousLinearMap.mul ℝ ℝ)
  unfold posConvolution convolution at he
  simp only [ContinuousLinearMap.mul_apply'] at he
  rw [he,tested_convolution (hf.indicator measurableSet_Ioi) (hg.indicator measurableSet_Ioi) hm hH]
  simp_rw [mod_test g]

theorem tested_sum (hp : 2 < p) (hb : 0 < β) (hc : 0 < γ)
    {H : ℝ → ℝ} (hm : Measurable H) (hH : ∀ x, ‖H x‖ ≤ 1) :
    (∫ s in Ioi (0:ℝ), sumDensity p β γ s * H s) =
      ∫ b in Ioi (0:ℝ), d p β b * ∫ c in Ioi (0:ℝ), d p γ c * H (b+c) := by
  exact pos_test (d_int hp hb) (d_int hp hc) hm hH

end Lp.Triple
end
