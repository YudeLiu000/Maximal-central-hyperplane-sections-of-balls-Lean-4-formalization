import CrossIntegral
import TestedSum

noncomputable section
open Set Real MeasureTheory Filter
namespace Lp.Triple
open Layers Curv
variable {p α β γ u v : ℝ}

theorem law_ae (p a : ℝ) : ∀ᵐ s ∂Width.law p a, 0 < s :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem measured_cmp (hp : 2 < p) (hb : 0 < β) (hc : 0 < γ) (hu : 0 < u) (hv : u < v)
    {a : ℝ} (ha : 0 < a) :
    (∫ b, ∫ c, cmp u v (b+c) a ∂Width.law p γ ∂Width.law p β) =
      ∫ s in Ioi (0:ℝ), sumDensity p β γ s * cmp u v s a := by
  let H := (Ioi (0:ℝ)).indicator (fun s => cmp u v s a)
  have hm : Measurable H :=
    ((cmp_cont hu hv).comp (show Continuous (fun s : ℝ => (s,a)) by fun_prop)).measurable.indicator
      measurableSet_Ioi
  have hbnd (x : ℝ) : ‖H x‖ ≤ 1 := by
    by_cases h : x ∈ Ioi (0:ℝ)
    · simpa only [H,indicator_of_mem h] using cmp_le hu hv h ha
    simp [H,h]
  have he := tested_sum hp hb hc hm hbnd
  rw [width_integral hp hb]
  refine Eq.trans ?_ (he.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb'
    rw [width_integral hp hc]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc'
    have h : b+c ∈ Ioi (0:ℝ) := add_pos (show 0 < b from hb') (show 0 < c from hc')
    simp only [H,indicator_of_mem h]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp only [H,indicator_of_mem hs]

theorem cmp_integral (hp : 2 < p) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ)
    (ht : Triangle p α β γ) (hu : 0 < u) (hv : u < v) :
    0 < ∫ a, ∫ b, ∫ c, cmp u v (b+c) a ∂Width.law p γ ∂Width.law p β ∂Width.law p α := by
  have hf := sum_integrable hp hb hc
  have hg : Integrable (d p α) posVol := (d_int hp ha).integrableOn
  have hi := cross_int hf hg hu hv
  have h := cross_pos hf hg (fun _ hx => d_positive hp ha hx) (sum_strict hp ha hb hc ht) hu hv
  rw [quad,integral_prod_symm _ hi] at h
  rw [width_integral hp ha]
  refine h.trans_eq ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha'
  rw [measured_cmp hp hb hc hu hv ha',← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  dsimp only [crossTerm]
  ring

end Lp.Triple
end
#print axioms Lp.Triple.cmp_integral
