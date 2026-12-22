import RadialLift

noncomputable section
open Set Real Filter MeasureTheory Topology
namespace Lp.Radial
variable {G P w : ℝ → ℝ} {C : ℝ}

theorem rate_strict (h : PairKernel P w C) (hc : Continuous G)
    (hv : StrictConvexOn ℝ (Ici 0) G)
    (hi : Integrable (fun x : ℝ => G (x^2))) :
    StrictAntiOn (fun t => ∫ s, rate w G t s) (Ioi 0) := by
  intro u hu v hv' huv
  have hu₀ : 0 < u := hu
  have hv₀ : 0 < v := hv'
  let f := fun t s : ℝ => s/t * G ((t-s)^2)
  have hf (t : ℝ) : Continuous (f t) := by unfold f; fun_prop
  have hiu := (conv_deriv h hc hi hu₀).1
  have hiv := (conv_deriv h hc hi hv₀).1
  apply sub_pos.mp
  rw [← integral_sub hiu hiv]
  have he : (fun s => rate w G u s - rate w G v s) =
      fun s => w |s| * (f u s - f v s) := by ext s; simp only [rate,f,mul_sub]
  rw [he]
  apply positive_layer h.anti h.cont h.vanish h.meas h.positive
  · intro a ha
    rw [intervalIntegral.integral_sub ((hf u).intervalIntegrable _ _)
      ((hf v).intervalIntegrable _ _)]
    unfold f
    rw [cap_integral hc a hu₀,cap_integral hc a hv₀]
    exact sub_pos.mpr (cap_strict hc hv ha hu hv' huv)
  · exact ((hf u).sub (hf v)).measurable
  · rw [← he]
    exact hiu.sub hiv

theorem convolution_strict (h : PairKernel P w C) (hc : Continuous G)
    (hv : StrictConvexOn ℝ (Ici 0) G)
    (hi : Integrable (fun x : ℝ => G (x^2))) {H : ℝ → ℝ} (hH : Continuous H)
    (he : ∀ y : ℝ, H y = conv P G (√y)) :
    StrictConvexOn ℝ (Ici 0) H := by
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt H ((-(1:ℝ)/2) * ∫ s, rate w G (√y) s) y := by
    have hs := Real.sqrt_pos.mpr hy
    have ht := ((conv_deriv h hc hi hs).2).comp y ((hasDerivAt_id' y).sqrt hy.ne')
    rw [funext he]
    convert ht using 1
    field_simp
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ici _) hH.continuousOn
  rw [interior_Ici]
  intro u hu v hv' huv
  have hu₀ : 0 < u := hu
  have hv₀ : 0 < v := hv'
  rw [(hd u hu₀).deriv,(hd v hv₀).deriv]
  exact mul_lt_mul_of_neg_left (rate_strict h hc hv hi
    (Real.sqrt_pos.mpr hu₀) (Real.sqrt_pos.mpr hv₀) (Real.sqrt_lt_sqrt hu₀.le huv)) (by norm_num)

end Lp.Radial
end
#print axioms Lp.Radial.convolution_strict
