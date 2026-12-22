import OriginProduct

/-! Equality with the usual convolution convention x-y-s. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {p a b : ℝ} {m : ℕ}

omit [IsProbabilityMeasure ν] in
theorem independent_symmetric (h : IndependentRadial ν) (H : ℝ → ℝ) :
    (∫ s, H (-s) ∂ν) = ∫ s, H s ∂ν := by
  rcases h with rfl|⟨G,h⟩
  · simp [integral_dirac]
  rw [h.marginal_int,h.marginal_int,← integral_neg_eq_self]
  simp_rw [neg_sq,neg_neg]

theorem remainder_symmetric (hp : 2 < p) (v : Fin m → ℝ) {H : ℝ → ℝ} (hc : Continuous H) :
    (∫ s, H (-s) ∂remainder p v) = ∫ s, H s ∂remainder p v := by
  have he (f : ℝ → ℝ) (h : Measurable f) :
      (∫ s, f s ∂remainder p v) = ∫ u, tensor p u * f (dot v u) := by
    simpa only [offset,zero_add] using offset_remainder hp v 0 h
  rw [he _ (by fun_prop),he _ hc.measurable,← integral_neg_eq_self]
  have hd (u : Fin m → ℝ) : dot v (-u) = -dot v u := by
    simp [dot,Finset.sum_neg_distrib]
  have ht (u : Fin m → ℝ) : tensor p (-u) = tensor p u := by simp [tensor,f_even]
  simp_rw [ht,hd,neg_neg]

theorem add_symmetric (hp : 2 < p) (v : Fin m → ℝ) (h : IndependentRadial ν)
    {H : ℝ → ℝ} (hc : TestControl H) :
    (∫ s, H (-s) ∂addLaw ν (remainder p v)) = ∫ s, H s ∂addLaw ν (remainder p v) := by
  letI := remainder_prob hp v
  have hc' : TestControl (fun s => H (-s)) := by
    simpa only [zero_sub] using hc.affine 0
  have he (F : ℝ → ℝ) (hf : TestControl F) :
      (∫ s, F s ∂addLaw ν (remainder p v)) =
        ∫ t, ∫ s, F (t+s) ∂remainder p v ∂ν := by
    simpa only [offset,zero_add] using offset_sum ν (remainder p v) hf 0
  rw [he _ hc',he _ hc,← independent_symmetric h]
  apply integral_congr_ae
  filter_upwards with t
  simp_rw [show ∀ s : ℝ, -(-t+s) = t+ -s by intro s; ring]
  exact remainder_symmetric hp v (H := fun s => H (t+s))
    (hc.cont.comp (continuous_const.add continuous_id))

theorem pairMarginal_eq (hp : 2 < p) (v : Fin m → ℝ) (h : IndependentRadial ν)
    (a : ℝ) (hb : 0 < b) (x : ℝ) :
    pairMarginal p (addLaw ν (remainder p v)) a b x =
      ∫ y, f p a y * ∫ s, f p b (x-y-s) ∂addLaw ν (remainder p v) := by
  have hf : TestControl (f p b) := ⟨f_cont hp b,_,f_norm hp hb⟩
  unfold pairMarginal offset
  apply integral_congr_ae
  filter_upwards with y
  have he := add_symmetric hp v h (hf.affine (x-y))
  rw [show (fun s => f p b (x-y+s)) = (fun s => f p b (x-y- -s)) by simp]
  exact congrArg (f p a y * ·) he

end Lp.Layers
end
#print axioms Lp.Layers.pairMarginal_eq
