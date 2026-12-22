import MarginalPositive
import MarginalApprox

/-! The fixed-product lemma for an independent sum of small coordinates
and a general radial remainder. The number of small coordinates may be
zero and their scales may vanish. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers

variable {p c₀ r α β α' β' : ℝ} {m : ℕ} {v : Fin m → ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]

def IndependentRadial (ν : Measure ℝ) : Prop :=
  ν = Measure.dirac 0 ∨ ∃ G, RadialMarginal ν G

theorem dirac_K (hp : 2 < p) (v : Fin m → ℝ) :
    K p (addLaw (Measure.dirac 0) (remainder p v)) = K p (remainder p v) := by
  letI := remainder_prob hp v
  funext a b
  have hc : TestControl (d p b) := ⟨d_cont hp b,_,d_norm hp b⟩
  have he (z : ℝ) : offset (addLaw (Measure.dirac 0) (remainder p v)) (d p b) z =
      offset (remainder p v) (d p b) z := by
    rw [offset_sum _ _ hc,offset,integral_dirac,add_zero]
  unfold K
  simp_rw [he]

theorem product_formulas (hp : 2 < p) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ c₀)
    (h : IndependentRadial ν) :
    KernelFormulas p c₀ (K p (addLaw ν (remainder p v))) := by
  rcases h with h|⟨G,h⟩
  · rw [h,dirac_K hp]
    exact small_formulas hp hv
  letI := remainder_prob hp v
  exact ⟨fun _ _ ha hb => K_swap _ hp ha hb, fun _ hr => K_analytic _ hp hr,
    fun _ hr => K_decay _ hp hr, fun _ _ ha hb => h.K_positive hp (fun i => (hv i).1) ha hb,
    fun _ hr => h.generated hp hr hv⟩

theorem product_strict (hp : 2 < p) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ α)
    (h : IndependentRadial ν) (hb : 0 < β) (ha : β ≤ α) (hlt : α < α')
    (he : α*β = α'*β') :
    K p (addLaw ν (remainder p v)) α' β' < K p (addLaw ν (remainder p v)) α β := by
  have ha₀ := hb.trans_le ha
  have ha' := ha₀.trans hlt
  have hs := ((product_formulas hp hv h).profile hp).strict
    (mul_pos ha₀ hb) ha₀ le_rfl (by nlinarith) hlt
  unfold PairKernel.ray at hs
  rw [mul_div_cancel_left₀ β ha₀.ne',he,mul_div_cancel_left₀ β' ha'.ne'] at hs
  exact hs

theorem product_ray (hp : 2 < p) (hv : ∀ j, 0 ≤ v j)
    (h : IndependentRadial ν) (hr : 0 < r) :
    StrictAntiOn (PairKernel.ray (K p (addLaw ν (remainder p v))) r)
      {a | 0 < a ∧ r/a ≤ a ∧ ∀ j, v j ≤ a} := by
  rintro a ⟨ha,hb,hw⟩ b _ hab
  exact product_strict hp (fun j => ⟨hv j,hw j⟩) h (div_pos hr ha) hb hab
    ((mul_div_cancel₀ r ha.ne').trans (mul_div_cancel₀ r (ha.trans hab).ne').symm)

end Lp.Layers
end
#print axioms Lp.Layers.product_formulas
#print axioms Lp.Layers.product_strict
#print axioms Lp.Layers.product_ray
