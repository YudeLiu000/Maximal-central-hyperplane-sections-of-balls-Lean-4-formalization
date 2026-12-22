import GeneralProduct
import OriginDensity

/-! Original Lemma 3.5 in the normalization of the paper.
ν is the first-coordinate law of U. The extra coordinates have the
independent sum law remainder p v. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
variable {p r α β α' β' : ℝ} {m : ℕ} {v : Fin m → ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem origin_strict (hp : 2 < p) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ α)
    (h : IndependentRadial ν) (hb : 0 < β) (ha : β ≤ α) (hlt : α < α')
    (he : α*β = α'*β') :
    originDensity p (addLaw ν (remainder p v)) α' β' <
      originDensity p (addLaw ν (remainder p v)) α β := by
  letI := remainder_prob hp v
  have ha₀ := hb.trans_le ha
  have ha' := ha₀.trans hlt
  have hb' : 0 < β' := pos_of_mul_pos_right (he ▸ mul_pos ha₀ hb : 0 < α'*β') ha'.le
  rw [originDensity_eq hp ha' hb',originDensity_eq hp ha₀ hb]
  exact div_lt_div_of_pos_right (product_strict hp hv h hb ha hlt he) (by positivity)

theorem origin_ray (hp : 2 < p) (hv : ∀ j, 0 ≤ v j)
    (h : IndependentRadial ν) (hr : 0 < r) :
    StrictAntiOn (PairKernel.ray (originDensity p (addLaw ν (remainder p v))) r)
      {a | 0 < a ∧ r/a ≤ a ∧ ∀ j, v j ≤ a} := by
  rintro a ⟨ha,hb,hw⟩ b _ hab
  exact origin_strict hp (fun j => ⟨hv j,hw j⟩) h (div_pos hr ha) hb hab
    ((mul_div_cancel₀ r ha.ne').trans (mul_div_cancel₀ r (ha.trans hab).ne').symm)

end Lp.Layers
end
#print axioms Lp.Layers.origin_strict
#print axioms Lp.Layers.origin_ray
