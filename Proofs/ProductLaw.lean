import AreaGraph
import OffsetKernel
import Mathlib.MeasureTheory.Integral.Pi

/-! The probability law of the weighted sum of the remaining coordinates. -/
noncomputable section
open MeasureTheory Filter Set Real
namespace Lp.Layers
variable {n : ℕ} {p a b : ℝ} {w : Fin n → ℝ}

def tensor (p : ℝ) (y : Fin n → ℝ) := ∏ i, f p 1 (y i)
def remainder (p : ℝ) (w : Fin n → ℝ) : Measure ℝ :=
  ((volume : Measure (Fin n → ℝ)).withDensity
    (fun y => ENNReal.ofReal (tensor p y))).map (dot w)

theorem tensor_pos (hp : 2 < p) (y : Fin n → ℝ) : 0 < tensor p y :=
  Finset.prod_pos (fun i _ => f_pos hp one_pos (y i))

theorem tensor_meas (n : ℕ) (hp : 2 < p) : Measurable (@tensor n p) := by
  unfold tensor
  have hm := (f_cont hp 1).measurable
  fun_prop

theorem dot_meas (w : Fin n → ℝ) : Measurable (dot w) := by unfold dot; fun_prop

theorem remainder_prob (hp : 2 < p) (w : Fin n → ℝ) : IsProbabilityMeasure (remainder p w) := by
  have h : (∫ y : Fin n → ℝ, tensor p y) = 1 := by
    unfold tensor
    rw [integral_fintype_prod_volume_eq_pow, f_mass hp, one_pow]
  have hi : Integrable (@tensor n p) := by
    by_contra hn
    rw [integral_undef hn] at h
    exact zero_ne_one h
  constructor
  rw [remainder, Measure.map_apply (dot_meas w) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun y => (tensor_pos hp y).le),
    h, ENNReal.ofReal_one]

theorem offset_remainder (hp : 2 < p) (w : Fin n → ℝ) (x : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    offset (remainder p w) g x = ∫ y, tensor p y * g (x+dot w y) := by
  have hm : Measurable (fun y => ENNReal.ofReal (@tensor n p y)) :=
    (tensor_meas n hp).ennreal_ofReal
  have hs : Measurable (fun z => g (x+z)) := by fun_prop
  rw [offset, remainder, integral_map (dot_meas w).aemeasurable hs.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (tensor_pos hp y).le, smul_eq_mul]

def factor (p : ℝ) (n : ℕ) := (c p)^(n+1) * Gamma (1 + (n:ℝ)*(1/p))

theorem factor_pos (hp : 2 < p) (n : ℕ) : 0 < factor p n := by
  have hp₀ : 0 < p := by linarith
  exact mul_pos (pow_pos (c_pos hp) _) (Gamma_pos_of_pos (by positivity))

def raw (p : ℝ) (x : E n) := exp (-(∑ i, |x i|^p))

theorem point_tensor (w y : Fin n → ℝ) (p b : ℝ) :
    tensor p y * f p b (dot w y) = (c p)^(n+1) * b⁻¹ * raw p (point b w y) := by
  rw [raw, Fin.sum_univ_succ, neg_add, Real.exp_add]
  simp [point,prepend,tensor,f, Finset.prod_mul_distrib, ← Real.exp_sum,
    Finset.sum_neg_distrib, neg_div, pow_succ]
  ring

theorem section_density (hp : 2 < p) (hb : 0 < b) (hw : b^2 + ∑ i, w i ^ 2 = 1) :
    Integrable (fun y => tensor p y * f p b (dot w y)) ∧
      (∫ y, tensor p y * f p b (dot w y)) = factor p n * sectionVol p (prepend b w) := by
  let e := areaFrame hb hw
  have hq := Overlap.reciprocal hp
  have hi := Density.K_int (Density.embed e) hq
  have hz := Density.Z_section e hq.1
  unfold Density.Z at hz
  unfold Density.K Density.A at hz hi
  simp only [one_div_one_div] at hz hi
  have hg := chart_integral hb hw (f := raw p) hi
  simp_rw [point_tensor]
  refine ⟨hg.1.const_mul _, ?_⟩
  rw [integral_const_mul, mul_assoc, ← hg.2]
  change (c p)^(n+1) * (∫ x, raw p (Density.embed e x)) = _
  change (∫ x, raw p (Density.embed e x)) = _ at hz
  rw [hz, factor, mul_assoc]

theorem section_remainder (hp : 2 < p) (ha : 0 < a) (hb : 0 < b)
    (hw : b^2 + (a^2 + ∑ i, w i ^ 2) = 1) :
    sectionVol p (prepend b (Fin.cons a w)) =
      (factor p (n+1))⁻¹ * F p (remainder p w) a b := by
  have hw' : b^2 + ∑ i, (Fin.cons a w i)^2 = 1 := by
    simpa [Fin.sum_univ_succ] using hw
  have hc := section_density hp hb hw'
  rw [F_rescale _ ha, ← inv_mul_cancel_left₀ (factor_pos hp (n+1)).ne'
    (sectionVol p (prepend b (Fin.cons a w))), ← hc.2]
  congr 1
  let μ := fun _ : Fin (n+1) => (volume : Measure ℝ)
  have hm := (measurePreserving_piFinSuccAbove μ 0).symm
  let G := fun z : ℝ × (Fin n → ℝ) =>
    f p 1 z.1 * (tensor p z.2 * f p b (a*z.1 + dot w z.2))
  let H := fun y : Fin (n+1) → ℝ => tensor p y * f p b (dot (Fin.cons a w) y)
  have he : H ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm = G := by
    funext z
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq]
    simp [H,G,tensor,dot,Fin.prod_univ_succ,Fin.sum_univ_succ,mul_assoc]
  have hi := (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) (g := H)).mpr hc.1
  rw [he] at hi
  refine (hm.integral_comp' H).symm.trans ?_
  change (∫ z, (H ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm) z
    ∂(volume.prod volume)) = _
  change Integrable G (volume.prod volume) at hi
  rw [he, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [offset_remainder hp _ _ (f_cont hp b).measurable, ← integral_const_mul]

end Lp.Layers
end
#print axioms Lp.Layers.section_remainder
