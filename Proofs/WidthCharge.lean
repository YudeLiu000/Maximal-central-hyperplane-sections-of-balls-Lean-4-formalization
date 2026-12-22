import ShapeJoint
import ShapeBounds

/-! Integrability of the charge, total contribution and each conditional
loss under the common product measure. Transposing the distinguished
width bounds each loss by the already integrable charge. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Width
variable {m : ℕ} {p a b M z : ℝ} {F B : ℝ → ℝ} {U : Fin m → ℝ → ℝ}

theorem common_positive (hp : 2 < p) (ha : 0 < a) (m : ℕ) :
    ∀ᵐ x ∂productLaw m p a, ∀ i, 0 < x i := by
  letI := Layers.width_finite hp ha
  apply ae_all_iff.mpr
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Option (Fin m) => law p a) (i := i)).eventually
    (law_positive p a)

theorem tailY_cont (m : ℕ) : Continuous (tailY (ι := Fin m)) :=
  continuous_pi fun i => continuous_apply (some i)

theorem weight_meas (hB : Measurable B) (hU : ∀ i, Measurable (U i)) (z : ℝ) :
    Measurable (weight Finset.univ B U z) := by unfold weight psi tailY; fun_prop

theorem ratio_meas (p a b : ℝ) : Measurable (ratio p a b) := by unfold ratio; fun_prop

theorem ratio_max (hp : 2 < p) (hb : 0 < b) (hle : b ≤ a) {x : ℝ} (hx : 0 < x) :
    ratio p a b x ≤ (a/b)^(p+1) := by
  have ha := hb.trans_le hle
  have hp₀ : 0 ≤ p := by linarith
  have h : a^(-p) ≤ b^(-p) := by
    rw [Real.rpow_neg ha.le,Real.rpow_neg hb.le]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (rpow_le_rpow hb.le hle hp₀)
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr h)) (by positivity)))

variable {d : Fin m → ℝ}

theorem weight_bound (hp : 2 < p) (hb : 0 < b) (hle : b ≤ a)
    (hd : ∀ i, 0 < d i ∧ d i ≤ a) (hz : 0 < z) {x : Option (Fin m) → ℝ} (hx : ∀ i, 0 < x i) :
    ‖weight Finset.univ (ratio p a b) (fun i => ratio p a (d i)) z x‖ ≤
      (a/b)^(p+1) * ∏ i, (a/d i)^(p+1) := by
  have ha := hb.trans_le hle
  have huu (i : Fin m) := ratio_pos ha (hd i).1 p (tailY x i)
  unfold weight psi
  rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _)
    (Finset.prod_nonneg fun i _ => (huu i).le))]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun i _ => (huu i).le) (by positivity)
  · exact max_le ((sub_le_self _ (ratio_pos ha hb p _).le).trans (ratio_max hp hb hle hz))
      (by positivity)
  exact Finset.prod_le_prod (fun i _ => (huu i).le)
    (fun i _ => ratio_max hp (hd i).1 (hd i).2 (hx _))

theorem integrable_main (hp : 2 < p) (ha : 0 < a) (h : BoundedShape F M)
    (hB : Measurable B) (hU : ∀ i, Measurable (U i))
    {C : ℝ} (hW : ∀ x : Option (Fin m) → ℝ, (∀ i, 0 < x i) → ‖weight Finset.univ B U z x‖ ≤ C) :
    Integrable (charge Finset.univ F B U z) (productLaw m p a) ∧
    Integrable (contribution Finset.univ F B U z) (productLaw m p a) := by
  have hw := weight_meas hB hU z
  have hi := ((product_lengths hp ha m z).const_mul (2*M)).mul_const C
  have hm : Measurable (charge Finset.univ F B U z) :=
    ((measurable_pi_apply none).mul
      ((h.jointW Finset.univ (tailY_cont m) (continuous_apply none)
        (continuous_const (y := z))).neg.measurable.max measurable_const)).mul hw
  have ht : Measurable (contribution Finset.univ F B U z) :=
    (h.joint_motion Finset.univ (tailY_cont m) (continuous_apply none)
        (continuous_const (y := z))).measurable.mul hw
  have he (x : Option (Fin m) → ℝ) :
      (2*M)*((|z|+|x none|) * lengths Finset.univ (tailY x)) =
        (|z|+|x none|)*(2*M*lengths Finset.univ (tailY x)) := by ring
  constructor
  · apply hi.mono' hm.aestronglyMeasurable
    filter_upwards [common_positive hp ha m] with x hx
    have hw' := h.boundW Finset.univ (tailY x) (x none) z
    rw [charge,norm_mul,he]
    refine mul_le_mul ?_ (hW x hx) (norm_nonneg _) (mul_nonneg (by positivity)
      ((norm_nonneg _).trans hw'))
    rw [norm_mul,Real.norm_eq_abs (x none),Real.norm_of_nonneg (le_max_right _ _)]
    rw [Real.norm_eq_abs] at hw'
    exact mul_le_mul (le_add_of_nonneg_left (abs_nonneg _))
      (max_le ((neg_le_abs _).trans hw') ((abs_nonneg _).trans hw'))
      (le_max_right _ _) (by positivity)
  apply hi.mono' ht.aestronglyMeasurable
  filter_upwards [common_positive hp ha m] with x hx
  change ‖motion F (x none) z (widths Finset.univ (tailY x)) *
      weight Finset.univ B U z x‖ ≤ _
  rw [norm_mul,he]
  have hd' := h.bound_motion Finset.univ (tailY x) (x none) z
  exact mul_le_mul hd' (hW x hx) (norm_nonneg _) ((norm_nonneg _).trans hd')

variable {R c : ℝ} {k : ℕ}

theorem integrable_loss (hp : 2 < p) (ha : 0 < a)
    (hR : 0 < R) (hc : 0 < c) (hk : 2 ≤ k) (he : Even k) (hz : 0 < z)
    (hB : Measurable B) (hU : ∀ i, Measurable (U i))
    (hb : AntitoneOn B (Ioi 0)) (hu : ∀ i, AntitoneOn (U i) (Ioi 0))
    (hu₀ : ∀ i t, 0 < t → 0 ≤ U i t)
    (hi : Integrable (charge Finset.univ (radialMarginal R c k) B U z) (productLaw m p a))
    (i : Fin m) : Integrable (loss Finset.univ (radialMarginal R c k) B U z i) (productLaw m p a) := by
  letI := Layers.width_finite hp ha
  let F := radialMarginal R c k
  obtain ⟨M,h⟩ := radial_bounded hR hc hk he
  have hm : Measurable (loss Finset.univ F B U z i) :=
    ((widthMean_meas h.smooth.cont (Finset.univ.erase i) (tailY_cont m)
      (continuous_apply (some i)) (continuous_apply none) (continuous_const (y := z))).mul
        ((h.jointY Finset.univ i (tailY_cont m) (continuous_apply none)
          (continuous_const (y := z))).neg.measurable.max measurable_const)).mul
      (weight_meas hB hU z)
  have h₀ (x : Option (Fin m) → ℝ) (hx : ∀ j, 0 < x j) (j : Fin m) :
      0 ≤ loss Finset.univ F B U z j x := by
    have hprof : DecreasingProfile (boxes (widths (Finset.univ.erase j) (tailY x)) F) :=
      radial_profile hR hc hk he (widths_forall fun _ _ => hx _)
    exact mul_nonneg (mul_nonneg (widthMean_nonneg hprof (hx none) hz (hx (some j)))
        (le_max_right _ _)) (psi_nonneg (fun l _ => hu₀ l) (fun _ _ => hx _))
  have ht : MeasurePreserving (exchange i) (productLaw m p a) (productLaw m p a) :=
    exchange_preserves (law p a) i
  rw [← ht.integrable_comp_emb (exchange i).measurableEmbedding]
  refine hi.mono' (hm.comp (exchange i).measurable).aestronglyMeasurable ?_
  filter_upwards [common_positive hp ha m] with x hx
  have hp' (j : Fin m) (l : Option (Fin m)) : 0 < exchange j x l := by
    rw [exchange_apply]
    exact hx _
  rw [Function.comp_apply,Real.norm_of_nonneg (h₀ _ (hp' i) i)]
  exact (Finset.single_le_sum (f := fun j => loss Finset.univ F B U z j (exchange j x))
    (fun j _ => h₀ _ (hp' j) j) (Finset.mem_univ i)).trans
    (exchanged_bound hR hc hk he hz hb (fun j _ => hu₀ j) (fun j _ => hu j) hx)

theorem formula_of_identity {r D : ℝ} (hp : 2 < p) (ha : 0 < a) (hr : 0 < r)
    (hs : r < a^2) (hd : ∀ i, 0 < d i ∧ d i ≤ a)
    (hR : 0 < R) (hc : 0 < c) (hk : 2 ≤ k) (he : Even k)
    (heq : -(Real.pi * a) * D = ∫ z, ∫ x, contribution Finset.univ (radialMarginal R c k)
      (ratio p a (r/a)) (fun i => ratio p a (d i)) z x ∂productLaw m p a ∂law p a) :
    WidthFormula p r a m d (radialMarginal R c k) D := by
  letI := Layers.width_finite hp ha
  have hb := div_pos hr ha
  have hba : r/a ≤ a := (div_le_iff₀ ha).mpr (by nlinarith)
  obtain ⟨M,h⟩ := radial_bounded hR hc hk he
  refine ⟨inferInstance, ?_, heq⟩
  intro z hz
  obtain ⟨h₁,h₂⟩ := integrable_main hp ha h (ratio_meas p a (r/a))
    (fun i => ratio_meas p a (d i)) (fun _ hx => weight_bound hp hb hba hd hz hx)
  refine ⟨h₁,h₂, fun i _ => ?_⟩
  exact integrable_loss hp ha hR hc hk he hz (ratio_meas p a (r/a))
    (fun j => ratio_meas p a (d j)) (ratio_anti hp hb hba)
    (fun j => ratio_anti hp (hd j).1 (hd j).2)
    (fun j t _ => (ratio_pos ha (hd j).1 p t).le) h₁ i

end Lp.Width
end
