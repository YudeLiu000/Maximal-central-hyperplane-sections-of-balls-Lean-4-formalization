import ScoreBound

/-! Differentiate the mass and second moment of the standardized density. -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Diagonal
open Density Curv
variable {q : ℝ} {j : ℕ}

theorem integrate_abs {f : ℝ → ℝ} (h : Integrable f posVol) :
    Integrable (fun x => f |x|) := by
  have hp : IntegrableOn (fun x => f |x|) (Ioi (0:ℝ)) := by
    apply h.congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    simp [abs_of_pos (show 0 < x from hx)]
  have hm : IntegrableOn (fun x => f |x|) (Iic (0:ℝ)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def,abs_neg,neg_preimage,neg_Iic,neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hp
  simpa only [Iic_union_Ioi, integrableOn_univ] using hm.union hp

private theorem normalized_moment (hq : q ∈ Ioo (0:ℝ) (1/2)) (hj : j = 0 ∨ j = 2) :
    (∫ x : ℝ, x^j * g q x) = 1 := by
  rw [standard_eq hq]
  rcases hj with rfl | rfl
  · simpa only [pow_zero, one_mul] using (FourierTail.standard_density hq.1).mass
  · exact (FourierTail.standard_density hq.1).second

/-- Section 6, including x = 0 with the convention 0 log 0 = 0. -/
theorem log_density_identity (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    q * deriv (fun r => Real.log (g r x)) q =
    score (deriv (fun r => Real.log (sigma r)) q)
      (q * deriv (fun r => Real.log (Moments.C r)) q) (powerCoord q (x^2)) := by
  have hd := (normal_derivative hq).sub (power_derivative hq.1 (sq_nonneg x))
  have he : (fun r => Real.log (g r x)) = logNormal - (fun r => powerCoord r (x^2)) := by
    funext r
    exact Real.log_exp _
  rw [(Moments.log_deriv hq).deriv, he, hd.deriv]
  have hp := hq.1
  unfold score slopeC slopeSigma
  field_simp
  ring

private theorem dg_from_log (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    dg q x = factorScore q x * g q x := by
  have hd : DifferentiableAt ℝ (fun r => g r x) q :=
    ((normal_derivative hq).sub (power_derivative hq.1 (sq_nonneg x))).exp.differentiableAt
  have hp : 0 < g q x := Real.exp_pos _
  have he := log_density_identity hq x
  rw [(Moments.log_deriv hq).deriv,(hd.hasDerivAt.log hp.ne').deriv] at he
  change q * (dg q x / g q x) =
    score (slopeSigma q) (q*slopeC q) (powerCoord q (x^2)) at he
  rw [factorScore,← he]
  have h := hq.1
  field_simp

theorem local_gaussian {b B r : ℝ} (hb : 0 < b) (hB : 0 < B) (hq : 0 < q)
    (hr : r ∈ Ioo (0:ℝ) (1/2)) (hs : b ≤ sigma r) (h₂ : q/2 ≤ r)
    (h₁ : 1 + |slopeSigma r| + |r * slopeC r| ≤ B)
    (h₃ : exp (logNormal r) ≤ B) (x : ℝ) :
    ‖g r x‖ ≤ B * exp (1/2) * exp (-(b^2/2) * x^2) ∧
    ‖dg r x‖ ≤ (B * 17 / (q/2) * B * exp (1/2)) * exp (-(b^2/2) * x^2) := by
  let z := powerCoord r (x^2)
  have hn : 0 ≤ z := Real.rpow_nonneg
    (mul_nonneg (sigma_pos hr.1).le (Real.sqrt_nonneg _)) _
  have hsq : b^2 * x^2 ≤ 1 + z := by
    have hbx := mul_le_mul_of_nonneg_right hs (abs_nonneg x)
    have hxx := pow_le_pow_left₀ (mul_nonneg hb.le (abs_nonneg x)) hbx 2
    rw [mul_pow b, sq_abs] at hxx
    apply hxx.trans
    rcases le_total 1 (sigma r * |x|) with h | h
    · have he := Real.rpow_le_rpow_of_exponent_le h (q_domain hr).le
      rw [Real.rpow_two] at he
      unfold z powerCoord
      rw [Real.sqrt_sq_eq_abs]
      linarith only [he]
    · nlinarith [mul_nonneg (sigma_pos hr.1).le (abs_nonneg x)]
  have hw : |factorScore r x| ≤ B * (17 * exp (z / 2)) / (q/2) := by
    rw [factorScore, abs_div, abs_of_pos hr.1]
    refine div_le_div₀ (by positivity) ?_ (half_pos hq) h₂
    exact (score_bound hn le_rfl).trans
      (mul_le_mul h₁ (quadratic_bound hn) (by positivity) hB.le)
  have hv : exp (z / 2) * exp (-z) ≤ exp (1/2) * exp (-(b^2/2) * x^2) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [hsq]
  have hg : 0 < g r x := Real.exp_pos _
  have hg' : g r x ≤ B * exp (-z) := by
    rw [g, sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le
  constructor
  · rw [Real.norm_of_nonneg hg.le, mul_assoc]
    apply hg'.trans
    apply mul_le_mul_of_nonneg_left _ hB.le
    exact (le_mul_of_one_le_left (Real.exp_pos _).le
      (Real.one_le_exp (show 0 ≤ z/2 by positivity))).trans hv
  rw [dg_from_log hr, Real.norm_eq_abs, abs_mul, abs_of_pos hg]
  calc
    _ ≤ B * (17 * exp (z / 2)) / (q/2) * (B * exp (-z)) := by
      exact mul_le_mul hw hg' hg.le (by positivity)
    _ = (B * 17 / (q/2) * B) * (exp (z / 2) * exp (-z)) := by ring
    _ ≤ _ := by
      rw [mul_assoc (B * 17 / (q/2) * B)]
      exact mul_le_mul_of_nonneg_left hv (by positivity)

theorem dg_zero_moment (hq : q ∈ Ioo (0:ℝ) (1/2)) (hj : j = 0 ∨ j = 2) :
    Integrable (fun x : ℝ => x^j * dg q x) ∧ (∫ x : ℝ, x^j * dg q x) = 0 := by
  obtain ⟨b, B, hb, hB, hu⟩ := local_bounds hq
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hu
  have hi : Integrable (fun x : ℝ => x^j * exp (-(b^2/2) * x^2)) := by
    simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq
      (by positivity : 0 < b^2/2) (by linarith [Nat.cast_nonneg (α := ℝ) j] : -1 < (j:ℝ))
  have hi₀ (r : ℝ) (hr : r ∈ Ioo (0:ℝ) (1/2)) : Integrable (fun x : ℝ => x^j * g r x) := by
    by_contra hh
    exact one_ne_zero ((normalized_moment hr hj).symm.trans (integral_undef hh))
  have hm : ∀ᶠ r in 𝓝 q, AEStronglyMeasurable (fun x : ℝ => x^j * g r x) volume := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with r hr
    exact (hi₀ r hr).aestronglyMeasurable
  have hm' := ((continuous_id.pow j).mul (dg_cont hq)).aestronglyMeasurable (μ := volume)
  have hder (x : ℝ) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) (1/2)) :
      HasDerivAt (fun s => x^j * g s x) (x^j * dg r x) r := by
    have hd : DifferentiableAt ℝ (fun s => g s x) r :=
      ((normal_derivative hr).sub (power_derivative hr.1 (sq_nonneg x))).exp.differentiableAt
    exact hd.hasDerivAt.const_mul _
  let K := B * 17 / (q/2) * B * exp (1/2)
  have hbd : ∀ᵐ x : ℝ, ∀ r ∈ Metric.ball q ε,
      ‖x^j * dg r x‖ ≤ K * (x^j * exp (-(b^2/2) * x^2)) := by
    refine Eventually.of_forall fun x r hr => ?_
    obtain ⟨hr', hs, h₂, h₁, h₃⟩ := he hr
    have hj' : 0 ≤ x^j := by rcases hj with rfl|rfl <;> positivity
    rw [norm_mul, Real.norm_of_nonneg hj', mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (local_gaussian hb hB hq.1 hr' hs h₂ h₁ h₃ x).2 hj'
  obtain ⟨hint,hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x => x^j * g r x) (F' := fun r x => x^j * dg r x)
    hε hm (hi₀ q hq) hm' hbd (hi.const_mul K)
    (Eventually.of_forall fun x r hr => hder x r (he hr).1)
  refine ⟨hint,hd.unique ?_⟩
  apply (hasDerivAt_const q (1:ℝ)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hq.1 hq.2] with r hr
  exact normalized_moment hr hj

end Lp.Diagonal
end
#print axioms Lp.Diagonal.dg_zero_moment
