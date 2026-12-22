import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# The three partial derivatives in Step 1 of Lemma 3.6

The simultaneous variation of w and z is computed by transporting
the rectangle by a diagonal linear transformation of determinant one.
-/

open MeasureTheory Filter Set Real
namespace Lp.Width
noncomputable section

/-- H with the other widths absorbed in the smooth function F. -/
def widthH (F : ℝ → ℝ) (v w z : ℝ) : ℝ :=
  ∫ u in -w..w, ∫ r in -z..z, -(deriv F (v-u-r))

/-- Alternating sum of the four corners. -/
def corners (A : ℝ → ℝ) (v w z : ℝ) : ℝ :=
  A (v+w-z) - A (v-w-z) - (A (v+w+z) - A (v-w+z))

variable {A F G J : ℝ → ℝ}

private theorem int_neg_deriv (hF : ∀ x, HasDerivAt F (G x) x)
    (hc : Continuous G) (v z : ℝ) :
    (∫ r in -z..z, -G (v-r)) = F (v-z) - F (v+z) := by
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left G,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hc.intervalIntegrable _ _),
    sub_neg_eq_add, neg_sub]

theorem rectangle_corners (hA : ∀ x, HasDerivAt A (F x) x)
    (hF : ∀ x, HasDerivAt F (G x) x) (hc : Continuous G) (v w z : ℝ) :
    (∫ u in -w..w, ∫ r in -z..z, -G (v-u-r)) = corners A v w z := by
  have hfc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have h₁ : Continuous (fun x => F (v-z-x)) := hfc.comp (continuous_const.sub continuous_id)
  have h₂ : Continuous (fun x => F (v+z-x)) := hfc.comp (continuous_const.sub continuous_id)
  simp_rw [int_neg_deriv hF hc, show ∀ u : ℝ, v-u-z = v-z-u by intro u; ring,
    show ∀ u : ℝ, v-u+z = v+z-u by intro u; ring]
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left F, intervalIntegral.integral_comp_sub_left F,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hA x) (hfc.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hA x) (hfc.intervalIntegrable _ _)]
  unfold corners
  ring_nf

private theorem signed_inner (hF : ∀ x, HasDerivAt F (G x) x)
    (hG : ∀ x, HasDerivAt G (J x) x) (hc : Continuous J) (v u z : ℝ) :
    (∫ r in -z..z, (u-r)*(-J (v-u-r))) =
      (u-z)*G (v-u-z) - F (v-u-z) - ((u+z)*G (v-u+z) - F (v-u+z)) := by
  let f := fun r : ℝ => (u-r)*G (v-u-r) - F (v-u-r)
  have hcont : Continuous (fun r => (u-r)*(-J (v-u-r))) :=
    (continuous_const.sub continuous_id).mul (hc.comp (continuous_const.sub continuous_id)).neg
  have hd (r : ℝ) : HasDerivAt f ((u-r)*(-J (v-u-r))) r := by
    have h := (hasDerivAt_id' r).const_sub (v-u)
    have hg := (hG (v-u-r)).comp r h
    have hf := (hF (v-u-r)).comp r h
    convert ((((hasDerivAt_id' r).const_sub u).mul hg).sub hf) using 1
    simp only [Function.comp_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hcont.intervalIntegrable _ _)]
  unfold f
  simp only [sub_neg_eq_add]

/-- Evaluation of the signed rectangular integral by its four corners. -/
theorem signed_corners (hF : ∀ x, HasDerivAt F (G x) x)
    (hG : ∀ x, HasDerivAt G (J x) x) (hc : Continuous J) (v w z : ℝ) :
    (∫ u in -w..w, ∫ r in -z..z, (u-r)*(-J (v-u-r))) =
      (w+z)*F (v-w+z) - (w-z)*F (v-w-z) -
      ((-w+z)*F (v+w+z) - (-w-z)*F (v+w-z)) := by
  let f := fun u : ℝ => (u+z)*F (v-u+z) - (u-z)*F (v-u-z)
  let g := fun u : ℝ => (u-z)*G (v-u-z) - F (v-u-z) - ((u+z)*G (v-u+z) - F (v-u+z))
  have hfc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have hgc : Continuous G := continuous_iff_continuousAt.mpr fun x => (hG x).continuousAt
  have h₁ : Continuous (fun u : ℝ => v-u-z) := (continuous_const.sub continuous_id).sub continuous_const
  have h₂ : Continuous (fun u : ℝ => v-u+z) := (continuous_const.sub continuous_id).add continuous_const
  have hcont : Continuous g :=
    (((continuous_id.sub continuous_const).mul (hgc.comp h₁)).sub (hfc.comp h₁)).sub
    (((continuous_id.add continuous_const).mul (hgc.comp h₂)).sub (hfc.comp h₂))
  have hd (u : ℝ) : HasDerivAt f (g u) u := by
    have hi := hasDerivAt_id' u
    have h := hi.const_sub v
    have ha := (hi.add_const z).mul ((hF (v-u+z)).comp u (h.add_const z))
    have hb := (hi.sub_const z).mul ((hF (v-u-z)).comp u (h.sub_const z))
    convert ha.sub hb using 1
    unfold g
    simp only [Function.comp_apply]
    ring
  simp_rw [signed_inner hF hG hc]
  change (∫ u in -w..w, g u) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hcont.intervalIntegrable _ _)]
  unfold f
  simp only [sub_neg_eq_add]

theorem widthH_eq (hA : ∀ x, HasDerivAt A (F x) x)
    (hF : ∀ x, HasDerivAt F (G x) x) (hc : Continuous G) (v w z : ℝ) :
    widthH F v w z = corners A v w z := by
  have hd : deriv F = G := funext fun x => (hF x).deriv
  unfold widthH
  rw [hd]
  exact rectangle_corners hA hF hc v w z

/-- Differentiation on a compact rectangle, with either orientation. -/
theorem rect_deriv {H D : ℝ → ℝ × ℝ → ℝ}
    (hc : ∀ s, Continuous (H s)) (hd : Continuous (Function.uncurry D))
    (he : ∀ s t, HasDerivAt (fun r => H r t) (D s t) s)
    (a b c d : ℝ) :
    HasDerivAt (fun s => ∫ u in a..b, ∫ r in c..d, H s (u,r))
      (∫ u in a..b, ∫ r in c..d, D 0 (u,r)) 0 := by
  have hp (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
      HasDerivAt (fun s => ∫ u in a..b, ∫ r in c..d, H s (u,r))
      (∫ u in a..b, ∫ r in c..d, D 0 (u,r)) 0 := by
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))
    have hi {g : ℝ × ℝ → ℝ} (hg : Continuous g) : Integrable g μ := by
      unfold μ
      rw [Measure.prod_restrict]
      exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hi' {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
        (∫ u in a..b, ∫ r in c..d, g (u,r)) = ∫ t, g t ∂μ := by
      simp_rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd]
      exact (integral_prod _ (hi hg)).symm
    have hd₀ : Continuous (D 0) := hd.comp (continuous_const.prodMk continuous_id)
    obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:ℝ) 1).prod
      ((isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := c) (b := d))))
      |>.exists_bound_of_continuousOn hd.continuousOn
    have hb : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball (0:ℝ) 1, ‖D s t‖ ≤ M := by
      unfold μ
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with t ht
      exact fun s hs => hM (s,t) ⟨Metric.ball_subset_closedBall hs,
        Ioc_subset_Icc_self ht.1,Ioc_subset_Icc_self ht.2⟩
    simp_rw [fun s => hi' (hc s),hi' hd₀]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := H) (F' := D) (bound := fun _ => M) zero_lt_one
      (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
      (hi (hc 0)) hd₀.aestronglyMeasurable hb (integrable_const M)
      (Eventually.of_forall fun t s _ => he s t)).2
  have hq (a b : ℝ) (hab : a ≤ b) :
      HasDerivAt (fun s => ∫ u in a..b, ∫ r in c..d, H s (u,r))
      (∫ u in a..b, ∫ r in c..d, D 0 (u,r)) 0 := by
    rcases le_total c d with h|h
    · exact hp a b c d hab h
    simp_rw [intervalIntegral.integral_symm (a := d) (b := c),intervalIntegral.integral_neg]
    exact (hp a b d c hab h).neg
  rcases le_total a b with h|h
  · exact hq a b h
  simp_rw [intervalIntegral.integral_symm (a := b) (b := a)]
  exact (hq b a h).neg

theorem area_preserving (v w z s : ℝ) :
    widthH F v (exp (-s)*w) (exp s*z) =
    ∫ u in -w..w, ∫ r in -z..z, -(deriv F (v-exp (-s)*u-exp s*r)) := by
  have hi (u : ℝ) := intervalIntegral.integral_comp_mul_left
    (a := -z) (b := z) (fun r => -deriv F (v-exp (-s)*u-r)) (exp_pos s).ne'
  simp only [mul_neg,smul_eq_mul] at hi
  simp_rw [hi]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left
    (fun u => ∫ r in -(exp s*z)..exp s*z, -deriv F (v-u-r)) (exp_pos (-s)).ne',
    mul_neg,smul_eq_mul,exp_neg,inv_inv,inv_mul_cancel_left₀ (exp_pos s).ne']
  rfl

theorem area_derivative (hF : ∀ x, HasDerivAt F (G x) x)
    (hG : ∀ x, HasDerivAt G (J x) x) (hc : Continuous J) (v w z : ℝ) :
    HasDerivAt (fun s => widthH F v (exp (-s)*w) (exp s*z))
      (∫ u in -w..w, ∫ r in -z..z, (u-r)*(-J (v-u-r))) 0 := by
  let H := fun (s : ℝ) (t : ℝ × ℝ) => -G (v-exp (-s)*t.1-exp s*t.2)
  let D := fun (s : ℝ) (t : ℝ × ℝ) =>
    (exp (-s)*t.1-exp s*t.2) * (-J (v-exp (-s)*t.1-exp s*t.2))
  have hg : Continuous G := continuous_iff_continuousAt.mpr fun x => (hG x).continuousAt
  have h₁ (s : ℝ) : Continuous (H s) := by unfold H;fun_prop
  have h₂ : Continuous (Function.uncurry D) := by unfold D;fun_prop
  have h₃ (s : ℝ) (t : ℝ × ℝ) : HasDerivAt (fun r => H r t) (D s t) s := by
    have h := ((((hasDerivAt_id' s).neg.exp.mul_const t.1).const_sub v).sub
      ((hasDerivAt_id' s).exp.mul_const t.2))
    convert ((hG _).comp s h).neg using 1
    unfold D
    simp only [Pi.neg_apply,Pi.sub_apply]
    ring
  have h := rect_deriv h₁ h₂ h₃ (-w) w (-z) z
  simp_rw [area_preserving,show deriv F = G from funext fun x => (hF x).deriv]
  simpa only [H,D,neg_zero,exp_zero,one_mul] using h

/-- Step 1 with the partial derivatives and both double integrals made explicit.
The input hypotheses say exactly F' = G and G' = J, with J continuous. -/
theorem width_derivatives (hF : ∀ x, HasDerivAt F (G x) x)
    (hG : ∀ x, HasDerivAt G (J x) x) (hc : Continuous J) (v w z : ℝ) :
    deriv (fun x => widthH F x w z) v = (∫ u in -w..w, ∫ r in -z..z, -J (v-u-r)) ∧
    z * deriv (fun x => widthH F v w x) z - w * deriv (fun x => widthH F v x z) w =
      (∫ u in -w..w, ∫ r in -z..z, (u-r)*(-J (v-u-r))) := by
  let P := fun x => ∫ t in (0:ℝ)..x, F t
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have hg : Continuous G := continuous_iff_continuousAt.mpr fun x => (hG x).continuousAt
  have hp (x : ℝ) : HasDerivAt P (F x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have h := widthH_eq hp hF hg
  have h₁ := hasDerivAt_id' v
  have h₂ := hasDerivAt_id' w
  have h₃ := hasDerivAt_id' z
  have hv := (((hp (v+w-z)).comp v ((h₁.add_const w).sub_const z)).sub
    ((hp (v-w-z)).comp v ((h₁.sub_const w).sub_const z))).sub
    (((hp (v+w+z)).comp v ((h₁.add_const w).add_const z)).sub
    ((hp (v-w+z)).comp v ((h₁.sub_const w).add_const z)))
  have hw := (((hp (v+w-z)).comp w ((h₂.const_add v).sub_const z)).sub
    ((hp (v-w-z)).comp w ((h₂.const_sub v).sub_const z))).sub
    (((hp (v+w+z)).comp w ((h₂.const_add v).add_const z)).sub
    ((hp (v-w+z)).comp w ((h₂.const_sub v).add_const z)))
  have hz := (((hp (v+w-z)).comp z (h₃.const_sub (v+w))).sub
    ((hp (v-w-z)).comp z (h₃.const_sub (v-w)))).sub
    (((hp (v+w+z)).comp z (h₃.const_add (v+w))).sub
    ((hp (v-w+z)).comp z (h₃.const_add (v-w))))
  have ha : HasDerivAt (fun s => exp (-s)*w) (-w) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).neg.exp.mul_const w
  have hb : HasDerivAt (fun s => exp s*z) z 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).exp.mul_const z
  have hu := ha.const_add v
  have hl := ha.const_sub v
  have h₄ := ((hp _).comp (0:ℝ) (hu.sub hb)).sub ((hp _).comp (0:ℝ) (hl.sub hb))
  have h₅ := ((hp _).comp (0:ℝ) (hu.add hb)).sub ((hp _).comp (0:ℝ) (hl.add hb))
  have hd := area_derivative hF hG hc v w z
  simp_rw [h] at hd ⊢
  rw [rectangle_corners hF hG hc]
  constructor
  · exact hv.deriv.trans (by unfold corners; ring)
  · apply (congrArg₂ (fun a b => z*a - w*b) hz.deriv hw.deriv).trans
    have he := (h₄.sub h₅).unique hd
    simp only [Pi.add_apply,Pi.sub_apply,neg_zero,exp_zero,one_mul] at he
    rw [← he]
    ring


end
end Lp.Width

