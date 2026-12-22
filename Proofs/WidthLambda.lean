import WidthIntegral
import WidthDerivative
import Transfer

/-!
# Section 3, the transfer inequality for the largest remaining width

The parameter λ and both weighted integrals are explicit. The proof combines
the partial derivative formulas, Fubini, and the Q-order comparison.
-/
open MeasureTheory Set
namespace Lp.Width
noncomputable section

variable {F G : ℝ → ℝ} {v w z t : ℝ}

def totalWidth (F : ℝ → ℝ) (v w z : ℝ) :=
  ∫ u in -w..w, ∫ r in -z..z, F (v-u-r)

def signedWidth (F : ℝ → ℝ) (v w z : ℝ) :=
  ∫ u in -w..w, ∫ r in -z..z, (u-r)*F (v-u-r)

def widthLambda (F : ℝ → ℝ) (v w z : ℝ) :=
  max (-deriv (fun x => widthH F x w z) v) 0 / totalWidth F v w z

private theorem kernel_linear {K : ℝ → ℝ} (hK : Continuous K)
    (hF : Continuous F) (hG : Continuous G) (a v L : ℝ) :
    (∫ x in -L..L, K x * (a * F (v-x) - G (v-x))) =
    a * (∫ x in -L..L, K x * F (v-x)) + ∫ x in -L..L, K x * (-G (v-x)) := by
  have hv : Continuous (fun x : ℝ => v-x) := continuous_const.sub continuous_id
  have ha : Continuous (fun x : ℝ => a * (K x * F (v-x))) :=
    continuous_const.mul (hK.mul (hF.comp hv))
  have hb : Continuous (fun x : ℝ => K x * (-G (v-x))) := hK.mul (hG.comp hv).neg
  rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  change K x * (a*F (v-x) - G (v-x)) = a*(K x*F (v-x)) + K x*(-G (v-x))
  ring

theorem q_identities (hf : Smooth2 F) (hz : 0 < z) (hw : z < w) (a v : ℝ) :
    totalWidth (qFun a F) v w z = a * totalWidth F v w z +
      deriv (fun x => widthH F x w z) v ∧
    signedWidth (qFun a F) v w z = a * signedWidth F v w z +
      (z * deriv (fun x => widthH F v w x) z - w * deriv (fun x => widthH F v x z) w) := by
  have hn := width_derivatives (fun x => (hf.d x).hasDerivAt)
    (fun x => (hf.dd x).hasDerivAt) hf.cont2 v w z
  have hq : Continuous (qFun a F) := (continuous_const.mul hf.cont).sub hf.cont2
  have hg : Continuous (fun x => -(deriv (deriv F) x)) := hf.cont2.neg
  constructor
  · unfold totalWidth
    rw [hn.1, plain_integral hz hw hq, plain_integral hz hw hf.cont,
      plain_integral hz hw hg]
    exact kernel_linear (trap_continuous w z) hf.cont hf.cont2 a v (w+z)
  · unfold signedWidth
    rw [hn.2, signed_integral hz hw hq, signed_integral hz hw hf.cont,
      signed_integral hz hw hg]
    exact kernel_linear ((clip_continuous w z).mul (trap_continuous w z))
      hf.cont hf.cont2 a v (w+z)

/-- Unfold the full half-line comparison into the two rectangle
integrals, retaining the factor at the selected zero. -/
theorem double_integral_barExt {Q : ℝ → ℝ} (hz : 0 < z) (hw : z < w) (hv : 0 < v)
    (htv : t ≤ v) (h : OrderedKernel Q t) :
    ∃ c ∈ Ici t, 0 ≤ barExt w z v c ∧ barExt w z v c * Q c = 0 ∧
      barExt w z v c * totalWidth Q v w z ≤ signedWidth Q v w z := by
  obtain ⟨c,hct,hpos,hzero,hcomp⟩ :=
    trapezoid_weighted hz hw hv h.width htv h.cont h.order
  have hf := trapezoid_fold hz hw hv h.width htv h.cont h.order
  have h₁ := kernel_fold (L := w+z) hv.le hf.tc
    (fun x hx => (hf.support x (hx.trans (le_abs_self _))).1) h.cont h.even
  have h₂ := kernel_fold (L := w+z) hv.le hf.kc
    (fun x hx => (hf.support x (hx.trans (le_abs_self _))).2) h.cont h.even
  refine ⟨c,hct,hpos,hzero,?_⟩
  rw [totalWidth,signedWidth,plain_integral hz hw h.cont v,signed_integral hz hw h.cont v,h₁]
  exact hcomp.trans h₂.ge

/-- The signed conditional mean is the ratio of the two integrals above.
The ordering hypothesis is only needed at the specified nonnegative λ. -/
theorem width_transfer (hf : Smooth2 F) (hz : 0 < z) (hw : z < w) (hv : 0 < v)
    (htv : t ≤ v) (hT : 0 < totalWidth F v w z)
    (h : OrderedKernel (qFun (widthLambda F v w z) F) t) :
    0 ≤ z * deriv (fun x => widthH F v w x) z - w * deriv (fun x => widthH F v x z) w +
      max (-deriv (fun x => widthH F x w z) v) 0 * (signedWidth F v w z / totalWidth F v w z) := by
  obtain ⟨h₁,h₂⟩ := q_identities hf hz hw (widthLambda F v w z) v
  have hp : 0 ≤ totalWidth (qFun (widthLambda F v w z) F) v w z := by
    rw [h₁, widthLambda, div_mul_cancel₀ _ hT.ne']
    linarith [le_max_left (-deriv (fun x => widthH F x w z) v) 0]
  obtain ⟨c,_,hc,_,hcomp⟩ := double_integral_barExt hz hw hv htv h
  have hs : 0 ≤ signedWidth (qFun (widthLambda F v w z) F) v w z :=
    (mul_nonneg hc hp).trans hcomp
  rw [h₂, widthLambda] at hs
  convert hs using 1
  ring

/-- The actual marginal from Step 2, smoothed by all the other intervals. -/
theorem radial_transfer {R c : ℝ} {k : ℕ} {ts : List ℝ}
    (hR : 0 < R) (hc : 0 < c) (hk : 2 ≤ k) (he : Even k)
    (hp : ∀ x ∈ ts, 0 < x) (hmax : ∀ x ∈ ts, x ≤ t) (hm : t = 0 ∨ t ∈ ts)
    (hz : 0 < z) (hw : z < w) (hv : 0 < v) (htv : t ≤ v)
    (hT : 0 < totalWidth (boxes ts (radialMarginal R c k)) v w z) :
    let f := boxes ts (radialMarginal R c k)
    0 ≤ z * deriv (fun x => widthH f v w x) z - w * deriv (fun x => widthH f v x z) w +
      max (-deriv (fun x => widthH f x w z) v) 0 * (signedWidth f v w z / totalWidth f v w z) := by
  have hl : 0 ≤ widthLambda (boxes ts (radialMarginal R c k)) v w z :=
    div_nonneg (le_max_right _ _) hT.le
  have hs : Smooth2 (boxes ts (radialMarginal R c k)) := by
    rw [marginal_eq]
    exact (initial_smooth (by positivity : 0 < (R ^ k)⁻¹) hk he c).iterate ts
  exact width_transfer hs hz hw hv htv hT (radial_order hR hc hk he hl hp hmax hm)

end
end Lp.Width
