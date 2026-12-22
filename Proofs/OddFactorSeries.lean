import PhiBounds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Analytic.OfScalars

/-! # Analytic inversion and odd power series in one real variable -/
noncomputable section
open Real Set Filter Topology FormalMultilinearSeries
namespace Lp.Overlap

theorem analytic_inverse_exists {f : ℝ → ℝ} {x d : ℝ}
    (hf : AnalyticAt ℝ f x) (hd : HasDerivAt f d x) (h : d ≠ 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g (f x) ∧ HasDerivAt g d⁻¹ (f x) ∧
      (∀ᶠ u in 𝓝 x, g (f u) = u) ∧ (∀ᶠ v in 𝓝 (f x), f (g v) = v) := by
  have hs : HasStrictDerivAt f d x := by
    rw [← hd.deriv]
    exact hf.hasStrictFDerivAt.hasStrictDerivAt
  have he := hs.hasStrictFDerivAt_equiv h
  refine ⟨hs.localInverse f d x h,?_,(hs.to_localInverse h).hasDerivAt,
    he.eventually_left_inverse,he.eventually_right_inverse⟩
  exact (he.toOpenPartialHomeomorph f).analyticAt_symm'
    he.mem_toOpenPartialHomeomorph_source hf he.hasFDerivAt.fderiv

private theorem log_one : AnalyticAt ℝ log 1 := by
  obtain ⟨g,hg,_,_,hr⟩ := analytic_inverse_exists (x := 0) analyticAt_rexp
    (Real.hasDerivAt_exp 0) (exp_pos _).ne'
  rw [exp_zero] at hg hr
  apply hg.congr
  filter_upwards [hr] with x hx
  exact (log_exp _).symm.trans (congrArg log hx)

theorem minus_analytic (q : ℝ) : AnalyticAt ℝ (minus q) 0 := by
  have hp (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0) (he : f 0 = 1) :
      AnalyticAt ℝ (fun x => (f x)^q) 0 := by
    have hl : AnalyticAt ℝ log (f 0) := by rw [he]; exact log_one
    have h := ((hl.comp hf).mul (analyticAt_const (v := q))).rexp
    apply h.congr
    filter_upwards [hf.continuousAt.eventually (lt_mem_nhds (show 0 < f 0 by rw [he]; norm_num))]
      with x hx
    exact (Real.rpow_def_of_pos hx q).symm
  exact (analyticAt_const (v := (2:ℝ)^(-q))).mul
    ((hp (fun x => 1+x) (by fun_prop) (by norm_num)).sub
      (hp (fun x => 1-x) (by fun_prop) (by norm_num)))

private theorem odd_summable {x : ℝ} {a : ℕ → ℝ}
    (hx : 0 < x) (hs : Summable (fun n => x^n*a n)) :
    Summable (fun k => (x^2)^k*a (2*k+1)) := by
  have hi : Function.Injective (fun k : ℕ => 2*k+1) := by intro i j h; dsimp only at h; omega
  have ht := (hs.comp_injective hi).div_const x
  refine ht.congr ?_
  intro k
  simp only [Function.comp_apply,pow_succ,pow_mul]
  field_simp

theorem analytic_odd_factor {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (ho : ∀ x, f (-x) = - f x) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ᶠ x in 𝓝 0, f x = x*g (x^2) := by
  obtain ⟨p,hp⟩ := hf
  let P := ofScalars ℝ (fun k => p.coeff (2*k+1))
  have hs := hasFPowerSeriesAt_iff.mp hp
  simp only [zero_add,smul_eq_mul] at hs
  have hr : 0 < P.radius := by
    have he : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ HasSum (fun n => x^n*p.coeff n) (f x) :=
      eventually_mem_nhdsWithin.and (hs.filter_mono nhdsWithin_le_nhds)
    obtain ⟨x,hx,h⟩ := he.exists
    have hh := (odd_summable hx h.summable).norm
    refine lt_of_lt_of_le (show 0 < (↑‖x^2‖₊ : ENNReal) by
      exact ENNReal.coe_pos.mpr (nnnorm_pos.mpr (pow_pos hx 2).ne'))
      (P.le_radius_of_summable_norm ?_)
    refine hh.congr ?_
    intro k
    simp only [P,ofScalars_norm,norm_mul,norm_pow,coe_nnnorm]
    ring
  have hg := (P.hasFPowerSeriesOnBall hr).hasFPowerSeriesAt
  refine ⟨P.sum,hg.analyticAt,?_⟩
  have ht := hasFPowerSeriesAt_iff.mp hg
  simp only [P,zero_add,smul_eq_mul,coeff_ofScalars] at ht
  have hn : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,neg_zero] using (continuousAt_id (x := (0:ℝ))).neg.tendsto
  have hsq : Tendsto (fun x : ℝ => x^2) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,zero_pow (by decide : 2 ≠ 0)] using
      ((continuousAt_id (x := (0:ℝ))).pow 2).tendsto
  filter_upwards [hs,hn.eventually hs,hsq.eventually ht] with x h₁ h₂ h₃
  have hm : HasSum (fun n => x^n*p.coeff n-(-x)^n*p.coeff n) (0+2*x*P.sum (x^2)) := by
    rw [zero_add,← zero_add (2*x*P.sum (x^2))]
    apply HasSum.even_add_odd
    · simp only [pow_mul,neg_sq,sub_self]
      exact hasSum_zero
    refine (h₃.mul_left (2*x)).congr_fun ?_
    intro k
    simp only [pow_succ,pow_mul]
    ring
  have hu := (h₁.sub h₂).unique hm
  rw [ho] at hu
  linarith only [hu]

theorem minus_factor (q : ℝ) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ᶠ z in 𝓝 0, minus q z = z*g (z^2) := by
  apply analytic_odd_factor (minus_analytic q)
  intro z
  simp only [minus,diff,sub_neg_eq_add,← sub_eq_add_neg]
  ring

end Lp.Overlap
end
#print axioms Lp.Overlap.minus_factor
#print axioms Lp.Overlap.analytic_inverse_exists
