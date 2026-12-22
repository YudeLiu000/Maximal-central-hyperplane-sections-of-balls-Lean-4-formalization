import OddFactorSeries
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # The differential equation for the analytic factor of A₋ -/
noncomputable section
open Real Set Filter Topology
namespace Lp.Overlap
namespace LocalPhi
variable {q z : ℝ} {g : ℝ → ℝ}

def tDeriv (g : ℝ → ℝ) (t : ℝ) := g t + 2*t*deriv g t
def tSecond (g : ℝ → ℝ) (t : ℝ) := 6*deriv g t + 4*t*deriv (deriv g) t

theorem factor_first (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ z in 𝓝 (0:ℝ), minus q z = z*g (z^2)) :
    ∀ᶠ z in 𝓝 (0:ℝ), Dminus q z = tDeriv g (z^2) := by
  have ht : Tendsto (fun z : ℝ => z^2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0:ℝ))).pow 2).tendsto
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1),
    ht.eventually hg.eventually_analyticAt, eventually_eventually_nhds.mpr he] with z hz ha h
  apply (Dminus_deriv q hz).unique
  apply HasDerivAt.congr_of_eventuallyEq _ h
  convert (hasDerivAt_id' z).mul
    (ha.differentiableAt.hasDerivAt.comp_of_eq z ((hasDerivAt_id' z).fun_pow 2) rfl) using 1
  simp only [tDeriv,Function.comp_apply]
  ring

theorem factor_second (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ z in 𝓝 (0:ℝ), minus q z = z*g (z^2)) :
    ∀ᶠ z in 𝓝 (0:ℝ), DDminus q z = z*tSecond g (z^2) := by
  have ht : Tendsto (fun z : ℝ => z^2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0:ℝ))).pow 2).tendsto
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1),
    ht.eventually hg.eventually_analyticAt, eventually_eventually_nhds.mpr (factor_first hg he)]
      with z hz ha h
  apply (DDminus_deriv q hz).unique
  apply HasDerivAt.congr_of_eventuallyEq _ h
  change AnalyticAt ℝ g (z^2) at ha
  have hd := ha.differentiableAt.hasDerivAt.add
    (((hasDerivAt_id' (z^2)).const_mul 2).mul ha.deriv.differentiableAt.hasDerivAt)
  convert hd.comp_of_eq z ((hasDerivAt_id' z).fun_pow 2) rfl using 1
  simp only [tSecond]
  ring

def eqL (g : ℝ → ℝ) (t : ℝ) := (1-t)*tSecond g t
def eqR (q : ℝ) (g : ℝ → ℝ) (t : ℝ) := (1-q)*(2*tDeriv g t - q*g t)

theorem factor_ode (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ z in 𝓝 (0:ℝ), minus q z = z*g (z^2)) :
    eqL g =ᶠ[𝓝 0] eqR q g := by
  have ha := hg.deriv
  have hb := hg.deriv.deriv
  have hL : AnalyticAt ℝ (eqL g) 0 := by unfold eqL tSecond; fun_prop
  have hR : AnalyticAt ℝ (eqR q g) 0 := by unfold eqR tDeriv; fun_prop
  apply (hL.frequently_eq_iff_eventually_eq hR).mp
  have ht : Tendsto (fun z : ℝ => z^2) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (((continuousAt_id (x := (0:ℝ))).pow 2).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0)))
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    exact (pow_pos (show 0 < z from hz) 2).ne'
  intro hs
  have h₀ : ∀ᶠ z in 𝓝 (0:ℝ), z ∈ Ioo (-1:ℝ) 1 ∧ minus q z = z*g (z^2) ∧
      Dminus q z = tDeriv g (z^2) ∧ DDminus q z = z*tSecond g (z^2) :=
    (eventually_mem_set.mpr (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1))).and
      (he.and ((factor_first hg he).and (factor_second hg he)))
  obtain ⟨z,hz,hz',h₁,h₂,h₃,h₄⟩ :=
    ((ht.eventually hs).and
      (eventually_mem_nhdsWithin.and (h₀.filter_mono nhdsWithin_le_nhds))).exists
  apply hz
  have h := minus_ode q h₁
  rw [h₂,h₃,h₄] at h
  apply mul_left_cancel₀ (show 0 < z from hz').ne'
  unfold eqL eqR
  linarith only [h]

theorem factor_origin (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ z in 𝓝 (0:ℝ), minus q z = z*g (z^2)) :
    g 0 = b q*q ∧ deriv g 0 = Acoef q*g 0/2 ∧
      deriv (deriv g) 0 = (3-q)*(4-q)*deriv g 0/10 := by
  have hu := (factor_first hg he).self_of_nhds
  simp only [Dminus,tDeriv,add_zero,sub_zero,one_rpow,zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_mul] at hu
  have h₀ : g 0 = b q*q := by
    rw [←hu,b,sub_eq_add_neg,Real.rpow_add two_pos,Real.rpow_one]
    ring
  have ho := factor_ode hg he
  have hv := ho.eq_of_nhds
  simp only [eqL,eqR,tSecond,tDeriv,mul_zero,zero_mul,sub_zero,add_zero] at hv
  have h₁ : deriv g 0 = Acoef q*g 0/2 := by unfold Acoef; linarith only [hv]
  have h := hasDerivAt_id' (0:ℝ)
  have hD := hg.differentiableAt.hasDerivAt
  have hDD := hg.deriv.differentiableAt.hasDerivAt
  have hDDD := hg.deriv.deriv.differentiableAt.hasDerivAt
  have hl := (h.const_sub 1).mul ((hDD.const_mul 6).add ((h.const_mul 4).mul hDDD))
  have hr := ((((hD.add ((h.const_mul 2).mul hDD)).const_mul 2).sub
    (hD.const_mul q)).const_mul (1-q))
  have ht := hl.unique (hr.congr_of_eventuallyEq ho)
  refine ⟨h₀,h₁,?_⟩
  simp only [Pi.add_apply,Pi.mul_apply,mul_zero,zero_mul,add_zero] at ht
  linarith only [ht]

end LocalPhi
end Lp.Overlap
end
#print axioms Lp.Overlap.LocalPhi.factor_origin
