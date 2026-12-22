import KernelLaplace
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Real analyticity at fixed product. Two larger scales give an
integrable weight and a positive margin for the local Laplace transform. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
variable {p a b r x : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]

theorem d_change (hp : 2 < p) (ha : 0 < a) (hx : 0 < x) (t : ℝ) :
    d p x t = (x/a)^(-(p+1)) * exp ((a^(-p) - x^(-p))*|t|^p) * d p a t := by
  have h (s : ℝ) (hs : 0 < s) :
      d p x s = (x/a)^(-(p+1)) * exp ((a^(-p) - x^(-p))*s^p) * d p a s := by
    rw [d_power hp hx hs,d_power hp ha hs, div_rpow hx.le ha.le]
    rw [show -x^(-p)*s^p = (a^(-p) - x^(-p))*s^p + -a^(-p)*s^p by ring, exp_add]
    field_simp
  rcases lt_trichotomy 0 t with ht | rfl | ht
  · rw [abs_of_pos ht, h t ht]
  · simp [d, Curv.D]
  rw [abs_of_neg ht, ← neg_neg (d p x t), ← d_odd, h (-t) (neg_pos.mpr ht), d_odd]
  ring

theorem power_log (p : ℝ) (hx : 0 < x) : x^(-p) = exp (-(p*log x)) := by
  rw [Real.rpow_def_of_pos hx]
  ring_nf

theorem ratio_power (p : ℝ) (hr : 0 < r) (hx : 0 < x) :
    (r/x)^(-p) = r^(-p)*exp (p*log x) := by
  rw [div_rpow hr.le hx.le, power_log p hx, exp_neg, div_inv_eq_mul]

def pairWeight (p a b : ℝ) (z : ℝ × ℝ) := d p a z.1 * d p b (z.1+z.2)
def leftPower (p : ℝ) (z : ℝ × ℝ) := |z.1|^p
def rightPower (p : ℝ) (z : ℝ × ℝ) := |z.1+z.2|^p

theorem ray_transform (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hx : 0 < x) :
    PairKernel.ray (K p ν) r x = (r/(a*b))^(-(p+1)) *
      Laplace.realTransform (volume.prod ν) (a^(-p)) (b^(-p)) (r^(-p))
        (pairWeight p a b) (leftPower p) (rightPower p) (p*log x) := by
  have hi := line_int ν (d_int hp hx) (d_cont hp _).measurable
    (d_cont hp _).measurable (d_norm hp (r/x))
  unfold PairKernel.ray K offset Laplace.realTransform
  simp_rw [← integral_const_mul]
  rw [← integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with z
  unfold leftPower rightPower pairWeight
  have he : (r/(a*b))^(-(p+1)) = (x/a)^(-(p+1)) * ((r/x)/b)^(-(p+1)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), show x/a * (r/x/b) = r/(a*b) by field_simp]
  rw [d_change hp ha hx, d_change hp hb (div_pos hr hx), ratio_power p hr hx, power_log p hx,
    he, exp_add]
  ring

theorem K_analytic (hp : 2 < p) {r : ℝ} (hr : 0 < r) :
    AnalyticOnNhd ℝ (PairKernel.ray (K p ν) r) (Ioi 0) := by
  intro x hx
  change 0 < x at hx
  have hp₀ : 0 < p := by linarith
  let a := x + 1
  let b := r/x + 1
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hA : a^(-p) < exp (-(p*log x)) := by
    rw [← power_log p hx, Real.rpow_neg ha.le, Real.rpow_neg hx.le]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (Real.rpow_lt_rpow hx.le (lt_add_one x) hp₀)
  have hB : b^(-p) < r^(-p)*exp (p*log x) := by
    rw [← ratio_power p hr hx, Real.rpow_neg hb.le, Real.rpow_neg (div_pos hr hx).le]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (Real.rpow_lt_rpow (div_pos hr hx).le (lt_add_one _) hp₀)

  have hf : Integrable (pairWeight p a b) (volume.prod ν) :=
    line_int ν (d_int hp ha) (d_cont hp _).measurable
      (d_cont hp _).measurable (d_norm hp b)
  have hm : Measurable (pairWeight p a b) :=
    ((d_cont hp a).measurable.comp measurable_fst).mul
      ((d_cont hp b).measurable.comp (measurable_fst.add measurable_snd))
  have hU : Measurable (leftPower p) := by unfold leftPower; fun_prop
  have hV : Measurable (rightPower p) := by unfold rightPower; fun_prop
  have hu (z : ℝ × ℝ) : 0 ≤ leftPower p z := by unfold leftPower; positivity
  have hv (z : ℝ × ℝ) : 0 ≤ rightPower p z := by unfold rightPower; positivity
  have h := Laplace.analytic_transform hf hm hU hV hu hv hA hB
  have hc : AnalyticAt ℂ Complex.log (x:ℂ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hx' : (x:ℂ) ∈ Complex.slitPlane := by simp [hx]
    filter_upwards [Complex.isOpen_slitPlane.eventually_mem hx'] with z hz
    exact differentiableAt_id.clog hz
  have hl : AnalyticAt ℝ Real.log x := by
    rw [show Real.log = Complex.reCLM ∘ Complex.log ∘ Complex.ofRealCLM from
      funext (fun y => (Complex.log_ofReal_re y).symm)]
    have hc' : AnalyticAt ℝ Complex.log (Complex.ofRealCLM x) := hc.restrictScalars
    exact (Complex.reCLM.analyticAt _).comp (hc'.comp (Complex.ofRealCLM.analyticAt _))
  have h₀ : AnalyticAt ℝ (fun x => p*log x) x := analyticAt_const.mul hl
  refine (AnalyticAt.mul (analyticAt_const (v := (r/(a*b))^(-(p+1)))) (h.comp (f := fun x => p*log x) h₀)).congr ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  exact (ray_transform ν hp ha hb hr hy).symm

end Lp.Layers
end
#print axioms Lp.Layers.K_analytic
