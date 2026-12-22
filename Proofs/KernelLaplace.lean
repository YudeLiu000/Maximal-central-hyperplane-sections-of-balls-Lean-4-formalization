import OffsetKernel
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Local holomorphic continuation of a two-variable Laplace integral
restricted to an exponential curve. The signed weight only needs to
be integrable. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers.Laplace
variable {a b r u v δ N : ℝ} {z : ℂ}

def phase (a b r : ℝ) (z : ℂ) (u v : ℝ) :=
  ((a:ℂ) - Complex.exp (-z)) * u + ((b:ℂ) - r * Complex.exp z) * v
def velocity (r : ℝ) (z : ℂ) (u v : ℝ) :=
  Complex.exp (-z) * u - r * Complex.exp z * v

theorem phase_deriv (a b r u v : ℝ) (z : ℂ) :
    HasDerivAt (fun w => phase a b r w u v) (velocity r z u v) z := by
  unfold phase velocity
  convert ((((hasDerivAt_id' z).neg.cexp.const_sub (a:ℂ)).mul_const (u:ℂ)).add
    ((((hasDerivAt_id' z).cexp.const_mul (r:ℂ)).const_sub (b:ℂ)).mul_const (v:ℂ))) using 1
  simp only [Pi.neg_apply]
  ring

def region (a b r δ N : ℝ) : Set ℂ := {z | a+δ < (Complex.exp (-z)).re ∧
  b+δ < ((r:ℂ) * Complex.exp z).re ∧ ‖Complex.exp (-z)‖ < N ∧ ‖(r:ℂ) * Complex.exp z‖ < N}

theorem region_open (a b r δ N : ℝ) : IsOpen (region a b r δ N) := by
  unfold region
  have h₁ : Continuous (fun z : ℂ => Complex.exp (-z)) := by fun_prop
  have h₂ : Continuous (fun z : ℂ => (r:ℂ)*Complex.exp z) := by fun_prop
  exact (isOpen_lt (continuous_const (y := a+δ)) (Complex.continuous_re.comp h₁)).inter
    ((isOpen_lt (continuous_const (y := b+δ)) (Complex.continuous_re.comp h₂)).inter
      ((isOpen_lt h₁.norm (continuous_const (y := N))).inter
       (isOpen_lt h₂.norm (continuous_const (y := N)))))

theorem phase_bound (hz : z ∈ region a b r δ N) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ‖Complex.exp (phase a b r z u v)‖ ≤ Real.exp (-(δ*(u+v))) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [phase, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
  have h := hz.2.1
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  nlinarith [mul_le_mul_of_nonneg_right hz.1.le hu, mul_le_mul_of_nonneg_right h.le hv]

theorem velocity_bound (hz : z ∈ region a b r δ N) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ‖velocity r z u v‖ ≤ N * (u+v) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul ((r:ℂ) * Complex.exp z), Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hu, Real.norm_of_nonneg hv, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hz.2.2.1.le hu)
    (mul_le_mul_of_nonneg_right hz.2.2.2.le hv)

theorem product_bound (hd : 0 < δ) (hz : z ∈ region a b r δ N) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ‖Complex.exp (phase a b r z u v) * velocity r z u v‖ ≤ N/δ := by
  have hn := lt_of_le_of_lt (norm_nonneg _) hz.2.2.1
  rw [norm_mul]
  refine (mul_le_mul (phase_bound hz hu hv) (velocity_bound hz hu hv)
    (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), ← mul_div_assoc, le_div_iff₀ hd]
  have h : δ * (u+v) ≤ exp (δ * (u+v)) := by linarith [Real.add_one_le_exp (δ*(u+v))]
  nlinarith only [mul_le_mul_of_nonneg_right h hn.le]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f U V : X → ℝ}

def wave (a b r : ℝ) (f U V : X → ℝ) (z : ℂ) (x : X) :=
  Complex.exp (phase a b r z (U x) (V x)) * f x
def waveD (a b r : ℝ) (f U V : X → ℝ) (z : ℂ) (x : X) :=
  Complex.exp (phase a b r z (U x) (V x)) * velocity r z (U x) (V x) * f x
def transform (μ : Measure X) (a b r : ℝ) (f U V : X → ℝ) (z : ℂ) :=
  ∫ x, wave a b r f U V z x ∂μ

theorem wave_int (hf : Integrable f μ) (hm : Measurable f) (hU : Measurable U)
    (hV : Measurable V) (hu : ∀ x, 0 ≤ U x) (hv : ∀ x, 0 ≤ V x)
    (hd : 0 < δ) (hz : z ∈ region a b r δ N) : Integrable (wave a b r f U V z) μ := by
  have ht : Measurable (wave a b r f U V z) := by unfold wave phase; fun_prop
  refine hf.norm.mono' ht.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [wave, norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg (f x)) ((phase_bound hz (hu x) (hv x)).trans
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd.le (add_nonneg (hu x) (hv x))))))

theorem analytic_region (hf : Integrable f μ) (hm : Measurable f) (hU : Measurable U)
    (hV : Measurable V) (hu : ∀ x, 0 ≤ U x) (hv : ∀ x, 0 ≤ V x) (hd : 0 < δ) :
    AnalyticOnNhd ℂ (transform μ a b r f U V) (region a b r δ N) := by
  apply (Complex.analyticOnNhd_iff_differentiableOn (region_open _ _ _ _ _)).mpr
  intro z hz
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp ((region_open _ _ _ _ _).mem_nhds hz)
  have hm₁ (w : ℂ) : Measurable (wave a b r f U V w) := by unfold wave phase; fun_prop
  have hm₂ : Measurable (waveD a b r f U V z) := by unfold waveD phase velocity; fun_prop
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := wave a b r f U V) (F' := waveD a b r f U V) (x₀ := z) hε
    (Eventually.of_forall fun w => (hm₁ w).aestronglyMeasurable)
    (wave_int hf hm hU hV hu hv hd hz) hm₂.aestronglyMeasurable
    (bound := fun x => (N/δ) * ‖f x‖)
    (Eventually.of_forall fun x w hw => by
      rw [waveD, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (product_bound hd (hsub hw) (hu x) (hv x)) (norm_nonneg _))
    (hf.norm.const_mul _)
    (Eventually.of_forall fun x w _ => (phase_deriv a b r (U x) (V x) w).cexp.mul_const (f x : ℂ))
  exact hh.2.differentiableAt.differentiableWithinAt

def realTransform (μ : Measure X) (a b r : ℝ) (f U V : X → ℝ) (t : ℝ) :=
  ∫ x, Real.exp ((a-exp (-t))*U x + (b-r*exp t)*V x) * f x ∂μ

theorem analytic_transform (hf : Integrable f μ) (hm : Measurable f) (hU : Measurable U)
    (hV : Measurable V) (hu : ∀ x, 0 ≤ U x) (hv : ∀ x, 0 ≤ V x)
    {t : ℝ} (ha : a < exp (-t)) (hb : b < r*exp t) :
    AnalyticAt ℝ (realTransform μ a b r f U V) t := by
  let δ := min ((exp (-t)-a)/2) ((r*exp t-b)/2)
  let N := max ‖Complex.exp (-t)‖ ‖(r:ℂ) * Complex.exp t‖ + 1
  have hd : 0 < δ := lt_min (by linarith) (by linarith)
  have hz : (t:ℂ) ∈ region a b r δ N := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
      unfold δ
      linarith [min_le_left ((exp (-t)-a)/2) ((r*exp t-b)/2)]
    · rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
      unfold δ
      linarith [min_le_right ((exp (-t)-a)/2) ((r*exp t-b)/2)]
    · exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    · exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have he : realTransform μ a b r f U V =
      Complex.reCLM ∘ transform μ a b r f U V ∘ Complex.ofRealCLM := by
    funext s
    unfold realTransform
    change _ = (∫ x, wave a b r f U V s x ∂μ).re
    have hw (x : X) : wave a b r f U V s x =
        (↑(Real.exp ((a-exp (-s))*U x + (b-r*exp s)*V x) * f x) : ℂ) := by
      simp [wave,phase]
    simp_rw [hw]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [he]
  have hc : AnalyticAt ℝ (transform μ a b r f U V) (Complex.ofRealCLM t) :=
    (analytic_region hf hm hU hV hu hv hd _ hz).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (hc.comp (Complex.ofRealCLM.analyticAt _))

end Lp.Layers.Laplace
end
