import Conditioning
import KernelPositive
import SmoothVolume
import WidthLaw
noncomputable section
open Set Filter Topology MeasureTheory Real
namespace Lp.Layers.LocalArea

variable {n : ℕ} {p b a : ℝ}
abbrev X (n : ℕ) := Fin n → ℝ
abbrev Z (n : ℕ) := ℝ × X n

theorem scale_bound (hp : 2 < p) (x : ℝ) : |x * d p 1 x| ≤ c p*p := by
  have hc := c_pos hp
  have hp₀ : 0 < p := by linarith
  have h : x^2*|x|^(p-2) = |x|^p := by
    by_cases hx : x = 0
    · simp [hx,Real.zero_rpow hp₀.ne']
    rw [← sq_abs x,← Real.rpow_two,← Real.rpow_add (abs_pos.mpr hx),add_sub_cancel]
  have he : x*d p 1 x = c p*p*(|x|^p*exp (-|x|^p)) := by
    rw [d,Curv.D,div_one,one_pow,div_one]
    calc
      _ = c p*p*((x^2*|x|^(p-2))*exp (-|x|^p)) := by ring
      _ = _ := by rw [h]
  rw [he,abs_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (|x|^p)]

def budget (y : X n) : ℝ := 1 + ∑ i, |y i|

theorem weighted_int (hp : 2 < p) (n : ℕ) :
    Integrable (fun y : X n => tensor p y * budget y) := by
  have hi (i : Fin n) : Integrable (fun y : X n => tensor p y * |y i|) := by
    let F := fun j : Fin n => fun x : ℝ => f p 1 x * (if j=i then |x| else 1)
    have hF (j : Fin n) : Integrable (F j) := by
      by_cases hj : j = i
      · simpa [F,hj,mul_comm] using first_int hp one_pos
      simpa [F,hj] using f_int hp one_pos
    have h := Integrable.fintype_prod (μ := fun _ => volume) hF
    simp only [F,Finset.prod_mul_distrib] at h
    simpa [tensor] using h
  simp only [budget,mul_add,mul_one,Finset.mul_sum]
  exact (tensor_int hp n).add (integrable_finset_sum _ (fun i _ => hi i))

def B : Z n →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (X n)
def L (y : X n) : Z n →L[ℝ] ℝ :=
  ∑ i, (y i) • ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (X n)))

theorem L_eval (y : X n) (z : Z n) : L y z = dot z.2 y := by
  simp [L,ContinuousLinearMap.sum_apply,dot,mul_comm]

def F (p : ℝ) (z : Z n) (y : X n) := tensor p y * f p z.1 (dot z.2 y)
def J (p : ℝ) (z : Z n) := ∫ y, F p z y
def DF (p : ℝ) (z : Z n) (y : X n) : Z n →L[ℝ] ℝ :=
  let u := dot z.2 y/z.1
  (tensor p y / z.1^2) • ((-d p 1 u) • L y + (u*d p 1 u-f p 1 u) • B)

theorem DF_spec (hp : 2 < p) {z : Z n} (hz : 0 < z.1) (y : X n) :
    HasFDerivAt (fun x => F p x y) (DF p z y) z := by
  have hb : HasFDerivAt (fun x : Z n => x.1⁻¹) ((-((z.1)^2)⁻¹) • B) z := by
    have hi := (hasDerivAt_inv hz.ne').hasFDerivAt.comp z (B (n:=n)).hasFDerivAt
    convert hi using 1
    apply ContinuousLinearMap.ext
    intro t
    simp [B,ContinuousLinearMap.smulRight_apply,smul_eq_mul,mul_comm]
  have hl : HasFDerivAt (fun x : Z n => dot x.2 y) (L y) z := by
    simpa only [← L_eval] using (L y).hasFDerivAt (x:=z)
  have hd := (f_deriv hp 1 _).hasFDerivAt.comp z (hl.fun_mul hb)
  have hv := (hasFDerivAt_const (tensor p y) z).fun_mul (hd.fun_mul hb)
  convert hv using 1
  · funext t
    simp only [F,Function.comp_apply,f,div_eq_mul_inv,inv_one,mul_one]
    ring
  · apply ContinuousLinearMap.ext
    intro t
    simp only [DF,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.zero_apply,ContinuousLinearMap.one_apply,smul_eq_mul,
      Function.comp_apply,L_eval,div_eq_mul_inv]
    field_simp
    ring

def cap (p a : ℝ) := (c p*p+c p)/a^2

theorem DF_bound (hp : 2 < p) (ha : 0 < a) {z : Z n} (hz : a ≤ z.1) (y : X n) :
    ‖DF p z y‖ ≤ cap p a * (tensor p y * budget y) := by
  have hc := c_pos hp
  have hp₀ : 0 < p := by linarith
  have h₁ := tensor_pos hp y
  have hz₁ := ha.trans_le hz
  have hb : 0 ≤ ∑ i, |y i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold cap budget; positivity)
  intro t
  let u := dot z.2 y/z.1
  have hu : ‖-d p 1 u‖ ≤ c p*p+c p := by
    rw [norm_neg,Real.norm_eq_abs]
    simpa using (d_bound hp 1 u).trans (show c p/1^2*p ≤ c p*p+c p by simp [hc.le])
  have hv : ‖u*d p 1 u - f p 1 u‖ ≤ c p*p+c p :=
    (norm_sub_le _ _).trans (add_le_add (by rw [Real.norm_eq_abs];exact scale_bound hp _)
      (by simpa using f_norm hp one_pos u))
  have ht : ‖B t‖ ≤ ‖t‖ := norm_fst_le t
  have hl : ‖L y t‖ ≤ (∑ i, |y i|) * ‖t‖ := by
    rw [L_eval,dot,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul,Real.norm_eq_abs (y i),mul_comm]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm t.2 i).trans (norm_snd_le t)) (abs_nonneg _)
  dsimp only [DF]
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ tensor p y / z.1^2),
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply]
  have he : tensor p y/z.1^2 ≤ tensor p y/a^2 := by gcongr
  apply le_trans (mul_le_mul he (norm_add_le _ _) (norm_nonneg _) (by positivity))
  rw [norm_smul,norm_smul]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul hu hl (norm_nonneg _) (by positivity))
    (mul_le_mul hv ht (norm_nonneg _) (by positivity))) (by positivity))
  unfold cap budget
  exact le_of_eq (by ring)

theorem F_cont (hp : 2 < p) (z : Z n) : Continuous (F p z) := by
  have hc := f_cont hp 1
  have hd := f_cont hp z.1
  unfold F tensor dot
  fun_prop

theorem F_int (hp : 2 < p) {z : Z n} (hz : 0 < z.1) : Integrable (F p z) := by
  apply ((tensor_int hp n).norm.mul_const (c p/z.1)).mono' (F_cont hp z).aestronglyMeasurable
  filter_upwards with y
  rw [F,norm_mul]
  exact mul_le_mul_of_nonneg_left (f_norm hp hz _) (norm_nonneg _)

theorem DF_meas (hp : 2 < p) (z : Z n) :
    AEStronglyMeasurable (DF p z) volume := by
  have hc := f_cont hp 1
  have hd := d_cont hp 1
  apply Continuous.aestronglyMeasurable
  unfold DF tensor L dot
  fun_prop

theorem DF_cont (hp : 2 < p) {z : Z n} (hz : 0 < z.1) (y : X n) :
    ContinuousAt (fun x => DF p x y) z := by
  have hc := f_cont hp 1
  have hd := d_cont hp 1
  unfold DF dot
  fun_prop (disch := positivity)

theorem J_deriv (hp : 2 < p) {z : Z n} (hz : 0 < z.1) :
    HasFDerivAt (J p) (∫ y, DF p z y) z := by
  have ha := half_pos hz
  have ht : ∀ᶠ x : Z n in 𝓝 z, z.1/2 < x.1 :=
    continuousAt_fst.eventually (lt_mem_nhds (half_lt_self hz))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp ht
  have hb : ∀ᵐ y : X n, ∀ x ∈ Metric.ball z r,
      ‖DF p x y‖ ≤ cap p (z.1/2) * (tensor p y * budget y) :=
    Eventually.of_forall fun y x hx => DF_bound hp ha (le_of_lt (hsub hx)) y
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F p) (F' := DF p) hr (Eventually.of_forall fun x =>
      (F_cont hp x).aestronglyMeasurable) (F_int hp hz)
    (DF_meas hp z) hb ((weighted_int hp n).const_mul _)
    (Eventually.of_forall fun y x hx => DF_spec hp (ha.trans (hsub hx)) y)

theorem J_C1 (hp : 2 < p) {z : Z n} (hz : 0 < z.1) :
    ContDiffAt ℝ 1 (J p) z := by
  have hx : IsOpen {x : Z n | 0 < x.1} := isOpen_lt continuous_const continuous_fst
  have ht : ContDiffOn ℝ (0 + 1) (J p) {x : Z n | 0 < x.1} := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hx).mpr ⟨?_,by simp,?_⟩
    · exact fun x h => (J_deriv hp (show 0 < x.1 from h)).differentiableAt.differentiableWithinAt
    apply contDiffOn_zero.mpr
    intro x h
    have h₁ : 0 < x.1 := h
    have ha := half_pos h₁
    have ht' : ∀ᶠ t : Z n in 𝓝 x, x.1/2 < t.1 :=
      continuousAt_fst.eventually (lt_mem_nhds (half_lt_self h₁))
    have hc : ContinuousAt (fun t : Z n => ∫ y, DF p t y) x := by
      apply continuousAt_of_dominated (F := DF p) (Eventually.of_forall (DF_meas hp)) _
        ((weighted_int hp n).const_mul (cap p (x.1/2))) (Eventually.of_forall (DF_cont hp h₁))
      filter_upwards [ht'] with t ht
      exact Eventually.of_forall fun y => DF_bound hp ha ht.le y
    apply ContinuousAt.continuousWithinAt
    apply hc.congr
    filter_upwards [ht'] with t ht
    exact (J_deriv hp (ha.trans ht)).fderiv.symm
  simpa using ht.contDiffAt (hx.mem_nhds hz)

end Lp.Layers.LocalArea
end