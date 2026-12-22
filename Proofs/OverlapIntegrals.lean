import Secant
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import ExactPower
import BetaAverages
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Normalization and global integrability in the overlap formula

The overlap at zero is evaluated from the exponential convolution.
The estimate r V(r) ≤ C gives domination at both ends after multiplication
by the kernel in the signed measure of Section 5.
-/

noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Lp.Overlap
variable {q p t r : ℝ}


def alpha (p : ℝ) := 1-2*(1/p)
def h (p x : ℝ) := ∫ y : ℝ, Real.exp (-|y|^p) * Real.exp (-|x-y|^p)

def prefactor (p t : ℝ) :=
  p*t^(2*p) / (J p * h p 0 * Real.Gamma (1+alpha p) * √(1+t^2/2))

theorem reciprocal (hp : 2 < p) : 1/p ∈ Ioo (0:ℝ) (1/2) := by
  have hp₀ : 0 < p := by linarith
  exact ⟨by positivity, (div_lt_div_iff₀ hp₀ two_pos).mpr (by linarith)⟩

theorem h_zero (hp : 0 < p) : h p 0 = b (1/p) * J p := by
  have he : (fun y : ℝ => Real.exp (-|y|^p) * Real.exp (-|(0:ℝ)-y|^p)) =
      (fun y : ℝ => Real.exp (-2*|y|^p)) := by
    funext y
    rw [zero_sub,abs_neg,← Real.exp_add]
    congr 1
    ring
  rw [h,he, integral_comp_abs (f := fun x => Real.exp (-2*x^p)),
    integral_exp_neg_mul_rpow hp two_pos, b, J, Real.rpow_sub (by norm_num : (0:ℝ) < 2),
    Real.rpow_one, neg_div, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    add_comm (1/p)]
  ring

theorem h_zero_pos (hp : 0 < p) : 0 < h p 0 := by
  rw [h_zero hp,b,J]
  exact mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))

theorem factor_const_pos (hp : 2 < p) :
    0 < J p * h p 0 * Real.Gamma (1+alpha p) := by
  have hp₀ : 0 < p := by linarith
  have hα : 0 < alpha p := by unfold alpha; linarith [(reciprocal hp).2]
  exact mul_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (h_zero_pos hp₀))
    (Real.Gamma_pos_of_pos (by positivity))

theorem prefactor_pos (hp : 2 < p) (ht : 0 < t) : 0 < prefactor p t :=
  div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos ht _))
    (mul_pos (factor_const_pos hp) (Real.sqrt_pos.mpr (by positivity)))

/-- Smoothness of the positive multiplier from the signed-kernel formula. -/
theorem prefactor_smooth (hp : 2 < p) (ht : 0 < t) :
    ContDiffAt ℝ ⊤ (prefactor p) t := by
  have hd : ContDiffAt ℝ ⊤ (fun x : ℝ => 1+x^2/2) t := by fun_prop
  have ha : 0 < 1+t^2/2 := by positivity
  have hr : ContDiffAt ℝ ⊤ (fun x : ℝ => x^(2*p)) t := by
    fun_prop (disch := first | exact ht.ne' | exact Or.inl ht.ne' | positivity)
  have hx : ContDiffAt ℝ ⊤ (fun x : ℝ => √(1+x^2/2)) t :=
    hd.sqrt ha.ne'
  have hn : ContDiffAt ℝ ⊤ (fun x : ℝ => p*x^(2*p)) t :=
    contDiffAt_const.mul hr
  have hg : ContDiffAt ℝ ⊤ (fun x : ℝ =>
      J p * h p 0 * Real.Gamma (1+alpha p) * √(1+x^2/2)) t :=
    contDiffAt_const.mul hx
  exact hn.div hg (mul_pos (factor_const_pos hp) (sqrt_pos.mpr ha)).ne'

theorem prefactor_diff (hp : 2 < p) (ht : 0 < t) :
    DifferentiableAt ℝ (prefactor p) t :=
  (prefactor_smooth hp ht).differentiableAt (by simp)

def kernelWeight (p r : ℝ) := r^p / (1+r^p)^3

theorem kernelWeight_cont (hp : 0 < p) : ContinuousOn (kernelWeight p) (Ici 0) := by
  have hc := Real.continuous_rpow_const hp.le
  apply hc.continuousOn.div ((continuous_const.add hc).pow 3).continuousOn
  intro x hx
  exact pow_ne_zero _ (add_pos_of_pos_of_nonneg zero_lt_one
    (Real.rpow_nonneg (show 0 ≤ x from hx) p)).ne'

theorem kernelWeight_pos (p : ℝ) (hr : 0 < r) : 0 < kernelWeight p r := by
  unfold kernelWeight
  positivity

theorem kernelWeight_small (hp : 2 < p) (hr : r ∈ Ioc (0:ℝ) 1) :
    kernelWeight p r ≤ r := by
  have h := Real.rpow_nonneg hr.1.le p
  have hd : 1 ≤ (1+r^p)^3 := one_le_pow₀ (by linarith)
  exact (div_le_self h hd).trans (Real.rpow_le_self_of_le_one hr.1.le hr.2 (by linarith))

theorem kernelWeight_large (hp : 2 < p) (hr : 1 < r) :
    kernelWeight p r ≤ r^(-2:ℝ) := by
  have hr₀ := zero_lt_one.trans hr
  have h₁ := Real.self_le_rpow_of_one_le hr.le (by linarith : 1 ≤ p)
  have h₂ := Real.rpow_pos_of_pos hr₀ p
  rw [kernelWeight,Real.rpow_neg hr₀.le, Real.rpow_two, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ r^p * (r^p)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le h₁ _) h₂.le
    _ = (r^p)^3 := by ring
    _ ≤ (1+r^p)^3 := pow_le_pow_left₀ h₂.le (by linarith) _

def majorant (q : ℝ) := 2*q * ∫ z in Ioo (0:ℝ) 1, weight q (2*q-1) z

theorem V_bound (hq : 0 < q) (hq' : q < 1/2) (hr : 0 < r) :
    r * V q r ≤ majorant q := by
  have hi := (weight_integrable hq' (by linarith : -1 < 2*q-1)).integrable
  rw [V,majorant, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae ((v_integrable hq hq' hr).integrable.const_mul r)
    (hi.const_mul (2*q))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have h₁ := (le_abs_self (vTerm q r z)).trans (by
    simpa only [Real.norm_eq_abs] using v_bound hq hq' hr hz)
  exact (mul_le_mul_of_nonneg_left h₁ hr.le).trans_eq (by field_simp)

theorem U_weight_integrable (hq : 0 < q) (hq' : q < 1/2) (hp : 2 < p) :
    IntegrableOn (fun r => kernelWeight p r * U q r) (Ioi 0) := by
  have hb := (zero_lt_one.trans (b_gt (by linarith : q < 1))).le
  have hc : ContinuousOn (fun r => kernelWeight p r * U q r) (Icc 0 (b q)) :=
    ((kernelWeight_cont (by linarith : 0 < p)).mono Icc_subset_Ici_self).mul
      (U_cont hq hq').continuousOn
  rw [← Ioc_union_Ioi_eq_Ioi hb]
  apply ((hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).union
  apply (integrable_zero _ _ _).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  simp only [U_vanish hq hq' (le_of_lt hr),mul_zero]


theorem V_weight_integrable (hq : 0 < q) (hq' : q < 1/2) (hp : 2 < p) :
    IntegrableOn (fun r => kernelWeight p r * V q r) (Ioi 0) := by
  obtain ⟨_,hv,C,hC⟩ := beta_averages (q := q) ⟨hq,hq'⟩
  have hc : ContinuousOn (fun r => kernelWeight p r * V q r) (Ici 0) :=
    (kernelWeight_cont (by linarith : 0 < p)).mul hv
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · exact ((hc.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one
  have hsub : Ioi (1:ℝ) ⊆ Ici 0 := (Ioi_subset_Ioi (zero_le_one : (0:ℝ) ≤ 1)).trans Ioi_subset_Ici_self
  apply (hi.mul_const C).mono'
    ((hc.mono hsub).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr₀ : 0 < r := zero_lt_one.trans hr
  rw [norm_mul,Real.norm_of_nonneg (kernelWeight_pos p hr₀).le,Real.norm_eq_abs]
  exact mul_le_mul (kernelWeight_large hp hr) (hC r hr₀.le).2 (abs_nonneg _) (Real.rpow_nonneg hr₀.le _)

theorem density_integrable (hp : 2 < p) :
    IntegrableOn (Arc.density p (U (1/p)) (V (1/p))) (Ioi 0) := by
  have hq := reciprocal hp
  have h := (U_weight_integrable hq.1 hq.2 hp).sub (V_weight_integrable hq.1 hq.2 hp)
  unfold Arc.density
  simpa only [IntegrableOn, kernelWeight, Pi.sub_def, mul_sub] using h

end Lp.Overlap
end
#print axioms Lp.Overlap.prefactor_pos
#print axioms Lp.Overlap.prefactor_diff
#print axioms Lp.Overlap.density_integrable



/-! The affine line in z, including strictness on the open interval.
Write z=x³, so the fourth power below is exactly z^(4/3). -/
noncomputable section
open Real Set
namespace Lp.Arc
variable {u v x a d p t r : ℝ}

def fourthLine (u v z : ℝ) := (secantL u v*z-secantB u v)/secantD u v

theorem fourth_residual (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) :
    (x^3)^((4:ℝ)/3) - fourthLine u v (x^3) = remainder u v x / secantD u v := by
  have hD : 0 < secantD u v := by unfold secantD; positivity
  rw [← Real.rpow_natCast_mul hx.le,show (↑(3:ℕ):ℝ)*(4/3) = ((4:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,fourthLine,remainder]
  field_simp
  ring

theorem fourth_interpolates (hu : 0 < u) (hv : 0 < v) :
    fourthLine u v (u^3) = (u^3)^((4:ℝ)/3) ∧
    fourthLine u v (v^3) = (v^3)^((4:ℝ)/3) := by
  have h₁ := fourth_residual hu hv hu
  have h₂ := fourth_residual hu hv hv
  have hz : remainder u v u = 0 ∧ remainder u v v = 0 := by
    unfold remainder secantD secantL secantB
    constructor <;> ring
  rw [hz.1,zero_div] at h₁
  rw [hz.2,zero_div] at h₂
  exact ⟨(sub_eq_zero.mp h₁).symm,(sub_eq_zero.mp h₂).symm⟩

theorem fourth_convex (u v : ℝ) :
    StrictConvexOn ℝ (Ici (0:ℝ)) (fun z : ℝ => z^((4:ℝ)/3) - fourthLine u v z) := by
  have he : (fun z : ℝ => z^((4:ℝ)/3) - fourthLine u v z) =
      fun z : ℝ => z^((4:ℝ)/3) - secantL u v / secantD u v * z -
        (-secantB u v / secantD u v) := by
    funext z
    unfold fourthLine
    ring
  rw [he]
  exact Diagonal.subtract_line (strictConvexOn_rpow (by norm_num)) _ _

theorem fourth_sign (hp : 0 < p) (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : 0 ≤ a) (had : a < d) (hr : 0 < r) :
    let z := kernel p t r ^ 3
    let ell := fourthLine (kernel p t a) (kernel p t d)
    (r ∈ Ioo a d → z^((4:ℝ)/3) - ell z < 0) ∧
    (r ∉ Ioo a d → 0 ≤ z^((4:ℝ)/3) - ell z) := by
  have hd := ha.trans had.le
  have hu := kernel_pos (p := p) ht.1 ha
  have hv := kernel_pos (p := p) ht.1 hd
  have hx := kernel_pos (p := p) ht.1 hr.le
  have hh := kernel_anti hp ht
  let u := kernel p t a
  let v := kernel p t d
  let z (x : ℝ) := kernel p t x ^ 3
  have hdec : StrictAntiOn z (Ici 0) := by
    intro x h₁ y h₂ hxy
    exact pow_lt_pow_left₀ (hh h₁ h₂ hxy) (kernel_pos ht.1 h₂).le (by decide : 3 ≠ 0)
  have he := fourth_interpolates hu hv
  have h := Diagonal.convex_sign (fourth_convex u v)
    (show 0 ≤ z d from pow_nonneg hv.le _) (hdec ha hd had)
    (sub_eq_zero.mpr he.2.symm) (sub_eq_zero.mpr he.1.symm)
    (show 0 ≤ z r from pow_nonneg hx.le _)
  constructor
  · intro hr'
    exact h.2.1 (hdec hr.le hd hr'.2) (hdec ha hr.le hr'.1)
  intro hr'
  rcases lt_trichotomy r a with h₁ | h₁ | h₁
  · exact (h.2.2 (hdec hr.le ha h₁)).le
  · subst r; exact sub_nonneg.mpr he.1.le
  rcases (le_of_not_gt fun h₂ => hr' ⟨h₁,h₂⟩ : d ≤ r).eq_or_lt with h₂ | h₂
  · subst r; exact sub_nonneg.mpr he.2.le
  exact (h.1 (hdec hd hr.le h₂)).le

end Lp.Arc
end
#print axioms Lp.Arc.fourth_sign
#print axioms Lp.Overlap.prefactor_smooth
