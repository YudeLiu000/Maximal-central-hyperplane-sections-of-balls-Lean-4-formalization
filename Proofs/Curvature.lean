import CurvIso
import EulerLambda
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
### Evaluation of the second derivative in Lemma 6.2

The normalized symmetric integral is differentiated twice. The second
moment factors into two independent Gamma integrals. No regularity or
differentiation-under-the-integral assumption is needed.
-/
open Real Set MeasureTheory Filter Topology
noncomputable section
namespace Lp
namespace Curv

theorem moment_identity {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    Z₂ (1/q) 0 = -(lambdaZero q / 2) * Z (1/q) 0 := by
  have hq₀ := hq.1
  have hq₁ : 0 < 1-q := by linarith [hq.2]
  have hp := q_domain hq
  have hp₀ : 0 < 1/q := by positivity
  have hΓ := Real.Gamma_pos_of_pos hq₀
  have ha : ((1/q-2)+1)/(1/q) = 1-q := by field_simp; ring
  have hb : (2+1)/(1/q) = 3*q := by field_simp; ring
  have hc : (0+1)/(1/q) = q := by simp
  have hcomb : (2 : ℝ)^(-(1-q)) = (2 : ℝ)^(-(1-2*q)) * (2 : ℝ)^(-q) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  rw [Z₂_zero, Z_zero, wt_integral hp₀ two_pos (by linarith : -1 < 1/q-2),
    wt_integral hp₀ one_pos (by norm_num : (-1 : ℝ) < 2),
    wt_integral hp₀ two_pos neg_one_lt_zero, wt_integral hp₀ one_pos neg_one_lt_zero,
    lambdaZero, show 2-q = (1-q)+1 by ring, Gamma_add_one hq₁.ne',
    show 1+q = q+1 by ring, Gamma_add_one hq₀.ne']
  simp only [neg_div, ha, hb, hc, Real.one_rpow, hcomb, one_div_one_div]
  field_simp

def pref (t : ℝ) := Real.sqrt (1+t^2/2)
def pref₁ (t : ℝ) := t / (2 * pref t)
def model (p t : ℝ) := pref t * Z p t / Z p 0
def model₁ (p t : ℝ) := (pref₁ t * Z p t + pref t * Z₁ p t) / Z p 0

theorem pref_deriv (t : ℝ) : HasDerivAt pref (pref₁ t) t := by
  have hd := ((((hasDerivAt_id' t).fun_pow 2).div_const 2).const_add 1).sqrt
    (by positivity : 1+t^2/2 ≠ 0)
  convert hd using 1
  rw [Nat.cast_ofNat, show (2:ℕ)-1 = 1 by decide, pow_one]
  unfold pref₁ pref
  ring

theorem pref_zero : pref 0 = 1 := by norm_num [pref]
theorem pref₁_zero : pref₁ 0 = 0 := by simp [pref₁]

theorem pref₁_deriv_zero : HasDerivAt pref₁ (1/2) 0 := by
  have hd := (hasDerivAt_id' (0 : ℝ)).fun_div ((pref_deriv 0).const_mul 2)
    (show (2 : ℝ) * pref 0 ≠ 0 by rw [pref_zero]; norm_num)
  norm_num [pref₁_zero, pref_zero] at hd
  exact hd

theorem model_deriv {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (model p) (model₁ p t) t :=
  ((pref_deriv t).mul (Z_deriv hp t).2).div_const _

theorem model₁_zero (p : ℝ) : model₁ p 0 = 0 := by
  simp only [model₁, pref₁_zero, Z₁_zero, zero_mul, mul_zero, add_zero, zero_div]

theorem model₁_deriv_zero {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    HasDerivAt (model₁ (1/q)) ((1-lambdaZero q)/2) 0 := by
  have hp := q_domain hq
  have hz := Z_zero_pos (show 0 < 1/q by linarith)
  have hd := ((pref₁_deriv_zero.mul (Z_deriv hp 0).2).add
    ((pref_deriv 0).mul (Z₁_deriv hp 0).2)).div_const (Z (1/q) 0)
  convert hd using 1
  rw [pref₁_zero, pref_zero, Z₁_zero, moment_identity hq]
  field_simp
  ring

end Curv

open Curv

theorem arcThree_integral {p : ℝ} (hp : 0 < p) (t : ℝ) :
    sectionVol p (arc 3 (t^2)) / sectionVol p (diag 3 2) = model p t := by
  obtain ⟨c, hc⟩ := Z_area hp
  have hzero := (Z_zero_pos hp).ne'
  rw [hc] at hzero
  have hc' : c ≠ 0 := left_ne_zero_of_mul hzero
  have hlevel : (quad (level p 0)).toReal ≠ 0 := right_ne_zero_of_mul hzero
  have hs (u : ℝ) : sectionVol p (arc 3 (u^2)) =
      √2 * radius u * (4 * (quad (level p u)).toReal) := by
    rw [area, four_quadrants, ENNReal.toReal_mul]
    norm_num
  have h0 : sectionVol p (diag 3 2) = √2 * (4 * (quad (level p 0)).toReal) := by
    simpa [radius] using hs 0
  rw [hs, h0, model, hc, hc, show pref t = radius t from rfl]
  field_simp

theorem arcThree_model {q : ℝ} (hq : 0 < q) : arcThree q = model (1/q) :=
  funext (arcThree_integral (by positivity : 0 < 1/q))

theorem arcThree_hasDerivAt {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) (1/2)) (t : ℝ) :
    HasDerivAt (arcThree q) (model₁ (1/q) t) t := by
  rw [arcThree_model hq.1]
  exact model_deriv (q_domain hq) t

theorem arcThree_deriv {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    deriv (arcThree q) = model₁ (1/q) :=
  funext fun t => (arcThree_hasDerivAt hq t).deriv

theorem arcThree_second {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    HasDerivAt (deriv (arcThree q)) ((1-lambdaZero q)/2) 0 := by
  rw [arcThree_deriv hq]
  exact model₁_deriv_zero hq

theorem curvature_proved (q : ℝ) (hq : q ∈ Ico (4/17 : ℝ) (1/2)) :
    ∃ (l : ℝ) (g : ℝ → ℝ), 0 < l ∧
      (Real.log l / (1-2*q) + Real.log 2 = ∑' k, Bounds.eulerTerm q k) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (arcThree q) (g t) t) ∧ g 0 = 0 ∧
      HasDerivAt g ((1-l)/2) 0 :=
by
  have hqr : q ∈ Ioo (0 : ℝ) (1/2) := ⟨by linarith [hq.1], hq.2⟩
  exact ⟨lambdaZero q, model₁ (1/q), lambdaZero_pos hqr, log_lambdaZero hq,
    fun t _ => arcThree_hasDerivAt hqr t, model₁_zero _, model₁_deriv_zero hqr⟩

end Lp
end
