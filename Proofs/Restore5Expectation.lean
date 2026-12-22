import Restore5Curvature

/-! Section 6.2, expectation method. The second variation is evaluated
with the original h and its bounded second derivative. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap.Manuscript
open Curv
variable {p q t : ℝ}

def avgDD (p t z : ℝ) := wt p 1 2 z * deriv (deriv (h p)) (t*z)

theorem avg_second (hp : 2 < p) (t : ℝ) :
    HasDerivAt (avg₁ p) (∫ z, avgDD p t z ∂posVol) t := by
  have hm : Measurable (deriv (deriv (h p))) := measurable_deriv _
  have hw := wt_int (by linarith : 0 < p) one_pos (by norm_num : (-1:ℝ) < 2)
  have he := hw.norm.mul_const ((∫ y, ‖e p y‖)*(5*p^2))
  have hD : AEStronglyMeasurable (avgDD p t) posVol := by
    apply Measurable.aestronglyMeasurable
    unfold avgDD wt
    fun_prop
  have h₁ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := avgD p) (F' := avgDD p)
    (show (0:ℝ) < 1 by norm_num)
    (Eventually.of_forall fun r => (avg_deriv hp r).1.aestronglyMeasurable)
    (avg_deriv hp t).1 hD
    (Eventually.of_forall fun z r _ => by
      rw [avgDD,norm_mul]
      exact mul_le_mul_of_nonneg_left (h_second hp (r*z)).2 (norm_nonneg _)) he
    (Eventually.of_forall fun z r _ => by
      convert (((h_second hp (r*z)).1.differentiableAt.hasDerivAt.comp r
        ((hasDerivAt_id' r).mul_const z)).const_mul (z*exp (-z^p))) using 1
      simp only [avgDD,wt,Real.rpow_two,neg_mul,one_mul]
      ring)
  exact h₁.2

theorem avg_second_zero (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (avg₁ (1/q)) (J (1/q)*(sigma q)^2*deriv (deriv (h (1/q))) 0) 0 := by
  have hp := q_domain hq
  apply (avg_second hp 0).congr_deriv
  have hq₀ := hq.1
  have hΓ := Gamma_pos_of_pos hq₀
  have hΓ' := Gamma_pos_of_pos (show 0 < 3*q by positivity)
  simp only [avgDD,zero_mul]
  rw [integral_mul_const,wt_integral (by linarith : 0 < 1/q) one_pos (by norm_num : (-1:ℝ)<2),
    J,sigma,Real.sq_sqrt (by positivity),one_div_one_div,Real.one_rpow,
    show (2+1)/(1/q) = 3*q by field_simp; ring,show 1+q=q+1 by ring,Gamma_add_one hq₀.ne']
  field_simp

def F₁ (p t : ℝ) := (pref₁ t * avg p t + pref t * avg₁ p t)/(J p * h p 0)

theorem F_derivative (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    HasDerivAt (arcThree q) (F₁ (1/q) t) t := by
  have hp := q_domain hq
  have he : arcThree q = Arc.normalized (fun s => sectionVol (1/q) (arc 3 s)) := by
    funext x
    simp only [Arc.normalized,arcThree,arc_zero]
  rw [he,normalized_avg hp]
  exact ((pref_deriv t).mul (avg_deriv hp t).2).div_const _

theorem F₁_zero (hp : 2 < p) : F₁ p 0 = 0 := by
  simp [F₁,pref₁_zero,avg₁,avgD,h_first_zero hp]

theorem F_second_integral (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (F₁ (1/q)) ((1 + 2*(sigma q)^2 * deriv (deriv (h (1/q))) 0 / h (1/q) 0)/2) 0 := by
  have hp := q_domain hq
  have hp₀ : 0 < 1/q := by linarith
  have hj : 0 < J (1/q) := Real.Gamma_pos_of_pos (by positivity)
  have hh := h_zero_pos hp₀
  have hd := ((pref₁_deriv_zero.mul (avg_deriv hp 0).2).add
    ((pref_deriv 0).mul (avg_second_zero hq))).div_const (J (1/q) * h (1/q) 0)
  convert hd using 1
  rw [pref₁_zero, pref_zero,avg_zero hp]
  field_simp
  ring

theorem arcThree_second_h (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (deriv (arcThree q))
      ((1+2*(sigma q)^2 * deriv (deriv (h (1/q))) 0 / h (1/q) 0)/2) 0 := by
  rw [show deriv (arcThree q) = F₁ (1/q) from funext fun t => (F_derivative hq t).deriv]
  exact F_second_integral hq

theorem arcThree_second (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (deriv (arcThree q)) ((1-lambdaZero q)/2) 0 := by
  simpa only [lambda_h hq,sub_eq_add_neg] using arcThree_second_h hq

theorem wtwo_curvature (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (arcThree q) 0 0 ∧
    2*deriv (deriv (arcThree q)) 0 =
      1 + 2*(sigma q)^2 * deriv (deriv (h (1/q))) 0 / h (1/q) 0 ∧
    2*deriv (deriv (arcThree q)) 0 = 1-lambdaZero q ∧
    lambdaZero q = 2*(sigma q)^2 * (∫ y, (deriv (Layers.f (1/q) 1) y)^2) /
      ∫ y, (Layers.f (1/q) 1 y)^2 := by
  refine ⟨?_,?_,?_,lambda_density hq⟩
  · simpa only [F₁_zero (q_domain hq)] using F_derivative hq 0
  · rw [(arcThree_second_h hq).deriv]
    ring
  rw [(arcThree_second hq).deriv]
  ring

theorem curvature_proved (q : ℝ) (hq : q ∈ Ico (4/17 : ℝ) (1/2)) :
    ∃ (l : ℝ) (g : ℝ → ℝ), 0 < l ∧
      (Real.log l / (1-2*q) + Real.log 2 = ∑' k, Bounds.eulerTerm q k) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (arcThree q) (g t) t) ∧ g 0 = 0 ∧
      HasDerivAt g ((1-l)/2) 0 :=
by
  have hqr : q ∈ Ioo (0 : ℝ) (1/2) := ⟨by linarith [hq.1], hq.2⟩
  obtain ⟨hf,_,hs,_⟩ := wtwo_curvature hqr
  refine ⟨lambdaZero q, deriv (arcThree q), lambdaZero_pos hqr, log_lambdaZero hq,
    fun t _ => (F_derivative hqr t).differentiableAt.hasDerivAt, hf.deriv, ?_⟩
  apply (arcThree_second hqr).differentiableAt.hasDerivAt.congr_deriv
  linarith only [hs]

end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.arcThree_second
#print axioms Lp.Overlap.Manuscript.curvature_proved
