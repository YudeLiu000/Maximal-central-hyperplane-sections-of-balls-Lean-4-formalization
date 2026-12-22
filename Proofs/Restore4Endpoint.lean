import ChordOrigin

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier.ClosedLayer
open Lp.FourierTail

variable {q s t y : ℝ}


variable {u v : ℝ}

/-- The scaled norm N in §4.1, using the continuous value at y = 0. -/
def closedLens (q y u : ℝ) := if y = 0 then √(2*u) else lens q y u
def N (q y u : ℝ) := closedLens q y u / √2
def Λ (q t : ℝ) := invLobe q t / 2
def φ (q t : ℝ) := phiLobe q t / √2

theorem N_zero (q u : ℝ) : N q 0 u = √u := by
  rw [N,closedLens,if_pos rfl,sqrt_mul zero_le_two,mul_div_cancel_left₀ _ (by positivity)]

theorem N_positive (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (u : ℝ) :
    N q y u = √(Λ q (y*u)/y) := by
  rw [N,closedLens,if_neg hy.ne',lens,← sqrt_div (div_nonneg (invLobe_range hq _).1 hy.le)]
  congr 1
  unfold Λ
  ring

theorem closed_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) (hu : 0 < u) :
    0 < closedLens q y u := by
  rcases hy.eq_or_lt with h|h
  · rw [← h,closedLens,if_pos rfl]; positivity
  rw [closedLens,if_neg h.ne']
  exact lens_pos hq h hu

theorem closed_norm (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) (hu : 0 < u) :
    (∫ t in Ioo (0:ℝ) u, (phiLobe q (y*t))^2) = (closedLens q y u)^2 := by
  rcases hy.eq_or_lt with h|h
  · subst y
    simp only [zero_mul,phi_sq hq,speed_zero hq]
    rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioo,
      sub_zero,ENNReal.toReal_ofReal hu.le,closedLens,if_pos rfl,sq_sqrt (by positivity)]
    ring
  rw [closedLens,if_neg h.ne']
  exact lens_norm hq h hu

theorem N_norm (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) (hu : 0 < u) :
    (∫ t in Ioo (0:ℝ) u, (φ q (y*t))^2) = (N q y u)^2 := by
  simp only [φ,N,div_pow,integral_div,closed_norm hq hy hu]

theorem closed_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) :
    IntegrableOn (fun u => exp (-u)*closedLens q y u) (Ioi 0) := by
  rcases hy.eq_or_lt with h|h
  · subst y
    simpa only [closedLens,if_pos rfl] using normZero_int.1
  simpa only [closedLens,if_neg h.ne'] using lens_int hq h

theorem closed_layer (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) :
    √2*comparisonExt q y = ∫ u in Ioi (0:ℝ), exp (-u)*closedLens q y u := by
  rcases hy.eq_or_lt with h|h
  · subst y
    simpa only [closedLens,if_true,comparisonExt_zero] using normZero_int.2.symm
  simp only [closedLens,if_neg h.ne',comparisonExt_pos q h,comparison_layer hq h]

theorem N_layer (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) :
    comparisonExt q y = ∫ u in Ioi (0:ℝ), exp (-u)*N q y u := by
  simp_rw [N,← mul_div_assoc,integral_div,← closed_layer hq hy,mul_div_cancel_left₀ _ (by positivity : √(2:ℝ) ≠ 0)]

theorem closed_cross (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) (hv : 0 ≤ v) (hu : 0 < u) :
    (∫ t in Ioo (0:ℝ) u, phiLobe q (y*t)*phiLobe q (v*t)) ≤ closedLens q y u*closedLens q v u := by
  have h₁ := closed_pos hq hy hu
  have h₂ := closed_pos hq hv hu
  have hi := (phi_square_int hq y u).integrable.const_mul ((closedLens q v u)^2)
  have hj := (phi_square_int hq v u).integrable.const_mul ((closedLens q y u)^2)
  have hk := (phi_cross_int hq y v u).integrable.const_mul (2*closedLens q y u*closedLens q v u)
  have he := integral_mono hk (hi.add hj) (fun t => by
    simp only [Pi.add_apply]
    linarith only [sq_nonneg (closedLens q v u*phiLobe q (y*t)-closedLens q y u*phiLobe q (v*t))])
  simp only [Pi.add_apply] at he
  rw [integral_add hi hj,integral_const_mul, integral_const_mul,integral_const_mul,
    closed_norm hq hy hu,closed_norm hq hv hu] at he
  apply le_of_mul_le_mul_left _ (mul_pos h₁ h₂)
  linarith only [he]

def inner (q v y u : ℝ) :=
  (∫ r in Ioo (0:ℝ) u, phiLobe q (y*r)*phiLobe q (v*r))*(exp (-u)/closedLens q v u)

def supportI (q v y : ℝ) := (∫ u in Ioi (0:ℝ), inner q v y u)/√2

theorem inner_bounds (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) (hv : 0 ≤ v) (hu : 0 < u) :
    0 ≤ inner q v y u ∧ inner q v y u ≤ exp (-u)*closedLens q y u := by
  have hl := closed_pos hq hv hu
  unfold inner
  refine ⟨mul_nonneg (integral_nonneg fun _ => (mul_pos (phiLobe_pos hq _)
    (phiLobe_pos hq _)).le) (by positivity),?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right (closed_cross hq hy hv hu)
    (div_pos (exp_pos _) hl).le)
  exact le_of_eq (by field_simp)

theorem inner_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) (hv : 0 ≤ v) :
    IntegrableOn (inner q v y) (Ioi 0) := by
  have hm : Measurable (fun u : ℝ =>
      ∫ r in Ioo (0:ℝ) u, phiLobe q (y*r)*phiLobe q (v*r)) := by
    have hp := phiLobe_cont hq
    let f := fun u r : ℝ => (Iio u).indicator
      (fun r => phiLobe q (y*r)*phiLobe q (v*r)) r
    have ha : Measurable (Function.uncurry f) := by
      change Measurable ({p : ℝ × ℝ | p.2 < p.1}.indicator
        (fun p => phiLobe q (y*p.2)*phiLobe q (v*p.2)))
      exact Measurable.indicator (by fun_prop) (measurableSet_lt measurable_snd measurable_fst)
    have he := (ha.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))).measurable
    simpa only [f,Function.uncurry,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio] using he
  have hl : Continuous (closedLens q v) := by
    unfold closedLens
    by_cases h : v = 0
    · simp only [if_pos h];fun_prop
    simp only [if_neg h]
    exact lens_cont hq _
  refine (closed_int hq hy).integrable.mono' (hm.mul ((measurable_id.neg.exp).div hl.measurable)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have h := inner_bounds hq hy hv (show 0 < u from hu)
  exact (Real.norm_of_nonneg h.1).trans_le h.2

theorem support_le (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 ≤ y) (hv : 0 ≤ v) :
    supportI q v y ≤ comparisonExt q y := by
  rw [supportI, div_le_iff₀ (by positivity : 0 < √(2:ℝ)),mul_comm (comparisonExt q y),
    closed_layer hq hy]
  exact setIntegral_mono_on (inner_int hq hy hv) (closed_int hq hy) measurableSet_Ioi
    fun u hu => (inner_bounds hq hy hv (show 0 < u from hu)).2

theorem support_exact (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 ≤ v) :
    supportI q v v = comparisonExt q v := by
  rw [supportI, div_eq_iff (by positivity : √(2:ℝ) ≠ 0),mul_comm (comparisonExt q v),
    closed_layer hq hv]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hl := closed_pos hq hv (show 0 < u from hu)
  unfold inner
  simp_rw [← sq,closed_norm hq hv (show 0 < u from hu)]
  field_simp

theorem support_eq (hq : q ∈ Ioo (0:ℝ) (1/2)) (_hy : 0 ≤ y) (hv : 0 ≤ v) :
    supportI q v y =
      ∫ u in Ioi (0:ℝ), exp (-u)/N q v u *
        ∫ r in Ioo (0:ℝ) u, φ q (y*r) * φ q (v*r) := by
  rw [supportI, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have h := closed_pos hq hv (show 0 < u from hu)
  simp_rw [inner,N,φ,div_mul_div_comm,integral_div]
  have hs : 0 < √(2:ℝ) := by positivity
  field_simp
  simp_rw [mul_comm _ v]

theorem support_agrees (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) (hv : 0 < v) :
    supportI q v y = minor q v y/√2 := by
  rw [supportI,minor_repr hq hy hv]
  simp_rw [cone_inner,inner,closedLens,if_neg hv.ne']

end Lp.Arc.Fourier.ClosedLayer
end
#print axioms Lp.Arc.Fourier.ClosedLayer.support_exact
#print axioms Lp.Arc.Fourier.ClosedLayer.support_le
#print axioms Lp.Arc.Fourier.ClosedLayer.support_eq
