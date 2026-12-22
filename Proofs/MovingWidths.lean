import ShapeBounds
import ShapeJoint

/-! Derivative of the convolution shape along a curve preserving
the product of the first two scales. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Width
variable {p a b M t : ℝ} {m : ℕ} {d : Fin m → ℝ} {F : ℝ → ℝ}

abbrev Sample (m : ℕ) := ℝ × ℝ × (Fin m → ℝ)
def sampleLaw (p a b : ℝ) (d : Fin m → ℝ) : Measure (Sample m) :=
  (law p b).prod ((law p a).prod (bodyLaw p d))

def moving (F : ℝ → ℝ) (a t : ℝ) (x : Sample m) :=
  H F (t/a*x.2.1) (a/t*x.1) (widths Finset.univ x.2.2)

def movingD (F : ℝ → ℝ) (a t : ℝ) (x : Sample m) :=
  (1/a*x.2.1) * partW F (t/a*x.2.1) (a/t*x.1) (widths Finset.univ x.2.2) +
    (-a/t^2*x.1) * partZ F (t/a*x.2.1) (a/t*x.1) (widths Finset.univ x.2.2)

def movingMajor (M a : ℝ) (x : Sample m) :=
  (4/a * (|x.1| + |x.2.1|)) * (2*M*lengths Finset.univ x.2.2)

theorem sample_int (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (hd : ∀ i, 0 < d i) :
    Integrable (fun x : Sample m => (|x.1| + |x.2.1|) * lengths Finset.univ x.2.2)
      (sampleLaw p a b d) := by
  letI := Layers.width_finite hp ha
  letI := Layers.width_finite hp hb
  letI := body_finite hp hd
  have h₁ := (integrable_const (μ := law p a) (1:ℝ)).mul_prod (lengths_int hp hd)
  have h₂ := (law_moment hp ha).mul_prod (lengths_int hp hd)
  apply (((law_moment hp hb).mul_prod h₁).add
    ((integrable_const (μ := law p b) (1:ℝ)).mul_prod h₂)).congr
  filter_upwards with x
  simp [add_mul]

theorem sample_lengths (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (hd : ∀ i, 0 < d i) :
    Integrable (fun x : Sample m => lengths Finset.univ x.2.2) (sampleLaw p a b d) := by
  letI := Layers.width_finite hp ha
  letI := Layers.width_finite hp hb
  letI := body_finite hp hd
  have h₁ := (integrable_const (μ := law p a) (1:ℝ)).mul_prod (lengths_int hp hd)
  apply ((integrable_const (μ := law p b) (1:ℝ)).mul_prod h₁).congr
  filter_upwards with x
  simp

namespace BoundedShape
variable (h : BoundedShape F M)
include h

theorem moving_cont (m : ℕ) (a t : ℝ) : Continuous (moving (m := m) F a t) :=
  h.joint Finset.univ (continuous_snd.comp continuous_snd)
    (continuous_const.mul (continuous_fst.comp continuous_snd)) (continuous_const.mul continuous_fst)

theorem movingD_cont (m : ℕ) (a t : ℝ) : Continuous (movingD (m := m) F a t) := by
  have hw : Continuous (fun x : Sample m => t/a*x.2.1) := by fun_prop
  have hz : Continuous (fun x : Sample m => a/t*x.1) := by fun_prop
  have hy : Continuous (fun x : Sample m => x.2.2) := by fun_prop
  exact ((continuous_const.mul (continuous_fst.comp continuous_snd)).mul
    (h.jointW Finset.univ hy hw hz)).add
    ((continuous_const.mul continuous_fst).mul (h.jointZ Finset.univ hy hw hz))

theorem moving_deriv (a : ℝ) (ht : 0 < t) (x : Sample m) :
    HasDerivAt (fun u => moving F a u x) (movingD F a t x) t := by
  have hw := ((hasDerivAt_id' t).div_const a).mul_const x.2.1
  have hz : HasDerivAt (fun u => a/u*x.1) (-a/t^2*x.1) t := by
    convert (((hasDerivAt_const t a).div (hasDerivAt_id' t) ht.ne').mul_const x.1) using 1
    ring
  convert h.varies (widths Finset.univ x.2.2) hw hz using 1
  simp only [movingD, h.formulaW, h.formulaZ]
  ring

theorem moving_bound (ha : 0 < a) (ht : a/2 < t) (x : Sample m) :
    ‖movingD F a t x‖ ≤ movingMajor M a x := by
  have ht₀ := (half_pos ha).trans ht
  unfold movingD movingMajor
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul (-a/t^2 * x.1)]
  have he : ‖1/a*x.2.1‖ + ‖-a/t^2*x.1‖ ≤ 4/a * (|x.1| + |x.2.1|) := by
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/a),
      Real.norm_eq_abs (-a/t^2),neg_div, abs_neg, abs_of_pos (by positivity : 0 < a/t^2),
      Real.norm_eq_abs x.1, Real.norm_eq_abs x.2.1,mul_add,add_comm]
    have h₁ : a/t^2 ≤ 4/a := by
      rw [div_le_div_iff₀ (by positivity) ha]
      nlinarith [sq_nonneg (2*t-a)]
    exact add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) ha.le)
        (abs_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he
    (mul_nonneg (mul_nonneg two_pos.le h.nonneg) (lengths_nonneg _ _)))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.boundW _ _ _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (h.boundZ _ _ _ _) (norm_nonneg _))

theorem moving_int (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (hd : ∀ i, 0 < d i) (t : ℝ) :
    Integrable (moving F a t) (sampleLaw p a b d) := by
  apply ((sample_lengths hp ha hb hd).const_mul (2*M)).mono' (h.moving_cont _ _ _).aestronglyMeasurable
  exact Eventually.of_forall fun x => h.eval_bound _ _ _ _

theorem path_deriv (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (hd : ∀ i, 0 < d i) :
    Integrable (movingD F a a) (sampleLaw p a b d) ∧
    HasDerivAt (fun t => ∫ x, moving F a t x ∂sampleLaw p a b d)
      (∫ x, movingD F a a x ∂sampleLaw p a b d) a := by
  have hn (t : ℝ) (ht : t ∈ Metric.ball a (a/2)) : a/2 < t := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at ht
    linarith
  have hi : Integrable (movingMajor M a) (sampleLaw p a b d) := by
    refine ((sample_int hp ha hb hd).const_mul (4/a*(2*M))).congr ?_
    filter_upwards with x
    unfold movingMajor
    ring
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := moving F a) (F' := movingD F a) (x₀ := a) (half_pos ha)
    (Eventually.of_forall fun u => (h.moving_cont _ _ _).aestronglyMeasurable)
    (h.moving_int hp ha hb hd a) (h.movingD_cont _ _ _).aestronglyMeasurable
    (Eventually.of_forall fun x u hu => h.moving_bound ha (hn u hu) x) hi
    (Eventually.of_forall fun x u hu => h.moving_deriv a ((half_pos ha).trans (hn u hu)) x)

end BoundedShape

end Lp.Width
end
