import WidthLaw

/-!
## The pair kernel for an arbitrary independent remainder

Write ν for the law of the remaining weighted coordinates. The kernel is
the product of the two negative derivatives integrated over the line
and over the remainder. Neither symmetry nor smoothness of ν is needed.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Lp.Layers
variable {p a b : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]

def offset (ν : Measure ℝ) (g : ℝ → ℝ) (x : ℝ) := ∫ s, g (x+s) ∂ν
def F (p : ℝ) (ν : Measure ℝ) (a b : ℝ) :=
  ∫ x, f p a x * offset ν (f p b) x
def K (p : ℝ) (ν : Measure ℝ) (a b : ℝ) :=
  ∫ x, d p a x * offset ν (d p b) x

variable {g h : ℝ → ℝ} {A B : ℝ}

theorem offset_bound (hb : ∀ x, ‖g x‖ ≤ B) (x : ℝ) : ‖offset ν g x‖ ≤ B := by
  refine (norm_integral_le_of_norm_le (integrable_const B)
    (Eventually.of_forall (fun s => hb (x+s)))).trans_eq ?_
  simp

theorem offset_cont (hg : Continuous g) (hb : ∀ x, ‖g x‖ ≤ B) :
    Continuous (offset ν g) := by
  unfold offset
  exact continuous_of_dominated (fun x =>
    (hg.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun y => hb (x+y)) (integrable_const B)
    (Eventually.of_forall fun y => hg.comp (continuous_id.add continuous_const))

theorem line_int (hg : Integrable g) (hgm : Measurable g) (hm : Measurable h) (hb : ∀ x, ‖h x‖ ≤ B) :
    Integrable (fun z : ℝ × ℝ => g z.1 * h (z.1+z.2)) (volume.prod ν) := by
  have ht : AEStronglyMeasurable (fun z : ℝ × ℝ => g z.1) (volume.prod ν) :=
    (hgm.comp measurable_fst).aestronglyMeasurable
  apply (hg.norm.mul_prod (integrable_const B)).mono'
    (ht.mul ((hm.comp (show Measurable (fun z : ℝ × ℝ => z.1+z.2) by
      fun_prop)).aestronglyMeasurable))
  refine Eventually.of_forall fun z => ?_
  change ‖g z.1 * h (z.1+z.2)‖ ≤ ‖g z.1‖ * B
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

theorem line_swap (hg : Integrable g) (hh : Integrable h)
    (hgm : Measurable g) (hhm : Measurable h)
    (ha : ∀ x, ‖g x‖ ≤ A) (hb : ∀ x, ‖h x‖ ≤ B)
    (he : ∀ x y, g (-(x+y)) * h (-x) = h x * g (x+y)) :
    (∫ x, g x * offset ν h x) = ∫ x, h x * offset ν g x := by
  have h₁ := line_int ν hg hgm hhm hb
  have h₂ := line_int ν hh hhm hgm ha
  unfold offset
  simp_rw [← integral_const_mul]
  rw [← integral_prod _ h₁, ← integral_prod _ h₂, integral_prod_symm _ h₁,
    integral_prod_symm _ h₂]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_sub_left_eq_self (fun x => g x * h (x+y)) volume (-y)]
  apply integral_congr_ae
  filter_upwards with x
  rw [show -y-x = -(x+y) by ring, show -(x+y)+y = -x by ring]
  exact he x y

theorem d_norm (hp : 2 < p) (a x : ℝ) : ‖d p a x‖ ≤ c p / a^2 * p :=
  (Real.norm_eq_abs _).trans_le (d_bound hp a x)

theorem f_norm (hp : 2 < p) (ha : 0 < a) (x : ℝ) : ‖f p a x‖ ≤ c p / a := by
  rw [Real.norm_of_nonneg (f_pos hp ha x).le]
  exact f_le hp ha x

theorem F_swap (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) : F p ν a b = F p ν b a :=
  line_swap ν (f_int hp ha) (f_int hp hb) (f_cont hp _).measurable (f_cont hp _).measurable
    (f_norm hp ha) (f_norm hp hb) (by intro x y; rw [f_even, f_even, mul_comm])

theorem K_swap (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) : K p ν a b = K p ν b a :=
  line_swap ν (d_int hp ha) (d_int hp hb) (d_cont hp _).measurable (d_cont hp _).measurable
    (d_norm hp _) (d_norm hp _) (by intro x y; rw [d_odd, d_odd, neg_mul_neg, mul_comm])

theorem K_mixed (hp : 2 < p) (ha : 0 < a) (b : ℝ) :
    Integrable (fun v => K p ν (a*v) b) (mix p) ∧
    (∫ v, K p ν (a*v) b ∂mix p) =
      coeff p / a^2 * ∫ y, y * f p a y * offset ν (d p b) y := by
  have hc := c_pos hp
  have hp₀ : 0 < p := by linarith
  exact mix_bounded hp ha (offset_cont ν (d_cont hp b) (d_norm hp b)).measurable
    (by positivity : 0 ≤ c p / b^2 * p) (offset_bound ν (d_norm hp b))

omit [IsProbabilityMeasure ν] in
theorem F_rescale (ha : 0 < a) (p b : ℝ) :
    F p ν a b = ∫ x, f p 1 x * offset ν (f p b) (a*x) := by
  have he (x : ℝ) : f p 1 x * offset ν (f p b) (a*x) =
      a * (f p a (a*x) * offset ν (f p b) (a*x)) := by
    rw [f, f, div_one, div_one, mul_div_cancel_left₀ _ ha.ne']
    field_simp
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left
      (fun x => f p a x * offset ν (f p b) x) a, abs_of_pos (inv_pos.mpr ha),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  rfl

theorem offset_deriv (hp : 2 < p) (hb : 0 < b) (x : ℝ) :
    HasDerivAt (offset ν (f p b)) (-offset ν (d p b) x) x := by
  let H := fun x s => f p b (x+s)
  let H' := fun x s => -d p b (x+s)
  have hm (x : ℝ) : AEStronglyMeasurable (H x) ν :=
    ((f_cont hp b).comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have hi : Integrable (H x) ν := (integrable_const (c p / b)).mono' (hm x)
    (Eventually.of_forall (fun y => f_norm hp hb (x+y)))
  have hh : AEStronglyMeasurable (H' x) ν :=
    ((d_cont hp b).comp (continuous_const.add continuous_id)).neg.aestronglyMeasurable
  unfold offset
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := H) (F' := H')
    (show (0:ℝ) < 1 by norm_num) (Eventually.of_forall hm) hi hh ?_
    (integrable_const (c p / b^2 * p)) ?_).2
  · exact Eventually.of_forall fun y r _ => by unfold H'; rw [norm_neg]; exact d_norm hp _ _
  · refine Eventually.of_forall fun y r _ => ?_
    simpa only [H, H', Function.comp_def, mul_one] using
      (f_deriv hp b (r+y)).comp r ((hasDerivAt_id' r).add_const y)

def partialF (p : ℝ) (ν : Measure ℝ) (a b : ℝ) :=
  ∫ x, -(x * f p 1 x * offset ν (d p b) (a*x))

theorem partial_deriv (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun u => F p ν u b) (partialF p ν a b) a := by
  let G := fun r x => f p 1 x * offset ν (f p b) (r*x)
  let H := fun r x => -(x * f p 1 x * offset ν (d p b) (r*x))
  have hc := offset_cont ν (f_cont hp b) (f_norm hp hb)
  have hd := offset_cont ν (d_cont hp b) (d_norm hp b)
  have hm (r : ℝ) : AEStronglyMeasurable (G r) volume :=
    ((f_cont hp 1).mul (hc.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hg : Integrable (G a) := by
    apply ((f_one_int hp).norm.mul_const (c p / b)).mono' (hm a)
    exact Eventually.of_forall fun x => by
      unfold G
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (offset_bound ν (f_norm hp hb) _) (norm_nonneg _)
  have hh : AEStronglyMeasurable (H a) volume :=
    ((continuous_id.mul (f_cont hp 1)).mul (hd.comp
      (continuous_const.mul continuous_id))).neg.aestronglyMeasurable
  have hbound : ∀ᵐ x : ℝ, ∀ r ∈ Metric.ball a 1,
      ‖H r x‖ ≤ |x| * f p 1 x * (c p / b^2 * p) := by
    refine Eventually.of_forall fun x r _ => ?_
    unfold H
    rw [norm_neg, norm_mul, norm_mul, Real.norm_eq_abs x,
      Real.norm_of_nonneg (f_pos hp one_pos x).le]
    exact mul_le_mul_of_nonneg_left (offset_bound ν (d_norm hp b) _)
      (mul_nonneg (abs_nonneg _) (f_pos hp one_pos x).le)
  have hderiv : ∀ᵐ x : ℝ, ∀ r ∈ Metric.ball a 1, HasDerivAt (fun t => G t x) (H r x) r := by
    refine Eventually.of_forall fun x r _ => ?_
    convert ((offset_deriv ν hp hb (r*x)).comp r
      ((hasDerivAt_id' r).mul_const x)).const_mul (f p 1 x) using 1
    unfold H
    ring
  have hi := (first_int hp one_pos).mul_const (c p / b^2 * p)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := H)
    (show (0:ℝ) < 1 by norm_num) (Eventually.of_forall hm) hg hh hbound hi hderiv
  apply h.2.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ha] with r hr
  exact F_rescale ν hr p b

theorem partial_mixed (hp : 2 < p) (ha : 0 < a) (b : ℝ) :
    partialF p ν a b = -(a / coeff p * ∫ v, K p ν (a*v) b ∂mix p) := by
  have he (x : ℝ) : x * f p 1 x * offset ν (d p b) (a*x) =
      (a*x) * f p a (a*x) * offset ν (d p b) (a*x) := by
    rw [f, f, div_one, div_one, mul_div_cancel_left₀ _ ha.ne']
    field_simp
  have hc := coeff_pos hp
  unfold partialF
  rw [integral_neg]
  simp_rw [he]
  rw [Measure.integral_comp_mul_left
      (fun x => x * f p a x * offset ν (d p b) x) a, abs_of_pos (inv_pos.mpr ha),
    smul_eq_mul, (K_mixed ν hp ha b).2]
  field_simp

end Lp.Layers
end
#print axioms Lp.Layers.partial_deriv
#print axioms Lp.Layers.partial_mixed
