import MovingWidths
import WidthChange

/-! A smooth fixed-product ray expressed with true scale-dependent
width laws. Scale both widths to differentiate on a fixed measure. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Width
variable {p a b M t r : ℝ} {m : ℕ} {d : Fin m → ℝ} {F : ℝ → ℝ}

def smoothRay (p r : ℝ) (d : Fin m → ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  (∫ z, ∫ w, ∫ y, H F w z (widths Finset.univ y)
    ∂bodyLaw p d ∂law p x ∂law p (r/x)) / Real.pi

def averageMotion (p : ℝ) (d : Fin m → ℝ) (F : ℝ → ℝ) (w z : ℝ) :=
  ∫ y, motion F w z (widths Finset.univ y) ∂bodyLaw p d

theorem sample_fubini (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (hd : ∀ i, 0 < d i)
    {G : Sample m → ℝ} (hi : Integrable G (sampleLaw p a b d)) :
    (∫ x, G x ∂sampleLaw p a b d) =
      ∫ z, ∫ w, ∫ y, G (z,w,y) ∂bodyLaw p d ∂law p a ∂law p b := by
  letI := Layers.width_finite hp ha
  letI := Layers.width_finite hp hb
  letI := body_finite hp hd
  unfold sampleLaw at *
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with z hz
  exact integral_prod _ hz

theorem scale_pair (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (G : ℝ → ℝ → ℝ) :
    (∫ z, ∫ w, G w z ∂law p (a*(t/a)) ∂law p (b*(a/t))) =
      ∫ z, ∫ w, G (t/a*w) (a/t*z) ∂law p a ∂law p b := by
  rw [law_scale hp hb (div_pos ha ht)]
  simp_rw [law_scale hp ha (div_pos ht ha)]
  rw [integral_const_mul]
  field_simp

namespace BoundedShape
variable (h : BoundedShape F M)
include h

theorem scale_motion (hp : 2 < p) (ha : 0 < a) (hr : 0 < r) (hd : ∀ i, 0 < d i) (ht : 0 < t) :
    smoothRay p r d F t =
      (∫ x, moving F a t x ∂sampleLaw p a (r/a) d) / Real.pi := by
  have hb := div_pos hr ha
  rw [sample_fubini hp ha hb hd (h.moving_int hp ha hb hd t)]
  have he := scale_pair hp ha hb ht
    (fun w z => ∫ y, H F w z (widths Finset.univ y) ∂bodyLaw p d)
  rw [show a*(t/a)=t by field_simp, show r/a*(a/t)=r/t by field_simp] at he
  exact congrArg (fun x => x / Real.pi) he

theorem ray_deriv (hp : 2 < p) (ha : 0 < a) (hr : 0 < r) (hd : ∀ i, 0 < d i) :
    HasDerivAt (smoothRay p r d F)
      ((∫ x, movingD F a a x ∂sampleLaw p a (r/a) d)/Real.pi) a := by
  have h₀ := (h.path_deriv hp ha (div_pos hr ha) hd).2
  apply (h₀.div_const Real.pi).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ha] with t ht
  exact h.scale_motion hp ha hr hd ht

theorem ray_identity (hp : 2 < p) (ha : 0 < a) (hr : 0 < r) (hd : ∀ i, 0 < d i) :
    -(Real.pi*a) * deriv (smoothRay p r d F) a =
      ∫ z, ∫ w, averageMotion p d F w z ∂law p a ∂law p (r/a) := by
  have hb := div_pos hr ha
  have hi := (h.path_deriv hp ha hb hd).1
  have he (x : Sample m) : -a * movingD F a a x =
      motion F x.2.1 x.1 (widths Finset.univ x.2.2) := by
    simp only [movingD,motion,div_self ha.ne',one_mul]
    field_simp
    ring
  rw [(h.ray_deriv hp ha hr hd).deriv, show ∀ u, -(Real.pi*a)*(u/Real.pi) = -a*u from
    fun u => by have := Real.pi_pos; field_simp, ← integral_const_mul,
      sample_fubini hp ha hb hd (hi.const_mul (-a))]
  simp_rw [he]
  rfl

theorem average_swap (p : ℝ) (d : Fin m → ℝ) (w z : ℝ) :
    averageMotion p d F z w = -averageMotion p d F w z := by
  unfold averageMotion
  simp_rw [h.motion_swap w z,integral_neg]

theorem average_bound (hp : 2 < p) (hd : ∀ i, 0 < d i) (w z : ℝ) :
    ‖averageMotion p d F w z‖ ≤
      (|z|+|w|) * (2*M*(∫ y, lengths Finset.univ y ∂bodyLaw p d)) := by
  unfold averageMotion
  rw [← integral_const_mul, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (((lengths_int hp hd).const_mul (2*M)).const_mul _)
    (Eventually.of_forall fun y => h.bound_motion _ _ w z)

theorem average_int (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (hd : ∀ i, 0 < d i) :
    Integrable (fun u : ℝ × ℝ => averageMotion p d F u.2 u.1) ((law p b).prod (law p a)) := by
  letI := Layers.width_finite hp ha
  letI := Layers.width_finite hp hb
  letI := body_finite hp hd
  have hm : Measurable (fun u : ℝ × ℝ => averageMotion p d F u.2 u.1) := by
    have ht : Continuous (fun u : (ℝ × ℝ) × (Fin m → ℝ) =>
        motion F u.1.2 u.1.1 (widths Finset.univ u.2)) :=
      h.joint_motion _ continuous_snd (continuous_snd.comp continuous_fst)
        (continuous_fst.comp continuous_fst)
    exact (ht.stronglyMeasurable.integral_prod_right' (ν := bodyLaw p d)).measurable
  have hi : Integrable (fun u : ℝ × ℝ => |u.1|+|u.2|) ((law p b).prod (law p a)) := by
    apply (((law_moment hp hb).mul_prod (integrable_const (μ := law p a) (1:ℝ))).add
      ((integrable_const (μ := law p b) (1:ℝ)).mul_prod (law_moment hp ha))).congr
    filter_upwards with x
    simp
  exact (hi.mul_const _).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun u => h.average_bound hp hd u.2 u.1)

end BoundedShape

end Lp.Width
end
