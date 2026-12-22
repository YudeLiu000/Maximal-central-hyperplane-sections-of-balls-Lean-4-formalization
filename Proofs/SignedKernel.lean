import OffsetBoxes

/-! Direct identification of the model with the physical spatial
derivatives. The shifted profile P represents the remaining coordinates. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
open Width
variable {p a b M B r : ℝ} {m : ℕ} {d₀ : Fin m → ℝ} {F : ℝ → ℝ}

def signed (p a : ℝ) (P : ℝ → ℝ) (z : ℝ) := ∫ w, d p a w * P (z-w)
def inserted (p : ℝ) (ν : Measure ℝ) (F : ℝ → ℝ) (a b : ℝ) :=
  ∫ z, d p b z * signed p a (offset ν F) z

theorem half_line (hp : 2 < p) (ha : 0 < a) {G : ℝ → ℝ}
    (hm : Measurable G) (hb : ∀ x, ‖G x‖ ≤ B) :
    (∫ x, d p a x * G x) = ∫ w, G w - G (-w) ∂law p a := by
  let f (x : ℝ) := d p a x * G x
  have hi : Integrable f := by
    apply ((d_int hp ha).norm.mul_const B).mono'
      (((d_cont hp a).measurable.mul hm).aestronglyMeasurable)
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
  have hneg : (∫ x in Iic (0:ℝ), f x) = ∫ w in Ioi (0:ℝ), f (-w) := by
    rw [integral_comp_neg_Ioi,neg_zero]
  change (∫ x, f x) = _
  rw [← integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) hi,compl_Ioi,hneg,
    ← integral_add hi.integrableOn hi.comp_neg.integrableOn,width_integral hp ha]
  apply integral_congr_ae
  filter_upwards with w
  unfold f
  rw [d_odd]
  ring

theorem signed_cont (hp : 2 < p) (ha : 0 < a)
    (hF : Continuous F) (hb : ∀ x, ‖F x‖ ≤ B) :
    Continuous (signed p a F) := by
  apply continuous_of_dominated (bound := fun w => ‖d p a w‖*B)
  · intro z
    exact ((d_cont hp a).mul (hF.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro z
    filter_upwards with w
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  · exact (d_int hp ha).norm.mul_const _
  filter_upwards with w
  exact continuous_const.mul (hF.comp (continuous_id.sub continuous_const))

theorem signed_bound (hp : 2 < p) (ha : 0 < a)
    (hb : ∀ x, ‖F x‖ ≤ B) (z : ℝ) :
    ‖signed p a F z‖ ≤ ∫ w, ‖d p a w‖*B := by
  exact norm_integral_le_of_norm_le ((d_int hp ha).norm.mul_const _)
    (Eventually.of_forall fun w => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))

theorem signed_odd (p a : ℝ) (he : ∀ x, F (-x) = F x) (x : ℝ) :
    signed p a F (-x) = -signed p a F x := by
  unfold signed
  rw [← integral_neg_eq_self,← integral_neg]
  apply integral_congr_ae
  filter_upwards with w
  rw [d_odd,show -x- -w = -(x-w) by ring,he,neg_mul]

theorem offset_even (hp : 2 < p) (d₀ : Fin m → ℝ) (hF : Continuous F)
    (he : ∀ x, F (-x) = F x) (x : ℝ) :
    offset (remainder p d₀) F (-x) = offset (remainder p d₀) F x := by
  rw [offset_remainder hp _ _ hF.measurable,offset_remainder hp _ _ hF.measurable,
    ← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with y
  have ht : tensor p (-y) = tensor p y := by simp [tensor,f_even]
  have h : dot d₀ (-y) = -dot d₀ y := by simp [dot,Finset.sum_neg_distrib]
  rw [ht,h,← neg_add,he]

theorem signed_boxes (hp : 2 < p) (ha : 0 < a) (hd : ∀ i, 0 < d₀ i)
    (h : BoundedShape F M) (z : ℝ) :
    signed p a (offset (remainder p d₀) F) z =
      ∫ w, ∫ y, H F w z (widths Finset.univ y) ∂bodyLaw p d₀ ∂law p a := by
  letI := remainder_prob hp d₀
  have hc := offset_cont (remainder p d₀) h.smooth.cont h.val
  have hb := offset_bound (remainder p d₀) h.val
  rw [signed,half_line (G := fun x => offset (remainder p d₀) F (z-x)) hp ha ((hc.comp (continuous_const.sub continuous_id)).measurable)
    (fun x => hb (z-x))]
  apply integral_congr_ae
  filter_upwards with w
  simp_rw [h.eval]
  rw [sub_neg_eq_add, integral_sub
    (tensor_boxes_int hp hd h.smooth.cont h.val _) (tensor_boxes_int hp hd h.smooth.cont h.val _),
    offset_boxes hp hd h.smooth.cont h.val,offset_boxes hp hd h.smooth.cont h.val]

theorem inserted_smooth (hp : 2 < p) (ha : 0 < a) (hr : 0 < r) (hd : ∀ i, 0 < d₀ i)
    (h : BoundedShape F M) :
    PairKernel.ray (inserted p (remainder p d₀) F) r a =
      2*Real.pi * smoothRay p r d₀ F a := by
  letI := remainder_prob hp d₀
  have hc := offset_cont (remainder p d₀) h.smooth.cont h.val
  have hb := offset_bound (remainder p d₀) h.val
  rw [PairKernel.ray,inserted,half_line hp (div_pos hr ha)
    (signed_cont hp ha hc hb).measurable (signed_bound hp ha hb)]
  simp_rw [signed_odd p a (offset_even hp d₀ h.smooth.cont h.even), sub_neg_eq_add,← two_mul,
    signed_boxes hp ha hd h]
  rw [integral_const_mul,smoothRay]
  have := Real.pi_pos
  field_simp

theorem generated_scale {p c r C : ℝ} {g : ℝ → ℝ} (h : Generated p c r g) (hC : 0 ≤ C) :
    Generated p c r (fun x => C*g x) := by
  let μ := ENNReal.ofReal C • Measure.dirac (0:ℝ)
  refine .mixture (fs := fun _ => g) (μ := μ) (fun _ => h) ?_ ?_
  · intro x _
    exact (integrable_const (μ := Measure.dirac (0:ℝ)) (g x)).smul_measure ENNReal.ofReal_ne_top
  intro x _
  unfold μ
  rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul,
    integral_dirac]

theorem inserted_generated (hp : 2 < p) (hr : 0 < r) {c : ℝ}
    (hd : ∀ i, 0 < d₀ i ∧ d₀ i ≤ c)
    {R C : ℝ} {k : ℕ} (hR : 0 < R) (hC : 0 < C) (hk : 2 ≤ k) (he : Even k) :
    Generated p c r (PairKernel.ray (inserted p (remainder p d₀) (radialMarginal R C k)) r) := by
  obtain ⟨M,h⟩ := radial_bounded hR hC hk he
  have h₀ := generated_scale (smooth_generated hp hr hd hR hC hk he)
    (mul_pos two_pos Real.pi_pos).le
  refine .limit (fs := fun _ => _) (fun _ => h₀) ?_
  intro x hx
  rw [inserted_smooth hp hx hr (fun i => (hd i).1) h]
  exact tendsto_const_nhds

end Lp.Layers
end
#print axioms Lp.Layers.inserted_generated
