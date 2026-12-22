import ProductLaw

/-! Convolution with any scaled density preserves oddness and strict
positivity on the positive half-line. This holds even for a zero scale,
where convolution acts as the identity. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
variable {n : ℕ} {p a b x B : ℝ} {g : ℝ → ℝ}

def plus (p a : ℝ) (g : ℝ → ℝ) (x : ℝ) := ∫ y, f p 1 y * g (x+a*y)

theorem d_pos (hp : 2 < p) (ha : 0 < a) (hx : 0 < x) : 0 < d p a x := by
  have hc := c_pos hp
  have hp₀ : 0 < p := by linarith
  rw [d_power hp ha hx]
  positivity

theorem plus_odd (hg : ∀ y, g (-y) = -g y) (p a x : ℝ) :
    plus p a g (-x) = -plus p a g x := by
  unfold plus
  rw [← integral_neg_eq_self, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  rw [f_even, show -x+a*(-y) = -(x+a*y) by ring, hg, mul_neg]

theorem plus_rewrite (ha : 0 < a) (p x : ℝ) (g : ℝ → ℝ) :
    plus p a g x = ∫ y, f p a (y-x) * g y := by
  rw [← integral_add_left_eq_self (fun y => f p a (y-x) * g y) x]
  have he (y : ℝ) : f p 1 y * g (x+a*y) = a * (f p a (x+a*y-x) * g (x+a*y)) := by
    rw [add_sub_cancel_left, f, f, mul_div_cancel_left₀ y ha.ne', div_one, div_one]
    field_simp
  unfold plus
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun y => f p a (x+y-x) * g (x+y)) a, abs_of_pos (inv_pos.mpr ha),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

theorem pair_positive (h g : ℝ → ℝ) (hh : Continuous h) (hg : Continuous g)
    (hi : Integrable h) (hb : ∀ y, ‖g y‖ ≤ B)
    (hp : ∀ y, 0 < y → h (-y) < h y)
    (ho : ∀ y, g (-y) = -g y) (ht : ∀ y, 0 < y → 0 < g y) :
    0 < ∫ y, h y * g y := by
  let H (y : ℝ) := h y * g y
  have hc : Continuous H := hh.mul hg
  have hi' : Integrable H := by
    apply (hi.norm.mul_const B).mono' hc.aestronglyMeasurable
    refine Eventually.of_forall fun y => ?_
    unfold H
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have he (y : ℝ) (hy : 0 < y) : 0 < H y + H (-y) := by
    unfold H
    rw [ho,mul_neg,← sub_eq_add_neg, ← sub_mul]
    exact mul_pos (sub_pos.mpr (hp y hy)) (ht y hy)
  have hn (y : ℝ) : 0 ≤ H y + H (-y) := by
    rcases lt_trichotomy 0 y with h|rfl|h
    · exact (he y h).le
    · have h₀ := ho 0
      rw [neg_zero] at h₀
      simp [H,show g 0 = 0 by linarith]
    rw [add_comm]
    simpa using (he (-y) (neg_pos.mpr h)).le
  have hi'' : Integrable (fun y => H y + H (-y)) := hi'.add (hi'.comp_neg)
  have h₁ := integral_pos_of_integrable_nonneg_nonzero
    (hc.add (hc.comp continuous_neg)) hi'' hn (he 1 one_pos).ne'
  change 0 < ∫ y, H y + H (-y) at h₁
  rw [integral_add hi' hi'.comp_neg, integral_neg_eq_self] at h₁
  change 0 < ∫ y, H y
  linarith

theorem plus_pos (hp : 2 < p) (ha : 0 ≤ a) (hc : Continuous g) (hb : ∀ y, ‖g y‖ ≤ B)
    (ho : ∀ y, g (-y) = -g y) (ht : ∀ y, 0 < y → 0 < g y) (hx : 0 < x) :
    0 < plus p a g x := by
  rcases ha.eq_or_lt with h|ha
  · rw [← h, plus]
    simp only [zero_mul, add_zero, integral_mul_const, f_mass hp, one_mul]
    exact ht _ hx
  rw [plus_rewrite ha]
  refine pair_positive _ _ ((f_cont hp a).comp (continuous_id.sub continuous_const)) hc
    ((f_int hp ha).comp_sub_right x) hb ?_ ho ht
  intro y hy
  rw [f,f]
  apply mul_lt_mul_of_pos_left _ (div_pos (c_pos hp) ha)
  apply exp_lt_exp.mpr
  apply neg_lt_neg
  apply Real.rpow_lt_rpow (abs_nonneg _) _ (by linarith : 0 < p)
  rw [abs_div, abs_div]
  apply div_lt_div_of_pos_right _ (abs_pos.mpr ha.ne')
  rw [show -y-x = -(y+x) by ring, abs_neg, abs_of_pos (add_pos hy hx)]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem tensor_int (hp : 2 < p) (n : ℕ) : Integrable (@tensor n p) := by
  by_contra hn
  have h := integral_undef hn
  unfold tensor at h
  rw [integral_fintype_prod_volume_eq_pow, f_mass hp, one_pow] at h
  exact one_ne_zero h

theorem offset_cons (hp : 2 < p) (a : ℝ) (w : Fin n → ℝ) (x : ℝ)
    (hg : Measurable g) (hb : ∀ y, ‖g y‖ ≤ B) :
    offset (remainder p (Fin.cons a w)) g x =
      plus p a (offset (remainder p w) g) x := by
  rw [offset_remainder hp _ _ hg]
  let μ := fun _ : Fin (n+1) => (volume : Measure ℝ)
  have hm := (measurePreserving_piFinSuccAbove μ 0).symm
  let G := fun z : ℝ × (Fin n → ℝ) =>
    f p 1 z.1 * (tensor p z.2 * g (x+a*z.1 + dot w z.2))
  let H := fun y : Fin (n+1) → ℝ => tensor p y * g (x+dot (Fin.cons a w) y)
  have hi₀ : Integrable H := by
    have hm₀ : Measurable H := (tensor_meas _ hp).mul
      (hg.comp (measurable_const.add (dot_meas _)))
    apply ((tensor_int hp (n+1)).norm.mul_const B).mono' hm₀.aestronglyMeasurable
    refine Eventually.of_forall fun y => ?_
    unfold H
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have he : H ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm = G := by
    funext z
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq]
    simp [H,G,tensor,dot,Fin.prod_univ_succ,Fin.sum_univ_succ,mul_assoc,add_assoc]
  have hi := (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) (g := H)).mpr hi₀
  rw [he] at hi
  refine (hm.integral_comp' H).symm.trans ?_
  change (∫ z, (H ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm) z
    ∂(volume.prod volume)) = _
  change Integrable G (volume.prod volume) at hi
  rw [he, integral_prod _ hi, plus]
  apply integral_congr_ae
  filter_upwards with y
  rw [offset_remainder hp _ _ hg, ← integral_const_mul]

theorem offset_sign (hp : 2 < p) (hb : 0 < b) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∀ y, offset (remainder p w) (d p b) (-y) = -offset (remainder p w) (d p b) y) ∧
    (∀ y, 0 < y → 0 < offset (remainder p w) (d p b) y) := by
  induction n with
  | zero =>
    have he (y : ℝ) : offset (remainder p w) (d p b) y = d p b y := by
      rw [offset_remainder hp _ _ (d_cont hp b).measurable]
      have he (z : Fin 0 → ℝ) : dot w z = 0 := by simp [dot]
      simp_rw [he, add_zero]
      unfold tensor
      rw [integral_mul_const, integral_fintype_prod_volume_eq_pow, f_mass hp, one_pow, one_mul]
    simp_rw [he]
    exact ⟨d_odd p b, fun _ hy => d_pos hp hb hy⟩
  | succ n ih =>
    let w' := fun k : Fin n => w k.succ
    have he : w = Fin.cons (w 0) w' := by ext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp [w']
    obtain ⟨ho,ht⟩ := ih w' (fun i => hw i.succ)
    letI := remainder_prob hp w'
    rw [he]
    simp_rw [offset_cons hp _ _ _ (d_cont hp b).measurable (d_norm hp b)]
    refine ⟨plus_odd ho p (w 0),fun _ hy => ?_⟩
    exact plus_pos hp (hw 0) (offset_cont _ (d_cont hp b) (d_norm hp b))
      (offset_bound _ (d_norm hp b)) ho ht hy

theorem K_positive (hp : 2 < p) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : 0 < a) (hb : 0 < b) : 0 < K p (remainder p w) a b := by
  letI := remainder_prob hp w
  obtain ⟨ho,ht⟩ := offset_sign hp hb w hw
  refine pair_positive _ _ (d_cont hp a) (offset_cont _ (d_cont hp b) (d_norm hp b))
    (d_int hp ha) (offset_bound _ (d_norm hp b)) ?_ ho ht
  intro y hy
  rw [d_odd]
  exact neg_lt_self (d_pos hp ha hy)

end Lp.Layers
end
#print axioms Lp.Layers.K_positive
