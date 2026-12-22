import SmoothRay
import KernelPositive
import BoxLayers

/-! The genuine independent scalar sum acts by convolution of intervals
against the product of width laws. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
open Width
variable {p a b M : ℝ} {m : ℕ} {F : ℝ → ℝ}

theorem plus_box (hp : 2 < p) (ha : 0 < a) (hF : Continuous F) (hb : ∀ s, ‖F s‖ ≤ M) (x : ℝ) :
    plus p a F x = ∫ w, Width.box w F x ∂law p a := by
  have he := Triple.layer_test hp ha (F := fun y => F (x-y))
    ((hF.comp (continuous_const.sub continuous_id)).measurable) (M := M) (fun y => hb _)
  refine Eq.trans ?_ (he.trans ?_)
  · rw [plus_rewrite ha, ← integral_sub_left_eq_self (fun y => f p a y * F (x-y)) volume x]
    apply integral_congr_ae
    filter_upwards with y
    rw [sub_sub_cancel, ← neg_sub y x, f_even]
  apply integral_congr_ae
  filter_upwards [law_positive p a] with w hw
  have heq : (fun y => Triple.box w y * F (x-y)) =
      (Ioo (-w) w).indicator (fun y => F (x-y)) := by
    funext y
    simp [Triple.box, abs_lt, Set.indicator, Set.mem_Ioo]
  rw [heq, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -w ≤ w),
    intervalIntegral.integral_comp_sub_left,sub_neg_eq_add,Width.box]

theorem tensor_boxes_int (hp : 2 < p) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    (hF : Continuous F) (hb : ∀ s, ‖F s‖ ≤ M) (x : ℝ) :
    Integrable (fun y => boxes (widths Finset.univ y) F x) (bodyLaw p d) := by
  exact ((lengths_int hp hd).const_mul M).mono'
    (boxes_joint hF Finset.univ.toList continuous_id continuous_const).aestronglyMeasurable
    (Eventually.of_forall fun y => boxes_bound hb _ _ x)

theorem box_average (hp : 2 < p) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    (hF : Continuous F) (hb : ∀ s, ‖F s‖ ≤ M) {w : ℝ} (hw : 0 < w) (x : ℝ) :
    Width.box w (fun u => ∫ y, boxes (widths Finset.univ y) F u ∂bodyLaw p d) x =
      ∫ y, Width.box w (boxes (widths Finset.univ y) F) x ∂bodyLaw p d := by
  letI := body_finite hp hd
  let μ := (volume : Measure ℝ).restrict (Ioc (x-w) (x+w))
  haveI : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hi : Integrable (fun q : ℝ × (Fin m → ℝ) => boxes (widths Finset.univ q.2) F q.1)
      (μ.prod (bodyLaw p d)) := by
    apply ((integrable_const (μ := μ) M).mul_prod (lengths_int hp hd)).mono'
      (boxes_joint hF Finset.univ.toList continuous_snd continuous_fst).aestronglyMeasurable
    exact Eventually.of_forall fun q => boxes_bound hb _ _ _
  simp_rw [Width.box,intervalIntegral.integral_of_le (by linarith : x-w ≤ x+w)]
  exact integral_integral_swap (f := fun u y => boxes (widths Finset.univ y) F u) hi

theorem widths_cons (u : ℝ) (y : Fin m → ℝ) :
    (widths Finset.univ (Fin.cons u y)).Perm (u :: widths Finset.univ y) := by
  let l := (Finset.univ : Finset (Fin m)).toList
  have hn : l.Nodup := Finset.nodup_toList _
  have h : ((Finset.univ : Finset (Fin (m+1))).toList).Perm (0 :: l.map Fin.succ) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      (List.nodup_cons.mpr ⟨by simp, hn.map (Fin.succ_injective _)⟩)).mpr
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · simp [l]
  simpa [widths,l,List.map_map,Function.comp_def] using h.map (Fin.cons u y)

theorem body_step (hp : 2 < p) (ha : 0 < a) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {G : (Fin (m+1) → ℝ) → ℝ} (hi : Integrable G (bodyLaw p (Fin.cons a d))) :
    (∫ y, G y ∂bodyLaw p (Fin.cons a d)) =
      ∫ w, ∫ y, G (Fin.cons w y) ∂bodyLaw p d ∂law p a := by
  let μ := fun i : Fin (m+1) => law p ((Fin.cons a d : Fin (m+1) → ℝ) i)
  have hd' (i : Fin (m+1)) : 0 < (Fin.cons a d : Fin (m+1) → ℝ) i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ha
    · simpa using hd j
  letI : ∀ i, IsFiniteMeasure (μ i) := fun i => Layers.width_finite hp (hd' i)
  letI := body_finite hp hd
  letI := Layers.width_finite hp ha
  have hm := (measurePreserving_piFinSuccAbove μ 0).symm
  have he : G ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).symm =
      fun q : ℝ × (Fin m → ℝ) => G (Fin.cons q.1 q.2) := by
    funext z
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq]
  have hi' := (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) (g := G)).mpr hi
  rw [he] at hi'
  refine (hm.integral_comp' G).symm.trans ?_
  change (∫ z, (G ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).symm) z
    ∂((μ 0).prod (Measure.pi (fun i => μ ((0 : Fin (m+1)).succAbove i))))) = _
  rw [he, integral_prod _ hi']
  simp [μ,bodyLaw]

theorem offset_boxes (hp : 2 < p) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    (hF : Continuous F) (hb : ∀ s, ‖F s‖ ≤ M) (x : ℝ) :
    offset (remainder p d) F x =
      ∫ y, boxes (widths Finset.univ y) F x ∂bodyLaw p d := by
  induction m generalizing x with
  | zero =>
    rw [offset_remainder hp _ _ hF.measurable]
    have he (z : Fin 0 → ℝ) : dot d z = 0 := by simp [dot]
    simp_rw [he,add_zero]
    unfold tensor
    rw [integral_mul_const,integral_fintype_prod_volume_eq_pow,f_mass hp,one_pow,one_mul]
    simp [widths,boxes,bodyLaw,measureReal_def]
  | succ m ih =>
    let d' := fun j : Fin m => d j.succ
    have hd' (j : Fin m) : 0 < d' j := hd _
    have he : d = Fin.cons (d 0) d' := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [d']
    letI := remainder_prob hp d'
    have hi := tensor_boxes_int hp hd hF hb x
    rw [he] at hi ⊢
    rw [offset_cons hp _ _ _ hF.measurable hb, body_step hp (hd 0) hd' hi,
      plus_box hp (hd 0) (offset_cont _ hF hb) (offset_bound _ hb)]
    apply integral_congr_ae
    filter_upwards [law_positive p (d 0)] with w hw
    rw [show offset (remainder p d') F =
      fun u => ∫ y, boxes (widths Finset.univ y) F u ∂bodyLaw p d' from funext (ih hd'),
      box_average hp hd' hF hb hw]
    apply integral_congr_ae
    filter_upwards with y
    rw [boxes_perm hF (widths_cons w y),boxes]

end Lp.Layers
end
#print axioms Lp.Layers.offset_boxes
