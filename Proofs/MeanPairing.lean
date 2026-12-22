import MeanFactors

/-! The unweighted interval factors have even nonincreasing convolution.
This permits the same pairing for the coordinate of F₀ as for an interval. -/
noncomputable section
open Set MeasureTheory
namespace Lp.Width

structure IntervalProfile (B : ℝ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ B x
  anti : ∀ x y, |x| ≤ |y| → B y ≤ B x

namespace IntervalProfile
variable {B : ℝ → ℝ} (h : IntervalProfile B)
include h

theorem even (x : ℝ) : B (-x) = B x :=
  le_antisymm (h.anti x _ (abs_neg _).ge) (h.anti _ x (abs_neg _).le)

theorem abs_eq (x : ℝ) : B |x| = B x :=
  le_antisymm (h.anti x _ (abs_abs _).ge) (h.anti _ x (abs_abs _).le)

theorem meas : Measurable B := by
  have ha : Antitone (fun x => B (max x 0)) := by
    intro x y hxy
    apply h.anti
    rw [abs_of_nonneg (le_max_right _ _),abs_of_nonneg (le_max_right _ _)]
    exact max_le_max hxy le_rfl
  have he : B = (fun x => B (max x 0)) ∘ abs := by
    funext x
    simp only [Function.comp_apply,max_eq_left (abs_nonneg x),h.abs_eq]
  rw [he]
  exact ha.measurable.comp continuous_abs.measurable

theorem bound (u : ℝ) : ‖B u‖ ≤ B 0 := by
  rw [Real.norm_of_nonneg (h.nn _)]
  exact h.anti _ _ (by rw [abs_zero]; exact abs_nonneg _)

theorem int (x y : ℝ) : IntervalIntegrable B volume x y := by
  refine intervalIntegrable_iff.mpr ?_
  have he : IntervalIntegrable (fun _ => B 0) volume x y :=
    continuous_const.intervalIntegrable _ _
  exact (intervalIntegrable_iff.mp he).mono' h.meas.aestronglyMeasurable
      (Filter.Eventually.of_forall h.bound)

theorem convolve {t : ℝ} (ht : 0 < t) : IntervalProfile (box t B) := by
  have aux (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : box t B y ≤ box t B x := by
    have hi (a : ℝ) : IntervalIntegrable (fun u => B (u+a)) volume x y := by
      apply intervalIntegrable_iff.mpr
      have he : IntervalIntegrable (fun _ => B 0) volume x y :=
        continuous_const.intervalIntegrable _ _
      exact (intervalIntegrable_iff.mp he).mono'
        (h.meas.comp (measurable_id.add measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ => h.bound _)
    have hd := intervalIntegral.integral_mono_on (μ := volume) hxy (hi t) (hi (-t))
      (fun u hu => h.anti (u + -t) (u + t) (by
        rw [abs_of_nonneg (show 0 ≤ u+t by linarith [hu.1])]
        exact abs_le.mpr ⟨by linarith [hu.1],by linarith⟩))
    rw [intervalIntegral.integral_comp_add_right B,
      intervalIntegral.integral_comp_add_right B,← sub_eq_add_neg,← sub_eq_add_neg] at hd
    unfold box
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (h.int (x-t) (x+t)) (h.int (x+t) (y+t))
    have hb := intervalIntegral.integral_add_adjacent_intervals
      (h.int (x-t) (y-t)) (h.int (y-t) (y+t))
    linarith only [ha,hb,hd]
  refine ⟨fun x => intervalIntegral.integral_nonneg (by linarith : x-t ≤ x+t)
    (fun _ _ => h.nn _),?_⟩
  have he (x : ℝ) : box t B |x| = box t B x := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    rw [abs_of_nonpos hx,even_box h.even]
  intro x y hxy
  rw [← he x,← he y]
  exact aux _ _ (abs_nonneg _) hxy

end IntervalProfile

/-- Keep the selected coordinate u unintegrated. The cut-off M contains
the whole support of its conditional law whenever |v| ≤ V. -/
theorem interval_sum_kernel {ts : List ℝ} (hp : ∀ t ∈ ts, 0 < t) (hne : ts ≠ []) :
    ∃ B, IntervalProfile B ∧ ∀ V : ℝ, 0 ≤ V → ∃ M : ℝ, 0 ≤ M ∧
      ∀ F : ℝ → ℝ, Continuous F → ∀ v : ℝ, |v| ≤ V →
        boxes ts F v = ∫ u in Icc (-M) M, F u * B (v-u) := by
  induction ts with
  | nil => exact (hne rfl).elim
  | cons t ts ih =>
    have ht := hp t List.mem_cons_self
    rcases eq_or_ne ts [] with hnil|hts
    · subst ts
      let B := (Icc (-t) t).indicator (fun _ => (1:ℝ))
      have hB : IntervalProfile B := by
        refine ⟨fun x => indicator_nonneg (fun _ _ => zero_le_one) _,?_⟩
        intro x y hxy
        by_cases hy : y ∈ Icc (-t) t
        · have hx : x ∈ Icc (-t) t := abs_le.mp (hxy.trans (abs_le.mpr hy))
          rw [show B x = 1 from indicator_of_mem hx _,show B y = 1 from indicator_of_mem hy _]
        rw [show B y = 0 from indicator_of_notMem hy _]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
      refine ⟨B,hB,fun V hV => ⟨V+t,by linarith,?_⟩⟩
      intro F _ v hv
      have he : (fun u => F u * B (v-u)) = (Icc (v-t) (v+t)).indicator F := by
        funext u
        have hu : v-u ∈ Icc (-t) t ↔ u ∈ Icc (v-t) (v+t) := by
          simp only [mem_Icc]; constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
        simp only [B,indicator,hu]
        split <;> ring
      have hs : Icc (v-t) (v+t) ⊆ Icc (-(V+t)) (V+t) :=
        Icc_subset_Icc (by linarith [(abs_le.mp hv).1]) (by linarith [(abs_le.mp hv).2])
      rw [he,setIntegral_indicator measurableSet_Icc,inter_eq_right.mpr hs,
        integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : v-t ≤ v+t)]
      rfl
    obtain ⟨B,hB,hB'⟩ := ih (fun _ h => hp _ (List.mem_cons_of_mem _ h)) hts
    refine ⟨box t B,hB.convolve ht,?_⟩
    intro V hV
    obtain ⟨M,hM,hF⟩ := hB' (V+t) (by linarith)
    refine ⟨M,hM,?_⟩
    intro F hc v hv
    let g := fun r u : ℝ => F u * B (r-u)
    have hi : Integrable (Function.uncurry g)
        ((volume.restrict (Icc (v-t) (v+t))).prod (volume.restrict (Icc (-M) M))) := by
      rw [Measure.prod_restrict]
      have hh : Continuous (fun z : ℝ × ℝ => ‖F z.2‖ * B 0) :=
        (hc.comp continuous_snd).norm.mul continuous_const
      refine (hh.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono' ?_ ?_
      · exact ((hc.measurable.comp measurable_snd).mul
          (hB.meas.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun z => (norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hB.bound _) (norm_nonneg _))
    rw [boxes,box,intervalIntegral.integral_of_le (by linarith : v-t ≤ v+t),
      ← integral_Icc_eq_integral_Ioc]
    calc
      _ = ∫ r in Icc (v-t) (v+t), ∫ u in Icc (-M) M, g r u := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro r hr
        exact hF F hc r (abs_le.mpr ⟨by linarith [hr.1,(abs_le.mp hv).1],
          by linarith [hr.2,(abs_le.mp hv).2]⟩)
      _ = ∫ u in Icc (-M) M, ∫ r in Icc (v-t) (v+t), g r u := integral_integral_swap hi
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro u _
        dsimp only [g]
        rw [integral_const_mul,integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : v-t ≤ v+t),box,
          intervalIntegral.integral_comp_sub_right B,
          show v-t-u = v-u-t by ring, show v+t-u = v-u+t by ring]

theorem density_coordinate_nonneg {F : ℝ → ℝ} (h : DecreasingProfile F)
    {ts : List ℝ} (hp : ∀ x ∈ ts, 0 < x) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ boxes ts (fun x => x * F x) v := by
  rcases eq_or_ne ts [] with ht|ht
  · subst ts
    exact mul_nonneg hv (h.nonneg _)
  obtain ⟨B,hB,hB'⟩ := interval_sum_kernel hp ht
  obtain ⟨M,hM,hint⟩ := hB' v hv
  have hc : Continuous (fun x => x * F x) := continuous_id.mul h.cont
  rw [hint _ hc v (abs_le.mpr ⟨by linarith,le_rfl⟩), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hM)]
  let g := fun u : ℝ => u * F u * B (v-u)
  have hi (x y : ℝ) : IntervalIntegrable g volume x y := by
    have hb : Continuous (fun u => ‖u * F u‖ * B 0) := hc.norm.mul continuous_const
    exact intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
      (hb.intervalIntegrable x y)).mono'
      (hc.measurable.mul (hB.meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => (norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hB.bound _) (norm_nonneg _))))
  have hr : IntervalIntegrable (fun u => g (-u)) volume 0 M := by
    simpa using (IntervalIntegrable.iff_comp_neg (by simp)).mp (hi 0 (-M))
  have he : (∫ u in -M..M, g u) = ∫ u in (0:ℝ)..M, g (-u)+g u := by
    rw [intervalIntegral.integral_add hr (hi 0 M),
      intervalIntegral.integral_comp_neg g,neg_zero,intervalIntegral.integral_add_adjacent_intervals
        (hi (-M) 0) (hi 0 M)]
  change 0 ≤ ∫ u in -M..M, g u
  rw [he]
  apply intervalIntegral.integral_nonneg hM
  intro u hu
  have hd := hB.anti (v-u) (v+u) (by
    rw [abs_of_nonneg (add_nonneg hv hu.1)]
    exact abs_le.mpr ⟨by linarith,by linarith [hu.1]⟩)
  unfold g
  rw [h.even,sub_neg_eq_add,neg_mul,neg_mul]
  linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg hu.1 (h.nonneg u))]

end Lp.Width
end
