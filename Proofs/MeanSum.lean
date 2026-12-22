import MeanFactors
import MeanPairing

/-! # Section 3. The sum of conditional means

The interval coordinates are indexed by an arbitrary finite set. In particular,
repeated numerical half-widths are allowed. The exact numerator identity also
accounts for the contribution of the underlying even density. -/

noncomputable section
open Set MeasureTheory
namespace Lp.Width

variable {ι : Type*}

def remaining (s : Finset ι) (y : ι → ℝ) (F : ℝ → ℝ) :=
  boxes (s.toList.map y) F

theorem numerator_eq {f : ℝ → ℝ} (hc : Continuous f) (v w : ℝ) :
    numerator f v w = v * box w f v - box w (fun x => x * f x) v := by
  have hf : Continuous (fun u => f (v-u)) := hc.comp (continuous_const.sub continuous_id)
  have h₁ : Continuous (fun u => v * f (v-u)) := continuous_const.mul hf
  have h₂ : Continuous (fun u => (v-u) * f (v-u)) :=
    (continuous_const.sub continuous_id).mul hf
  rw [numerator, box_shift, box_shift, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro u _
  ring

theorem continuous_numerator {f : ℝ → ℝ} (hc : Continuous f) (w : ℝ) :
    Continuous (fun v => numerator f v w) := by
  simp_rw [numerator_eq hc]
  exact (continuous_id.mul (continuous_box hc w)).sub
    (continuous_box (continuous_id.mul hc) w)

private theorem box_cc (f : ℝ → ℝ) {w : ℝ} (hw : 0 ≤ w) (v : ℝ) :
    box w f v = ∫ u in Icc (-w) w, f (v-u) := by
  rw [box_shift, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith : -w ≤ w)]

private theorem numerator_cc (f : ℝ → ℝ) {w : ℝ} (hw : 0 ≤ w) (v : ℝ) :
    numerator f v w = ∫ u in Icc (-w) w, u * f (v-u) := by
  rw [numerator, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith : -w ≤ w)]

/-- Move an ordinary box past the box weighted by its coordinate. -/
theorem numerator_box {f : ℝ → ℝ} {t w : ℝ} (hc : Continuous f)
    (ht : 0 ≤ t) (hw : 0 ≤ w) (v : ℝ) :
    numerator (box t f) v w = box t (fun x => numerator f x w) v := by
  let g := fun u r : ℝ => u * f (v-u-r)
  have hg : Continuous (Function.uncurry g) :=
    continuous_fst.mul (hc.comp ((continuous_const.sub continuous_fst).sub continuous_snd))
  have hint : Integrable (Function.uncurry g)
      ((volume.restrict (Icc (-w) w)).prod (volume.restrict (Icc (-t) t))) := by
    rw [Measure.prod_restrict]
    exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [numerator_cc _ hw, box_cc _ ht]
  calc
    _ = ∫ u in Icc (-w) w, ∫ r in Icc (-t) t, g u r := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u _
      change u * box t f (v-u) = ∫ r in Icc (-t) t, u * f (v-u-r)
      rw [box_cc _ ht, integral_const_mul]
    _ = ∫ r in Icc (-t) t, ∫ u in Icc (-w) w, g u r := integral_integral_swap hint
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro r _
      change (∫ u in Icc (-w) w, g u r) = numerator f (v-r) w
      rw [numerator_cc _ hw]
      apply setIntegral_congr_fun measurableSet_Icc
      intro u _
      change u * f (v-u-r) = u * f (v-r-u)
      rw [show v-u-r = v-r-u by ring]

theorem remaining_continuous (s : Finset ι) (y : ι → ℝ) {F : ℝ → ℝ}
    (hc : Continuous F) : Continuous (remaining s y F) :=
  boxes_cont hc _

theorem remaining_profile (s : Finset ι) (y : ι → ℝ) {F : ℝ → ℝ}
    (h : DecreasingProfile F) (hp : ∀ i ∈ s, 0 < y i) :
    DecreasingProfile (remaining s y F) := by
  apply h.iterate
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact hp i (Finset.mem_toList.mp hi)


theorem remaining_box (s : Finset ι) (y : ι → ℝ) {f : ℝ → ℝ} (hc : Continuous f) (z : ℝ) :
    remaining s y (box z f) = box z (remaining s y f) := by
  unfold remaining
  generalize s.toList.map y = ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [boxes, boxes, ih, box_comm (boxes_cont hc ts) t z]

variable [DecidableEq ι]

theorem remaining_insert {i : ι} {s : Finset ι} {f : ℝ → ℝ}
    (y : ι → ℝ) (hc : Continuous f) (hi : i ∉ s) :
    remaining (insert i s) y f = box (y i) (remaining s y f) :=
  boxes_perm hc ((Finset.toList_insert hi).map y)

theorem remaining_erase {i : ι} {s : Finset ι} {f : ℝ → ℝ}
    (y : ι → ℝ) (hc : Continuous f) (hi : i ∈ s) :
    remaining s y f = box (y i) (remaining (s.erase i) y f) := by
  have h := remaining_insert y hc (Finset.notMem_erase i s)
  rw [Finset.insert_erase hi] at h
  exact h

theorem erased_positive {s : Finset ι} {y : ι → ℝ} (hp : ∀ j ∈ s, 0 < y j) (i : ι) :
    ∀ a ∈ (s.erase i).toList.map y, 0 < a := by
  intro a ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  exact hp j (Finset.mem_of_mem_erase (Finset.mem_toList.mp hj))

open scoped Classical in
/-- The conditional expectation uses the normalized independent product.
Outside the probability domain there is no asserted value. -/
def conditionalMean (s : Finset ι) (y : ι → ℝ) (F : ℝ → ℝ) (v : ℝ) (i : ι) : ℝ :=
  if h : DecreasingProfile F ∧ Integrable F volume ∧ (∀ j ∈ s, 0 < y j) ∧ i ∈ s then
    ∫ u, u ∂(regular_coordinate h.1 h.2.1 (h.2.2.1 i h.2.2.2)
      (erased_positive h.2.2.1 i)).choose v
  else 0

theorem conditionalMean_ratio (s : Finset ι) (y : ι → ℝ) {F : ℝ → ℝ} (v : ℝ) (i : ι)
    (h : DecreasingProfile F) (hint : Integrable F) (hp : ∀ j ∈ s, 0 < y j) (hi : i ∈ s) :
    conditionalMean s y F v i =
      numerator (remaining (s.erase i) y F) v (y i) / remaining s y F v := by
  have hw := hp i hi
  have hs := erased_positive hp i
  rw [conditionalMean,dif_pos (show DecreasingProfile F ∧ Integrable F volume ∧
    (∀ j ∈ s, 0 < y j) ∧ i ∈ s from ⟨h,hint,hp,hi⟩),remaining_erase y h.cont hi]
  exact (regular_coordinate h hint hw hs).choose_spec.mean h hw hs v

theorem sum_numerator (s : Finset ι) (y : ι → ℝ) {F : ℝ → ℝ}
    (h : Continuous F) (hp : ∀ i ∈ s, 0 < y i) (v : ℝ) :
    (∑ i ∈ s, numerator (remaining (s.erase i) y F) v (y i)) =
    v * remaining s y F v - remaining s y (fun x => x * F x) v := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp [remaining, boxes]
  | @insert a s ha ih =>
    have hy := hp a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 < y i := fun i hi => hp i (Finset.mem_insert_of_mem hi)
    have hF : Continuous (fun x => x * F x) := continuous_id.mul h
    have hsum :
        (∑ i ∈ s, numerator (remaining ((insert a s).erase i) y F) v (y i)) =
        box (y a) (fun x => ∑ i ∈ s, numerator (remaining (s.erase i) y F) x (y i)) v := by
      unfold box
      rw [intervalIntegral.integral_finset_sum (f := fun i x =>
        numerator (remaining (s.erase i) y F) x (y i))
        (fun i _ => (continuous_numerator (remaining_continuous _ y h) _).intervalIntegrable _ _)]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hne : a ≠ i := fun he => ha (he.symm ▸ hi)
      rw [Finset.erase_insert_of_ne hne, remaining_insert y h (show a ∉ s.erase i from
        fun hmem => ha (Finset.mem_of_mem_erase hmem))]
      exact numerator_box (remaining_continuous _ y h) hy.le (hs i hi).le v
    rw [Finset.sum_insert ha, hsum, Finset.erase_insert ha, remaining_insert y h ha,
      remaining_insert y hF ha, numerator_eq (remaining_continuous _ y h)]
    have he : (fun x => ∑ i ∈ s, numerator (remaining (s.erase i) y F) x (y i)) =
        fun x => x * remaining s y F x - remaining s y (fun u => u * F u) x :=
      funext (ih hs)
    rw [he]
    have hc : Continuous (fun x => x * remaining s y F x) :=
      continuous_id.mul (remaining_continuous s y h)
    unfold box
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      ((remaining_continuous s y hF).intervalIntegrable _ _)]
    ring

/- Apply the same u, -u pairing to the density coordinate, retaining
all remaining interval factors in the other convolution. -/
omit [DecidableEq ι] in
theorem residual_nonnegative (s : Finset ι) (y : ι → ℝ) {F : ℝ → ℝ}
    (h : DecreasingProfile F) (hp : ∀ i ∈ s, 0 < y i) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ remaining s y (fun x => x * F x) v := by
  apply density_coordinate_nonneg h _ hv
  intro t ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  exact hp i (Finset.mem_toList.mp hi)

theorem sum_conditionalMean_eq (s : Finset ι) (y : ι → ℝ) {F : ℝ → ℝ}
    (h : DecreasingProfile F) (hint : Integrable F) (hp : ∀ i ∈ s, 0 < y i) (v : ℝ) :
    (∑ i ∈ s, conditionalMean s y F v i) +
      remaining s y (fun x => x * F x) v / remaining s y F v = v := by
  have hpos := (remaining_profile s y h hp).positive v
  rw [Finset.sum_congr (s₁ := s) rfl (fun i hi => conditionalMean_ratio s y v i h hint hp hi)]
  rw [← Finset.sum_div, ← add_div, sum_numerator s y h.cont hp, sub_add_cancel,
    mul_div_cancel_right₀ _ hpos.ne']

theorem sum_all_conditionalMeans (s : Finset ι) (y : ι → ℝ) {F : ℝ → ℝ}
    (h : DecreasingProfile F) (hint : Integrable F) (hp : ∀ i ∈ s, 0 < y i) (v : ℝ) :
    (∑ i ∈ s, conditionalMean s y F v i) + densityMean F (s.toList.map y) v = v := by
  have ht : ∀ t ∈ s.toList.map y, 0 < t := by
    intro t hg
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    exact hp i (Finset.mem_toList.mp hi)
  rw [densityMean_ratio h hint ht]
  exact sum_conditionalMean_eq s y h hint hp v

theorem sum_conditionalMean_le (s : Finset ι) (y : ι → ℝ) {F : ℝ → ℝ}
    (h : DecreasingProfile F) (hint : Integrable F) (hp : ∀ i ∈ s, 0 < y i) {v : ℝ} (hv : 0 ≤ v) :
    ∑ i ∈ s, conditionalMean s y F v i ≤ v := by
  have hn : 0 ≤ densityMean F (s.toList.map y) v := by
    rw [densityMean_ratio h hint]
    · exact div_nonneg (residual_nonnegative s y h hp hv)
        ((remaining_profile s y h hp).positive v).le
    intro t hg
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    exact hp i (Finset.mem_toList.mp hi)
  exact (le_add_of_nonneg_right hn).trans_eq (sum_all_conditionalMeans s y h hint hp v)


theorem numerator_nonnegative {f : ℝ → ℝ} (h : DecreasingProfile f)
    {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) : 0 ≤ numerator f v w := by
  let g := fun u : ℝ => u * f (v-u)
  have hg : Continuous g := continuous_id.mul (h.cont.comp (continuous_const.sub continuous_id))
  have hr : Continuous (fun x => g (-x)) := hg.comp continuous_id.neg
  have he : numerator f v w = ∫ u in (0:ℝ)..w, g (-u)+g u := by
    rw [intervalIntegral.integral_add (hr.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      intervalIntegral.integral_comp_neg g, neg_zero,
      intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    rfl
  rw [he]
  apply intervalIntegral.integral_nonneg hw
  intro u hu
  have h₁ : f (v+u) ≤ f (v-u) := by
    rw [← h.abs_eq (v-u)]
    exact h.strict.antitoneOn (abs_nonneg (v-u)) (add_nonneg hv hu.1)
      (abs_le.mpr ⟨by linarith, by linarith [hu.1]⟩)
  change 0 ≤ g (-u)+g u
  unfold g
  rw [sub_neg_eq_add, neg_mul]
  linarith only [mul_le_mul_of_nonneg_left h₁ hu.1]

theorem conditionalMean_nonnegative {s : Finset ι} {y : ι → ℝ} {F : ℝ → ℝ}
    (h : DecreasingProfile F) (hint : Integrable F) (hp : ∀ i ∈ s, 0 < y i) {v : ℝ} (hv : 0 ≤ v)
    {i : ι} (hi : i ∈ s) : 0 ≤ conditionalMean s y F v i := by
  rw [conditionalMean_ratio s y v i h hint hp hi]
  have hrest := remaining_profile (s.erase i) y h (fun _ hj => hp _ (Finset.mem_of_mem_erase hj))
  exact div_nonneg (numerator_nonnegative hrest (hp i hi).le hv)
    ((remaining_profile s y h hp).positive v).le


/-! ### Uniform denominator and the means in the two-width comparison -/

theorem conditionalMean_eq_widthMean {s : Finset ι} (y : ι → ℝ) {f : ℝ → ℝ}
    (hc : Continuous f) (v z : ℝ) {i : ι} (hi : i ∈ s)
    (h : DecreasingProfile (box z f)) (hint : Integrable (box z f)) (hp : ∀ j ∈ s, 0 < y j) :
    conditionalMean s y (box z f) v i = widthMean (remaining (s.erase i) y f) v (y i) z := by
  rw [conditionalMean_ratio s y v i h hint hp hi, remaining_erase y (continuous_box hc z) hi, remaining_box _ _ hc z,
    widthMean, totalWidth_box]
  rfl

/-- The index none is the separate z-coordinate. The density factor
remains F throughout the sum over all conditional means. -/
def withExtra (y : ι → ℝ) (z : ℝ) : Option ι → ℝ
  | none => z
  | some i => y i

theorem extra_positive {s : Finset ι} {y : ι → ℝ} {z : ℝ}
    (hp : ∀ i ∈ s, 0 < y i) (hz : 0 < z) :
    ∀ j ∈ insert none (s.image some), 0 < withExtra y z j := by
  rintro (_|i) hj
  · exact hz
  exact hp i (by simpa using hj)

theorem remaining_some (s : Finset ι) (y : ι → ℝ) {f : ℝ → ℝ}
    (hc : Continuous f) (z : ℝ) :
    remaining (s.image some) (withExtra y z) f = remaining s y f := by
  induction s using Finset.induction_on with
  | empty => simp [remaining]
  | @insert i s hi ih =>
    have h : some i ∉ s.image some := by simpa using hi
    rw [Finset.image_insert,remaining_insert _ hc h,remaining_insert _ hc hi,ih]
    rfl

theorem extra_widthMean {s : Finset ι} (y : ι → ℝ) {f : ℝ → ℝ}
    (h : DecreasingProfile f) (hint : Integrable f) (hp : ∀ j ∈ s, 0 < y j)
    (v z : ℝ) (hz : 0 < z) {i : ι} (hi : i ∈ s) :
    conditionalMean (insert none (s.image some)) (withExtra y z) f v (some i) =
      widthMean (remaining (s.erase i) y f) v (y i) z := by
  have hs : some i ∈ insert none (s.image some) := by simp [hi]
  have he : (insert none (s.image some)).erase (some i) =
      insert none ((s.erase i).image some) := by
    ext j
    cases j <;> simp
  have hne : (none : Option ι) ∉ (s.erase i).image some := by simp
  have hc := h.cont
  rw [conditionalMean_ratio _ _ v _ h hint (extra_positive hp hz) hs,remaining_erase _ hc hs,he,remaining_insert _ hc hne,
    remaining_some _ _ hc,widthMean,totalWidth_box]
  rfl

theorem sum_widthMean_le (s : Finset ι) (y : ι → ℝ) {f : ℝ → ℝ}
    (h : DecreasingProfile f) (hint : Integrable f) (hp : ∀ i ∈ s, 0 < y i) {v z : ℝ}
    (hz : 0 < z) (hv : 0 ≤ v) :
    ∑ i ∈ s, widthMean (remaining (s.erase i) y f) v (y i) z ≤ v := by
  let T := insert none (s.image some)
  let d := withExtra y z
  have ht : ∀ j ∈ T, 0 < d j := extra_positive hp hz
  have hsum := sum_conditionalMean_le T d h hint ht hv
  have hz' := conditionalMean_nonnegative h hint ht hv (Finset.mem_insert_self none (s.image some))
  have hne : (none : Option ι) ∉ s.image some := by simp
  unfold T at hsum
  rw [Finset.sum_insert hne,Finset.sum_image (fun _ _ _ _ hg => Option.some.inj hg)] at hsum
  have he : (∑ i ∈ s, widthMean (remaining (s.erase i) y f) v (y i) z) =
      ∑ i ∈ s, conditionalMean T d f v (some i) :=
    Finset.sum_congr rfl fun _ hi => (extra_widthMean y h hint hp v z hz hi).symm
  rw [he]
  exact (le_add_of_nonneg_left hz').trans hsum

theorem erased_widthMean_nonneg {s : Finset ι} {y : ι → ℝ} {f : ℝ → ℝ}
    (h : DecreasingProfile f) (hint : Integrable f) (hp : ∀ i ∈ s, 0 < y i) {v z : ℝ}
    (hz : 0 < z) (hv : 0 ≤ v) {i : ι} (hi : i ∈ s) :
    0 ≤ widthMean (remaining (s.erase i) y f) v (y i) z := by
  rw [← extra_widthMean y h hint hp v z hz hi]
  exact conditionalMean_nonnegative h hint (extra_positive hp hz) hv (by simp [hi])

/-- The weighted inequality after transposing the distinguished width
with the i-th width. The factors B i can be bounded separately. -/
theorem sum_widthMean_mul_le (s : Finset ι) (y : ι → ℝ) {f : ℝ → ℝ}
    (h : DecreasingProfile f) (hint : Integrable f) (hp : ∀ i ∈ s, 0 < y i) {v z : ℝ}
    (hz : 0 < z) (hv : 0 ≤ v) {B : ι → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hle : ∀ i ∈ s, B i ≤ b) :
    ∑ i ∈ s, widthMean (remaining (s.erase i) y f) v (y i) z * B i ≤ v * b := by
  have hs := mul_le_mul_of_nonneg_right (sum_widthMean_le s y h hint hp hz hv) hb
  rw [Finset.sum_mul] at hs
  exact le_trans (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hle i hi) (erased_widthMean_nonneg h hint hp hz hv hi)) hs

end Lp.Width
end

#print axioms Lp.Width.sum_conditionalMean_le

#print axioms Lp.Width.sum_widthMean_mul_le

