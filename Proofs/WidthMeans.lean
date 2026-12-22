import QAppend
import WidthLambda

/-! Section 3. Conditional means and transfer to the largest remaining width. -/
open MeasureTheory Set
namespace Lp.Width
noncomputable section

variable {f : ℝ → ℝ} {v w z : ℝ}

def widthMoment (f : ℝ → ℝ) (v w z : ℝ) :=
  ∫ u in -w..w, u * box z f (v-u)

def widthMean (f : ℝ → ℝ) (v w z : ℝ) :=
  widthMoment f v w z / totalWidth f v w z

theorem totalWidth_box (f : ℝ → ℝ) (v w z : ℝ) :
    totalWidth f v w z = box w (box z f) v := by
  have h (u : ℝ) : (∫ r in -z..z, f (v-u-r)) = box z f (v-u) := by
    rw [intervalIntegral.integral_comp_sub_left, sub_neg_eq_add, box]
  unfold totalWidth
  simp_rw [h]
  rw [intervalIntegral.integral_comp_sub_left, sub_neg_eq_add, box]

theorem totalWidth_pos (hf : DecreasingProfile f) (hw : 0 < w) (hz : 0 < z) (v : ℝ) :
    0 < totalWidth f v w z := by
  rw [totalWidth_box]
  exact ((hf.convolve hz).convolve hw).positive v

theorem totalWidth_swap (hf : Continuous f) (v w z : ℝ) :
    totalWidth f v w z = totalWidth f v z w := by
  rw [totalWidth_box, totalWidth_box, box_comm hf w z]

/-- Pairing u and -u makes the sign of the first moment explicit. -/
theorem widthMoment_nonneg (hf : DecreasingProfile f) (hw : 0 < w) (hz : 0 < z)
    (hv : 0 < v) : 0 ≤ widthMoment f v w z := by
  have h := hf.convolve hz
  let g := fun u : ℝ => u * box z f (v-u)
  have hg : Continuous g := continuous_id.mul (h.cont.comp (continuous_const.sub continuous_id))
  have hr : Continuous (fun x => g (-x)) := hg.comp continuous_id.neg
  have he : widthMoment f v w z = ∫ u in (0:ℝ)..w, g (-u)+g u := by
    rw [intervalIntegral.integral_add (hr.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      intervalIntegral.integral_comp_neg g, neg_zero,
      intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    rfl
  rw [he]
  apply intervalIntegral.integral_nonneg hw.le
  intro u hu
  have h₁ : box z f (v+u) ≤ box z f (v-u) := by
    rw [← h.abs_eq (v-u)]
    exact h.strict.antitoneOn (abs_nonneg (v-u)) (add_nonneg hv.le hu.1)
      (abs_le.mpr ⟨by linarith, by linarith [hu.1]⟩)
  change 0 ≤ g (-u)+g u
  unfold g
  rw [sub_neg_eq_add, neg_mul]
  linarith only [mul_le_mul_of_nonneg_left h₁ hu.1]

theorem widthMean_nonneg (hf : DecreasingProfile f) (hw : 0 < w) (hz : 0 < z)
    (hv : 0 < v) : 0 ≤ widthMean f v w z :=
  div_nonneg (widthMoment_nonneg hf hw hz hv) (totalWidth_pos hf hw hz v).le

private theorem rectangle_cc {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (g : ℝ → ℝ → ℝ) :
    (∫ x in -a..a, ∫ y in -b..b, g x y) =
    ∫ x in Icc (-a) a, ∫ y in Icc (-b) b, g x y := by
  simp_rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    intervalIntegral.integral_of_le (by linarith : -b ≤ b),
    integral_Icc_eq_integral_Ioc]

private theorem rectangle_moment (f : ℝ → ℝ) (hw : 0 < w) (hz : 0 < z) (v : ℝ) :
    (∫ u in Icc (-w) w, ∫ r in Icc (-z) z, u * f (v-u-r)) = widthMoment f v w z := by
  rw [← rectangle_cc hw hz (fun u r => u * f (v-u-r))]
  unfold widthMoment
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left f,
    sub_neg_eq_add, box]

/-- Subtracting the two first moments gives the signed kernel integral. -/
theorem signedWidth_eq (hf : Continuous f) (hw : 0 < w) (hz : 0 < z) (v : ℝ) :
    signedWidth f v w z = widthMoment f v w z - widthMoment f v z w := by
  let A := Icc (-w) w
  let B := Icc (-z) z
  let g := fun p : ℝ × ℝ => f (v-p.1-p.2)
  let a := fun p : ℝ × ℝ => p.1*g p
  let b := fun p : ℝ × ℝ => p.2*g p
  let μ := (volume.restrict A).prod (volume.restrict B)
  have hg : Continuous g := hf.comp ((continuous_const.sub continuous_fst).sub continuous_snd)
  have hi (d : ℝ × ℝ → ℝ) (hd : Continuous d) : Integrable d μ := by
    unfold μ
    rw [Measure.prod_restrict]
    exact hd.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have ha := hi a (continuous_fst.mul hg)
  have hb := hi b (continuous_snd.mul hg)
  have hswap : (∫ u in A, ∫ r in B, b (u,r)) = ∫ r in B, ∫ u in A, b (u,r) :=
    integral_integral_swap (f := fun u r => b (u,r)) hb
  have he : (∫ r in B, ∫ u in A, b (u,r)) = widthMoment f v z w := by
    have eq : (fun r u => b (u,r)) = fun r u => r * f (v-r-u) := by
      funext r u
      change r*f (v-u-r) = _
      rw [show v-u-r = v-r-u by ring]
    exact (congrArg (fun k : ℝ → ℝ → ℝ => ∫ r in B, ∫ u in A, k r u) eq).trans
      (rectangle_moment f hz hw v)
  calc
    _ = ∫ u in A, ∫ r in B, a (u,r)-b (u,r) := by
      unfold signedWidth
      rw [rectangle_cc hw hz]
      simp only [a,b,g,sub_mul,A,B]
    _ = (∫ u in A, ∫ r in B, a (u,r)) - ∫ u in A, ∫ r in B, b (u,r) := by
      exact integral_integral_sub (μ := volume.restrict A) (ν := volume.restrict B) ha hb
    _ = _ := by
      rw [hswap, he]
      exact congrArg (fun x => x-widthMoment f v z w) (rectangle_moment f hw hz v)

theorem signedWidth_mean_difference (hf : Continuous f) (hw : 0 < w) (hz : 0 < z)
    (v : ℝ) (hT : 0 < totalWidth f v w z) :
    signedWidth f v w z = totalWidth f v w z * (widthMean f v w z - widthMean f v z w) := by
  unfold widthMean
  rw [signedWidth_eq hf hw hz,totalWidth_swap hf v z w,mul_sub,mul_div_cancel₀ _ hT.ne',
    mul_div_cancel₀ _ hT.ne']

theorem signedMean_eq (hf : Continuous f) (hw : 0 < w) (hz : 0 < z) (v : ℝ) :
    signedWidth f v w z / totalWidth f v w z =
    widthMean f v w z - widthMean f v z w := by
  unfold widthMean
  rw [signedWidth_eq hf hw hz, sub_div, totalWidth_swap hf v z w]

private theorem choose_auxiliary {ts : List ℝ} (hv : 0 < v)
    (hp : ∀ x ∈ ts, 0 < x) (hmax : ∀ x ∈ ts, x ≤ v) :
    ∃ t : ℝ, t ≤ v ∧ (∀ x ∈ ts, x ≤ t) ∧ (t = 0 ∨ t ∈ ts) := by
  induction ts with
  | nil => exact ⟨0,hv.le,by simp,Or.inl rfl⟩
  | cons x xs ih =>
    obtain ⟨t,ht,hbound,hmem⟩ := ih (fun a ha => hp a (by simp [ha]))
      (fun a ha => hmax a (by simp [ha]))
    rcases le_total t x with h | h
    · refine ⟨x,hmax x (by simp),?_,Or.inr (by simp)⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_rfl
      · exact (hbound a ha).trans h
    · refine ⟨t,ht,?_,hmem.imp_right (fun he => by simp [he])⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h
      · exact hbound a ha

/-- Lemma 3.6 with the largest y-coordinate v exposed. All three derivatives
refer to the original, symmetric function H of the list of widths. -/
theorem radial_largest {R c v w z : ℝ} {k : ℕ} {ts : List ℝ}
    (hR : 0 < R) (hc : 0 < c) (hk : 2 ≤ k) (he : Even k)
    (hp : ∀ x ∈ ts, 0 < x) (hmax : ∀ x ∈ ts, x ≤ v)
    (hz : 0 < z) (hw : z < w) (hv : 0 < v) :
    let f := radialMarginal R c k;
    -(widthMean (boxes ts f) v w z * max (-deriv (fun x => originH f (x :: w :: z :: ts)) v) 0) ≤
      z * deriv (fun x => originH f (v :: w :: x :: ts)) z -
      w * deriv (fun x => originH f (v :: x :: z :: ts)) w := by
  let F := boxes ts (radialMarginal R c k)
  have hf : DecreasingProfile F := radial_profile hR hc hk he hp
  have hs : Smooth2 F := (radial_smooth hR hk he c).iterate ts
  have hw' := hz.trans hw
  obtain ⟨t,htv,ht,hm⟩ := choose_auxiliary hv hp hmax
  have hT := totalWidth_pos hf hw' hz v
  have hx := radial_transfer hR hc hk he hp ht hm hz hw hv htv hT
  have eq (a b d : ℝ) :
      originH (radialMarginal R c k) (a :: b :: d :: ts) = widthH F a b d :=
    originH_rectangle (f := radialMarginal R c k) (ts := ts) hs hf.even a b d
  dsimp only
  simp_rw [eq]
  change 0 ≤ z * deriv (fun x => widthH F v w x) z - w * deriv (fun x => widthH F v x z) w +
    max (-deriv (fun x => widthH F x w z) v) 0 * (signedWidth F v w z / totalWidth F v w z) at hx
  rw [signedWidth_mean_difference hf.cont hw' hz v hT,
    mul_div_cancel_left₀ _ hT.ne'] at hx
  have hmz := widthMean_nonneg hf hz hw' hv
  have hneg := mul_nonneg (le_max_right (-deriv (fun x => widthH F x w z) v) 0) hmz
  unfold F at *
  linarith only [hx,hneg]

end
end Lp.Width

