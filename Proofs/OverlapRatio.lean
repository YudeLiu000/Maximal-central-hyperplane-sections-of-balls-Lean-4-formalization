import MaximalSections
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The ratio of the overlap averages (Lemma 5.3)

The two inverse branches are defined on their actual closed intervals.
A chord argument for the inverse of the concave branch compares dilates
without differentiating the inverse at 1.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap
variable {q x y z s r : ℝ}

def b (q : ℝ) := (2:ℝ) ^ (1-q)
def diff (q z : ℝ) := (1+z)^q - (1-z)^q
def minus (q z : ℝ) := (2:ℝ)^(-q) * diff q z
def plus (q z : ℝ) := (2:ℝ)^(-q) * ((1+z)^q + (1-z)^q)

theorem b_gt (hq : q < 1) : 1 < b q := Real.one_lt_rpow (by norm_num) (by linarith)

@[simp] theorem minus_zero (q : ℝ) : minus q 0 = 0 := by simp [minus,diff]

@[simp] theorem plus_zero (q : ℝ) : plus q 0 = b q := by
  rw [plus,add_zero,sub_zero,Real.one_rpow,b,sub_eq_add_neg,
    Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  ring

theorem plus_one (hq : 0 < q) : plus q 1 = 1 := by
  rw [plus, sub_self, Real.zero_rpow hq.ne', add_zero, one_add_one_eq_two,
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2), neg_add_cancel, Real.rpow_zero]

theorem minus_one (hq : 0 < q) : minus q 1 = 1 := by
  rw [minus,diff,sub_self,Real.zero_rpow hq.ne',sub_zero,one_add_one_eq_two,
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2), neg_add_cancel, Real.rpow_zero]

theorem diff_cont (hq : 0 < q) : Continuous (diff q) :=
  ((Real.continuous_rpow_const hq.le).comp (continuous_const.add continuous_id)).sub
    ((Real.continuous_rpow_const hq.le).comp (continuous_const.sub continuous_id))

theorem minus_cont (hq : 0 < q) : Continuous (minus q) :=
  continuous_const.mul (diff_cont hq)

theorem plus_cont (hq : 0 < q) : Continuous (plus q) :=
  continuous_const.mul (((Real.continuous_rpow_const hq.le).comp
    (continuous_const.add continuous_id)).add
    ((Real.continuous_rpow_const hq.le).comp (continuous_const.sub continuous_id)))

theorem minus_incr (hq : 0 < q) : StrictMonoOn (minus q) (Icc 0 1) := by
  intro u hu v hv huv
  apply mul_lt_mul_of_pos_left _ (by positivity)
  unfold diff
  exact sub_lt_sub
    (Real.rpow_lt_rpow (by linarith [hu.1]) (by linarith) hq)
    (Real.rpow_lt_rpow (by linarith [hv.2]) (by linarith) hq)

theorem plus_decr (hq : 0 < q) (hq' : q < 1) : StrictAntiOn (plus q) (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (plus_cont hq).continuousOn
  intro u hu
  rw [interior_Icc] at hu
  have h₁ : 0 < 1-u := sub_pos.mpr hu.2
  have h₂ : 1-u < 1+u := by linarith [hu.1]
  have h := ((((hasDerivAt_id' u).const_add 1).rpow_const (p := q)
    (Or.inl (h₁.trans h₂).ne')).add
    (((hasDerivAt_id' u).const_sub 1).rpow_const (p := q) (Or.inl h₁.ne'))).const_mul
      ((2:ℝ)^(-q))
  rw [show deriv (plus q) u = _ from h.deriv]
  have hlt := Real.rpow_lt_rpow_of_neg h₁ h₂ (sub_neg.mpr hq')
  exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith [mul_lt_mul_of_pos_left hlt hq])

theorem plus_concave (hq : 0 < q) (hq' : q < 1) : ConcaveOn ℝ (Icc 0 1) (plus q) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro u hu v hv a c ha hc hac
  have hp := Real.concaveOn_rpow hq.le hq'.le
  have h₁ := hp.2 (show 1+u ∈ Ici (0:ℝ) from by rw [mem_Ici]; linarith [hu.1])
    (show 1+v ∈ Ici (0:ℝ) from by rw [mem_Ici]; linarith [hv.1]) ha hc hac
  have h₂ := hp.2 (show 1-u ∈ Ici (0:ℝ) from sub_nonneg.mpr hu.2)
    (show 1-v ∈ Ici (0:ℝ) from sub_nonneg.mpr hv.2) ha hc hac
  simp only [smul_eq_mul] at h₁ h₂ ⊢
  rw [show a*(1+u)+c*(1+v) = 1+(a*u+c*v) by linarith] at h₁
  rw [show a*(1-u)+c*(1-v) = 1-(a*u+c*v) by linarith] at h₂
  unfold plus
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by positivity : 0 ≤ (2:ℝ)^(-q))]

/-- Strict convexity holds up to both endpoints even though the derivative
is unbounded at the right endpoint. -/
theorem diff_convex (hq : 0 < q) (hq' : q < 1) :
    StrictConvexOn ℝ (Icc 0 1) (diff q) := by
  apply strictConvexOn_of_deriv2_pos (convex_Icc _ _) (diff_cont hq).continuousOn
  intro u hu
  rw [interior_Icc] at hu
  have h₁ : 0 < 1-u := sub_pos.mpr hu.2
  have h₂ : 1-u < 1+u := by linarith [hu.1]
  have hd : deriv (diff q) =ᶠ[𝓝 u] fun v => q*((1+v)^(q-1)+(1-v)^(q-1)) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    have ha : 0 < 1+v := by linarith [hv.1]
    have hb : 0 < 1-v := sub_pos.mpr hv.2
    have h := (((hasDerivAt_id' v).const_add 1).rpow_const (p := q) (Or.inl ha.ne')).sub
      (((hasDerivAt_id' v).const_sub 1).rpow_const (p := q) (Or.inl hb.ne'))
    exact h.deriv.trans (by ring)
  have he := ((((hasDerivAt_id' u).const_add 1).rpow_const (p := q-1)
    (Or.inl (h₁.trans h₂).ne')).add
    (((hasDerivAt_id' u).const_sub 1).rpow_const (p := q-1) (Or.inl h₁.ne'))).const_mul q
  change 0 < deriv (deriv (diff q)) u
  rw [hd.deriv_eq, show deriv (fun v => q*((1+v)^(q-1)+(1-v)^(q-1))) u = _ from he.deriv]
  have hl := Real.rpow_lt_rpow_of_neg h₁ h₂ (by linarith : q-1-1 < 0)
  exact mul_pos hq (by nlinarith [mul_lt_mul_of_neg_left hl (sub_neg.mpr hq')])

theorem diff_slope (hq : 0 < q) (hq' : q < 1) :
    StrictMonoOn (fun z => diff q z / z) (Ioc 0 1) := by
  intro u hu v hv huv
  have ha : 0 < u/v := div_pos hu.1 hv.1
  have hb : 0 < 1-u/v := sub_pos.mpr ((div_lt_one hv.1).mpr huv)
  have hh := (diff_convex hq hq').2 (show v ∈ Icc 0 1 from ⟨hv.1.le,hv.2⟩)
    (left_mem_Icc.mpr zero_le_one) hv.1.ne' ha hb (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
    div_mul_cancel₀ _ hv.1.ne', show diff q 0 = 0 by simp [diff], mul_zero,add_zero] at hh
  rw [div_lt_div_iff₀ hu.1 hv.1]
  rw [div_mul_eq_mul_div, lt_div_iff₀ hv.1] at hh
  linarith


/-- The restrictions to [0,1] and [1,b] are inverse branches. Outside
these intervals the arguments of invFunOn are clamped to their endpoints. -/
def left (q v : ℝ) :=
  Function.invFunOn (minus q) (Icc 0 1) (max 0 (min v 1))
def right (q v : ℝ) :=
  Function.invFunOn (plus q) (Icc 0 1) (max 1 (min v (b q)))

def L (q v : ℝ) := if v ≤ 1 then left q v else right q v
def N (q v : ℝ) := if v ≤ 1 then plus q (left q v) else minus q (right q v)
def M (q v : ℝ) := if v = 0 then 1/(b q*q) else L q v/v

theorem left_spec (hq : 0 < q) (v : ℝ) :
    left q v ∈ Icc 0 1 ∧ minus q (left q v) = max 0 (min v 1) := by
  apply Function.invFunOn_pos
  apply intermediate_value_Icc zero_le_one (minus_cont hq).continuousOn
  rw [minus_zero, minus_one hq]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem right_spec (hq : 0 < q) (hq' : q < 1) (v : ℝ) :
    right q v ∈ Icc 0 1 ∧ plus q (right q v) = max 1 (min v (b q)) := by
  apply Function.invFunOn_pos
  apply intermediate_value_Icc' zero_le_one (plus_cont hq).continuousOn
  rw [plus_zero, plus_one hq]
  exact ⟨le_max_left _ _, max_le (b_gt hq').le (min_le_right _ _)⟩

theorem left_mono (hq : 0 < q) : Monotone (left q) := by
  intro u v huv
  rw [← (minus_incr hq).le_iff_le (left_spec hq u).1 (left_spec hq v).1,
    (left_spec hq u).2, (left_spec hq v).2]
  exact max_le_max le_rfl (min_le_min huv le_rfl)

theorem right_anti (hq : 0 < q) (hq' : q < 1) : Antitone (right q) := by
  intro u v huv
  rw [← (plus_decr hq hq').le_iff_ge (right_spec hq hq' u).1 (right_spec hq hq' v).1,
    (right_spec hq hq' u).2, (right_spec hq hq' v).2]
  exact max_le_max le_rfl (min_le_min huv le_rfl)

theorem left_one (hq : 0 < q) : left q 1 = 1 :=
  (minus_incr hq).injOn (left_spec hq 1).1 (right_mem_Icc.mpr zero_le_one)
    (by rw [(left_spec hq 1).2, minus_one hq]; norm_num)

theorem right_one (hq : 0 < q) (hq' : q < 1) : right q 1 = 1 :=
  (plus_decr hq hq').injOn (right_spec hq hq' 1).1 (right_mem_Icc.mpr zero_le_one)
    (by rw [(right_spec hq hq' 1).2, plus_one hq, min_eq_left (b_gt hq').le, max_self])

theorem lower (hq : 0 < q) (hx : x ∈ Icc (0:ℝ) 1) :
    L q x ∈ Icc 0 1 ∧ minus q (L q x) = x ∧ N q x = plus q (L q x) := by
  rw [L,N,if_pos hx.2,if_pos hx.2]
  exact ⟨(left_spec hq x).1,by rw [(left_spec hq x).2,min_eq_left hx.2,max_eq_right hx.1],rfl⟩

theorem upper (hq : 0 < q) (hq' : q < 1) (hx : x ∈ Icc 1 (b q)) :
    L q x ∈ Icc 0 1 ∧ plus q (L q x) = x ∧ N q x = minus q (L q x) := by
  rcases hx.1.eq_or_lt with he|he
  · subst x
    simp [L,N,left_one hq,plus_one hq,minus_one hq]
  rw [L,N,if_neg he.not_ge,if_neg he.not_ge]
  exact ⟨(right_spec hq hq' x).1,
    by rw [(right_spec hq hq' x).2,min_eq_left hx.2,max_eq_right hx.1],rfl⟩

theorem vanish (hq : 0 < q) (hq' : q < 1) (hx : b q ≤ x) :
    L q x = 0 ∧ N q x = 0 := by
  have h : right q x = 0 := (plus_decr hq hq').injOn (right_spec hq hq' x).1
    (left_mem_Icc.mpr zero_le_one)
    (by rw [(right_spec hq hq' x).2,plus_zero,min_eq_right hx,max_eq_right (b_gt hq').le])
  simp [N,L,not_le.mpr ((b_gt hq').trans_le hx),h]

theorem L_decr (hq : 0 < q) (hq' : q < 1) : StrictAntiOn (L q) (Icc 1 (b q)) := by
  intro u hu v hv huv
  rw [← (plus_decr hq hq').lt_iff_gt (upper hq hq' hu).1 (upper hq hq' hv).1,
    (upper hq hq' hu).2.1, (upper hq hq' hv).2.1]
  exact huv

theorem L_incr (hq : 0 < q) : StrictMonoOn (L q) (Icc 0 1) := by
  intro u hu v hv huv
  rw [← (minus_incr hq).lt_iff_lt (lower hq hu).1 (lower hq hv).1,
    (lower hq hu).2.1, (lower hq hv).2.1]
  exact huv

theorem L_bounds (hq : 0 < q) (hq' : q < 1) (v : ℝ) : L q v ∈ Icc 0 1 := by
  unfold L
  split
  · exact (left_spec hq v).1
  exact (right_spec hq hq' v).1

theorem L_pos (hq : 0 < q) (hq' : q < 1) (hx : x ∈ Ioo 0 (b q)) : 0 < L q x := by
  refine lt_of_le_of_ne (L_bounds hq hq' x).1 ?_
  intro he
  rcases le_total x 1 with h|h
  · have ha := (lower hq ⟨hx.1.le,h⟩).2.1
    rw [← he,minus_zero] at ha
    exact hx.1.ne ha
  have ha := (upper hq hq' ⟨h,hx.2.le⟩).2.1
  rw [← he,plus_zero] at ha
  exact hx.2.ne' ha

theorem N_bounds (hq : 0 < q) (hq' : q < 1) (v : ℝ) : N q v ∈ Icc 0 (b q) := by
  unfold N
  split
  · have h := (left_spec hq v).1
    have ha := (plus_decr hq hq').antitoneOn h (right_mem_Icc.mpr zero_le_one) h.2
    have hb := (plus_decr hq hq').antitoneOn (left_mem_Icc.mpr zero_le_one) h h.1
    rw [plus_one hq] at ha
    rw [plus_zero] at hb
    exact ⟨zero_le_one.trans ha,hb⟩
  have h := (right_spec hq hq' v).1
  have ha := (minus_incr hq).monotoneOn (left_mem_Icc.mpr zero_le_one) h h.1
  have hb := (minus_incr hq).monotoneOn h (right_mem_Icc.mpr zero_le_one) h.2
  rw [minus_zero] at ha
  rw [minus_one hq] at hb
  exact ⟨ha,hb.trans (b_gt hq').le⟩

theorem N_pos (hq : 0 < q) (hq' : q < 1) (hx : x ∈ Ico 1 (b q)) : 0 < N q x := by
  have hp := L_pos hq hq' ⟨zero_lt_one.trans_le hx.1,hx.2⟩
  rw [(upper hq hq' ⟨hx.1,hx.2.le⟩).2.2, ← minus_zero q]
  exact minus_incr hq (left_mem_Icc.mpr zero_le_one) (L_bounds hq hq' x) hp

theorem M_pos (hq : 0 < q) (hq' : q < 1) (hx : x ∈ Ioo 0 (b q)) : 0 < M q x := by
  rw [M, if_neg hx.1.ne']
  exact div_pos (L_pos hq hq' hx) hx.1


theorem L_concave (hq : 0 < q) (hq' : q < 1) : ConcaveOn ℝ (Icc 1 (b q)) (L q) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro u hu v hv a c ha hc hac
  have ht := convex_Icc (𝕜 := ℝ) _ _ hu hv ha hc hac
  have hw := convex_Icc (𝕜 := ℝ) _ _ (L_bounds hq hq' u) (L_bounds hq hq' v) ha hc hac
  rw [← (plus_decr hq hq').le_iff_ge (upper hq hq' ht).1 hw,(upper hq hq' ht).2.1]
  have hh := (plus_concave hq hq').2 (L_bounds hq hq' u) (L_bounds hq hq' v) ha hc hac
  rwa [(upper hq hq' hu).2.1,(upper hq hq' hv).2.1] at hh

theorem chord (hq : 0 < q) (hq' : q < 1) {a t : ℝ} (ha : 1 ≤ a) (hy : y ≤ b q)
    (hay : a < y) (hat : a ≤ t) (hty : t ≤ y) :
    (y-t)*L q a + (t-a)*L q y ≤ (y-a)*L q t := by
  have h := sub_pos.mpr hay
  have hh := (L_concave hq hq').2 (show a ∈ Icc 1 (b q) from ⟨ha,hay.le.trans hy⟩)
    (show y ∈ Icc 1 (b q) from ⟨ha.trans hay.le,hy⟩)
    (div_nonneg (sub_nonneg.mpr hty) h.le) (div_nonneg (sub_nonneg.mpr hat) h.le)
    (by rw [← add_div, show y-t+(t-a) = y-a by ring, div_self h.ne'])
  simp only [smul_eq_mul] at hh
  rw [show (y-t)/(y-a)*a+(t-a)/(y-a)*y = t by field_simp; ring] at hh
  field_simp at hh
  linarith only [hh]

/-- Earlier increments on the decreasing branch lose more slowly.
The comparison remains strict if the scaled interval crosses the join. -/
theorem dilate_L (hq : 0 < q) (hq' : q < 1)
    (hx : 1 ≤ x) (hxy : x < y) (hy : y < b q) (hs : s ∈ Ioo (0:ℝ) 1) :
    L q (x*s) * L q y < L q (y*s) * L q x := by
  have hx₀ := zero_lt_one.trans_le hx
  have hy₀ := hx₀.trans hxy
  have hxs := mul_lt_of_lt_one_right hx₀ hs.2
  have hys := mul_lt_of_lt_one_right hy₀ hs.2
  have hst := mul_lt_mul_of_pos_right hxy hs.1
  have hx' : x ∈ Icc 1 (b q) := ⟨hx,(hxy.trans hy).le⟩
  have hy' : y ∈ Icc 1 (b q) := ⟨hx.trans hxy.le,hy.le⟩
  have hxL := L_pos hq hq' ⟨hx₀,hxy.trans hy⟩
  have hyL := L_pos hq hq' ⟨hy₀,hy⟩
  have hdec := L_decr hq hq' hx' hy' hxy
  rcases le_or_gt (y*s) 1 with hh|hh
  · have hl := L_incr hq ⟨(mul_pos hx₀ hs.1).le,hst.le.trans hh⟩
      ⟨(mul_pos hy₀ hs.1).le,hh⟩ hst
    exact (mul_lt_mul_of_pos_right hl hyL).trans
      (mul_lt_mul_of_pos_left hdec (L_pos hq hq' ⟨mul_pos hy₀ hs.1,hys.trans hy⟩))
  let a := max 1 (x*s)
  have ha : 1 ≤ a := le_max_left _ _
  have hax : a ≤ x := max_le hx hxs.le
  have has : a < y*s := max_lt hh hst
  have hay := hax.trans_lt hxy
  have ha' : a ∈ Icc 1 (b q) := ⟨ha,(hay.trans hy).le⟩
  have hl : L q (x*s) ≤ L q a := by
    rcases le_total (x*s) 1 with hc|hc
    · rw [show a = 1 from max_eq_left hc]
      exact (L_incr hq).monotoneOn ⟨(mul_pos hx₀ hs.1).le,hc⟩
        (right_mem_Icc.mpr zero_le_one) hc
    rw [show a = x*s from max_eq_right hc]
  have hdx := (L_decr hq hq').antitoneOn ha' hx' hax
  have hda := L_decr hq hq' ha' hy' hay
  have he : 0 < a+y-(x+y*s) := by
    have : x*s ≤ a := le_max_right _ _
    nlinarith only [this, mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hs.2)]
  have hsum : L q a + L q y < L q (y*s) + L q x := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hay.le)
    linarith only [chord hq hq' ha hy.le hay hax hxy.le,
      chord hq hq' ha hy.le hay has.le hys.le, mul_pos he (sub_pos.mpr hda)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hl hyL.le)
  nlinarith only [mul_lt_mul_of_pos_right hsum hxL,
    mul_nonneg (sub_nonneg.mpr hdx) (sub_nonneg.mpr hdec.le)]

theorem dilate_M (hq : 0 < q) (hq' : q < 1)
    (hx : 1 ≤ x) (hxy : x < y) (hy : y < b q) (hs : s ∈ Ioo (0:ℝ) 1) :
    M q (x*s) * M q y < M q (y*s) * M q x := by
  have hx' := zero_lt_one.trans_le hx
  have hy' := hx'.trans hxy
  have hs' := hs.1
  simp only [M, if_neg hx'.ne',if_neg hy'.ne',
    if_neg (mul_pos hx' hs').ne',if_neg (mul_pos hy' hs').ne']
  field_simp
  simpa only [mul_comm s y] using dilate_L hq hq' hx hxy hy hs

theorem NM_identity (hq : 0 < q) (hq' : q < 1) (hx : x ∈ Ico 1 (b q)) :
    N q x / M q x = ((2:ℝ)^(-q))^2 * (diff (2*q) (L q x) / L q x) := by
  have hx' := zero_lt_one.trans_le hx.1
  have ha := upper hq hq' (show x ∈ Icc 1 (b q) from ⟨hx.1,hx.2.le⟩)
  have hp := L_pos hq hq' ⟨hx',hx.2⟩
  rw [M,if_neg hx'.ne', div_div_eq_mul_div, ha.2.2]
  conv_lhs => arg 1; arg 2; rw [← ha.2.1]
  have h₁ : 0 ≤ 1+L q x := by linarith
  have h₂ : 0 ≤ 1-L q x := sub_nonneg.mpr ha.1.2
  unfold minus plus diff
  rw [two_mul, Real.rpow_add' h₁ (by linarith : q+q ≠ 0),
    Real.rpow_add' h₂ (by linarith : q+q ≠ 0)]
  ring

theorem NM_decr (hq : 0 < q) (hq' : q < 1/2) :
    StrictAntiOn (fun x => N q x / M q x) (Ico 1 (b q)) := by
  have hq₁ : q < 1 := by linarith
  intro u hu v hv huv
  change N q v / M q v < N q u / M q u
  rw [NM_identity hq hq₁ hu, NM_identity hq hq₁ hv]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have hL (t) (ht : t ∈ Ico 1 (b q)) : L q t ∈ Ioc 0 1 :=
    ⟨L_pos hq hq₁ ⟨zero_lt_one.trans_le ht.1,ht.2⟩, (L_bounds hq hq₁ t).2⟩
  exact diff_slope (by linarith : 0 < 2*q) (by linarith) (hL v hv) (hL u hu)
    (L_decr hq hq₁ ⟨hu.1,hu.2.le⟩ ⟨hv.1,hv.2.le⟩ huv)


/-- Comparison of the dilated numerator, including the cutoff. -/
theorem dilate_N (hq : 0 < q) (hq' : q < 1/2)
    (hx : 1 ≤ x) (hxy : x < y) (hy : y < b q) (hs : s ∈ Ioo (0:ℝ) 1) :
    N q (y/s) * M q x ≤ N q (x/s) * M q y := by
  have hq₁ : q < 1 := by linarith
  have hx₀ := zero_lt_one.trans_le hx
  have hy₀ := hx₀.trans hxy
  have hmy := M_pos hq hq₁ ⟨hy₀,hy⟩
  rcases le_or_gt (b q) (y/s) with ht|ht
  · rw [(vanish hq hq₁ ht).2, zero_mul]
    exact mul_nonneg (N_bounds hq hq₁ _).1 hmy.le
  have hxs := hx.trans (le_div_self hx₀.le hs.1 hs.2.le)
  have hst := div_lt_div_of_pos_right hxy hs.1
  have ht₁ : x/s ∈ Ico 1 (b q) := ⟨hxs,hst.trans ht⟩
  have ht₂ : y/s ∈ Ico 1 (b q) := ⟨hxs.trans hst.le, ht⟩
  have h₁ := M_pos hq hq₁ ⟨div_pos hx₀ hs.1,ht₁.2⟩
  have h₂ := M_pos hq hq₁ ⟨div_pos hy₀ hs.1,ht⟩
  have hm := dilate_M hq hq₁ hxs hst ht hs
  rw [div_mul_cancel₀ _ hs.1.ne',div_mul_cancel₀ _ hs.1.ne'] at hm
  have hn := (div_lt_div_iff₀ h₂ h₁).mp (NM_decr hq hq' ht₁ ht₂ hst)
  apply le_of_mul_le_mul_right _ h₁
  nlinarith only [mul_lt_mul_of_pos_right hn (M_pos hq hq₁ ⟨hx₀,hxy.trans hy⟩),
    mul_lt_mul_of_pos_left hm (N_pos hq hq₁ ht₁)]

/-! ## Beta averages and integrability at the two singular endpoints -/

def weight (q a z : ℝ) := (1-2*q) * (z^a * (1-z)^(-2*q))
def uTerm (q r z : ℝ) := weight q q z * N q (r/z^q)
def vTerm (q r z : ℝ) := 2*q * weight q (3*q-1) z * M q (r*z^q)
def U (q r : ℝ) := ∫ z in Ioo (0:ℝ) 1, uTerm q r z
def V (q r : ℝ) := ∫ z in Ioo (0:ℝ) 1, vTerm q r z

theorem N_meas (hq : 0 < q) (hq' : q < 1) : Measurable (N q) :=
  Measurable.ite measurableSet_Iic
    ((plus_cont hq).measurable.comp (left_mono hq).measurable)
    ((minus_cont hq).measurable.comp (right_anti hq hq').measurable)

theorem M_meas (hq : 0 < q) (hq' : q < 1) : Measurable (M q) := by
  have hl : Measurable (L q) :=
    Measurable.ite measurableSet_Iic (left_mono hq).measurable (right_anti hq hq').measurable
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (hl.div measurable_id)

theorem beta_integrable {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    IntegrableOn (fun z : ℝ => z^u * (1-z)^v) (Ioo 0 1) := by
  have hb := Complex.betaIntegral_convergent (u := (↑(u+1) : ℂ)) (v := (↑(v+1) : ℂ))
    (by simp; linarith) (by simp; linarith)
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hb
  apply hi.integrable.norm.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  change ‖(z:ℂ)^(↑(u+1)-(1:ℂ)) * (1-(z:ℂ))^(↑(v+1)-(1:ℂ))‖ = _
  rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_one,
    add_sub_cancel_right, add_sub_cancel_right, norm_mul, Complex.norm_cpow_real,
    Complex.norm_cpow_real, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hz.1, abs_of_pos (sub_pos.mpr hz.2)]

theorem weight_integrable (hq' : q < 1/2) {a : ℝ} (ha : -1 < a) :
    IntegrableOn (weight q a) (Ioo 0 1) :=
  (beta_integrable ha (by linarith : -1 < -2*q)).integrable.const_mul _

theorem weight_pos (hq' : q < 1/2) (a : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) :
    0 < weight q a z :=
  mul_pos (by linarith) (mul_pos (Real.rpow_pos_of_pos hz.1 _)
    (Real.rpow_pos_of_pos (sub_pos.mpr hz.2) _))


theorem u_bound (hq : 0 < q) (hq' : q < 1/2) (r : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) :
    ‖uTerm q r z‖ ≤ weight q q z * b q := by
  have hq₁ : q < 1 := by linarith
  have hw' := weight_pos hq' q hz
  have hn := N_bounds hq hq₁ (r/z^q)
  change ‖weight q q z * N q (r/z^q)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw'.le hn.1)]
  exact mul_le_mul_of_nonneg_left hn.2 hw'.le

theorem u_integrable (hq : 0 < q) (hq' : q < 1/2) (r : ℝ) :
    IntegrableOn (uTerm q r) (Ioo 0 1) := by
  have hq₁ : q < 1 := by linarith
  have hw := (weight_integrable hq' (by linarith : -1 < q)).integrable
  have hm : Measurable (fun z : ℝ => N q (r/z^q)) :=
    (N_meas hq hq₁).comp (by fun_prop : Measurable (fun z : ℝ => r/z^q))
  apply (hw.mul_const (b q)).mono' (hw.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact u_bound hq hq' r hz

theorem v_bound (hq : 0 < q) (hq' : q < 1/2) (hr : 0 < r) (hz : z ∈ Ioo (0:ℝ) 1) :
    ‖vTerm q r z‖ ≤ 2*q/r * weight q (2*q-1) z := by
  have hq₁ : q < 1 := by linarith
  have hw' := weight_pos hq' (3*q-1) hz
  have hp := Real.rpow_pos_of_pos hz.1 q
  have hl := L_bounds hq hq₁ (r*z^q)
  change ‖2*q * weight q (3*q-1) z * M q (r*z^q)‖ ≤ 2*q/r * weight q (2*q-1) z
  rw [M, if_neg (mul_pos hr hp).ne', Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) (div_nonneg hl.1 (mul_pos hr hp).le))]
  have he : weight q (3*q-1) z = weight q (2*q-1) z * z^q := by
    unfold weight
    rw [show 3*q-1 = 2*q-1+q by ring, Real.rpow_add hz.1]
    ring
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl.2
    (mul_pos hr hp).le) (by positivity))
  rw [he]
  exact le_of_eq (by field_simp)

theorem v_integrable (hq : 0 < q) (hq' : q < 1/2) (hr : 0 < r) :
    IntegrableOn (vTerm q r) (Ioo 0 1) := by
  have hq₁ : q < 1 := by linarith
  have hi := (weight_integrable hq' (by linarith : -1 < 2*q-1)).integrable
  have hw := (weight_integrable hq' (by linarith : -1 < 3*q-1)).integrable
  have hm : Measurable (fun z : ℝ => M q (r*z^q)) :=
    (M_meas hq hq₁).comp (by fun_prop : Measurable (fun z : ℝ => r*z^q))
  apply (hi.const_mul (2*q/r)).mono'
    ((hw.const_mul (2*q)).aestronglyMeasurable.mul hm.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact v_bound hq hq' hr hz


theorem integral_positive {f : ℝ → ℝ} (hi : IntegrableOn f (Ioo 0 1))
    (hf : ∀ z ∈ Ioo (0:ℝ) 1, 0 ≤ f z) {a c : ℝ} (hac : a < c)
    (hsub : Ioo a c ⊆ Ioo (0:ℝ) 1) (hp : ∀ z ∈ Ioo a c, 0 < f z) :
    0 < ∫ z in Ioo (0:ℝ) 1, f z := by
  have hae : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact hf z hz
  rw [setIntegral_pos_iff_support_of_nonneg_ae hae hi]
  apply ((isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hac))).trans_le
  exact measure_mono fun z hz => ⟨(hp z hz).ne',hsub hz⟩

theorem pow_unit (hq : 0 < q) (hz : z ∈ Ioo (0:ℝ) 1) : z^q ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos hz.1 _, Real.rpow_lt_one hz.1.le hz.2 hq⟩

theorem U_pos (hq : 0 < q) (hq' : q < 1/2) (hr : r ∈ Ico 1 (b q)) : 0 < U q r := by
  have hq₁ : q < 1 := by linarith
  have hb := zero_lt_one.trans (b_gt hq₁)
  have hr₀ := zero_lt_one.trans_le hr.1
  have ha := pow_unit (inv_pos.mpr hq)
    (show r/b q ∈ Ioo (0:ℝ) 1 from ⟨div_pos hr₀ hb,(div_lt_one hb).mpr hr.2⟩)
  refine integral_positive (u_integrable hq hq' r)
    (fun z hz => mul_nonneg (weight_pos hq' q hz).le (N_bounds hq hq₁ _).1)
    ha.2 (Ioo_subset_Ioo ha.1.le le_rfl) ?_
  intro z hz
  have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans hz.1,hz.2⟩
  have hp := pow_unit hq hz'
  have hlt := Real.rpow_lt_rpow ha.1.le hz.1 hq
  rw [Real.rpow_inv_rpow (div_pos hr₀ hb).le hq.ne'] at hlt
  refine mul_pos (weight_pos hq' q hz') (N_pos hq hq₁ ?_)
  exact ⟨hr.1.trans (le_div_self hr₀.le hp.1 hp.2.le),
    (div_lt_iff₀ hp.1).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hb).mp hlt)⟩

theorem V_pos (hq : 0 < q) (hq' : q < 1/2) (hr : 0 < r) : 0 < V q r := by
  have hq₁ : q < 1 := by linarith
  have hb := zero_lt_one.trans (b_gt hq₁)
  have ha : 0 < min 1 ((b q/r)^(q⁻¹)) := lt_min zero_lt_one (by positivity)
  refine integral_positive (v_integrable hq hq' hr) ?_ ha
    (Ioo_subset_Ioo le_rfl (min_le_left _ _)) ?_
  · intro z hz
    unfold vTerm
    have h := mul_pos hr (pow_unit hq hz).1
    rw [M,if_neg h.ne']
    exact mul_nonneg (mul_pos (by positivity) (weight_pos hq' _ hz)).le
      (div_nonneg (L_bounds hq hq₁ _).1 h.le)
  intro z hz
  have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨hz.1,(lt_min_iff.mp hz.2).1⟩
  have hl := Real.rpow_lt_rpow hz.1.le (lt_min_iff.mp hz.2).2 hq
  rw [Real.rpow_inv_rpow (div_pos hb hr).le hq.ne'] at hl
  refine mul_pos (mul_pos (by positivity) (weight_pos hq' _ hz')) (M_pos hq hq₁ ?_)
  exact ⟨mul_pos hr (pow_unit hq hz').1, by rw [mul_comm]; exact (lt_div_iff₀ hr).mp hl⟩

theorem U_vanish (hq : 0 < q) (hq' : q < 1/2) (hr : b q ≤ r) : U q r = 0 := by
  have hq₁ : q < 1 := by linarith
  have hr₀ := (zero_lt_one.trans (b_gt hq₁)).trans_le hr
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z hz
  have hp := pow_unit hq hz
  rw [uTerm, (vanish hq hq₁ (hr.trans (le_div_self hr₀.le hp.1 hp.2.le))).2, mul_zero]

theorem U_compare (hq : 0 < q) (hq' : q < 1/2)
    (hx : 1 ≤ x) (hxy : x < y) (hy : y < b q) :
    U q y * M q x ≤ U q x * M q y := by
  unfold U
  rw [← integral_mul_const, ← integral_mul_const]
  apply integral_mono_ae ((u_integrable hq hq' y).integrable.mul_const _)
    ((u_integrable hq hq' x).integrable.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  simp only [uTerm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (dilate_N hq hq' hx hxy hy (pow_unit hq hz))
    (weight_pos hq' q hz).le

theorem V_compare (hq : 0 < q) (hq' : q < 1/2)
    (hx : 1 ≤ x) (hxy : x < y) (hy : y < b q) :
    V q x * M q y < V q y * M q x := by
  have hx₀ := zero_lt_one.trans_le hx
  have hi := (v_integrable hq hq' hx₀).integrable.mul_const (M q y)
  have hj := (v_integrable hq hq' (hx₀.trans hxy)).integrable.mul_const (M q x)
  have hlt (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) :
      0 < vTerm q y z * M q x - vTerm q x z * M q y := by
    rw [sub_pos,vTerm,vTerm,mul_assoc (_ * weight _ _ _),mul_assoc (_ * weight _ _ _)]
    exact mul_lt_mul_of_pos_left (dilate_M hq (by linarith) hx hxy hy (pow_unit hq hz))
      (mul_pos (by positivity) (weight_pos hq' _ hz))
  rw [← sub_pos,V,V, ← integral_mul_const, ← integral_mul_const, ← integral_sub hj hi]
  exact integral_positive (hj.sub hi) (fun z hz => (hlt z hz).le) zero_lt_one
    (Subset.refl _) hlt

/-- Lemma 5.3 for the actual Beta(1,1-2q) averages. -/
theorem ratio (hq : 0 < q) (hq' : q < 1/2) :
    StrictAntiOn (fun r => U q r / V q r) (Ico 1 (b q)) := by
  intro u hu v hv huv
  have hu₀ := zero_lt_one.trans_le hu.1
  have hv₀ := zero_lt_one.trans_le hv.1
  have hmx := M_pos hq (by linarith) ⟨hu₀,hu.2⟩
  have hU := U_compare hq hq' hu.1 huv hv.2
  have hV := V_compare hq hq' hu.1 huv hv.2
  apply (div_lt_div_iff₀ (V_pos hq hq' hv₀) (V_pos hq hq' hu₀)).mpr
  apply lt_of_mul_lt_mul_right _ hmx.le
  linarith only [mul_le_mul_of_nonneg_right hU (V_pos hq hq' hu₀).le,
    mul_lt_mul_of_pos_right hV (U_pos hq hq' hu)]


/-! ## Continuity of the two averages -/

private theorem inverse_cont {f g : ℝ → ℝ} (hf : Continuous f) (hfi : InjOn f (Icc 0 1))
    (hg : ∀ x, g x ∈ Icc (0:ℝ) 1) (hcomp : Continuous (fun x => f (g x))) : Continuous g := by
  let F := fun x : Icc (0:ℝ) 1 => f (x:ℝ)
  have hc : Continuous F := hf.comp continuous_subtype_val
  have hi : Function.Injective F :=
    fun x y he => Subtype.ext (hfi x.property y.property he)
  let G := fun x => (⟨g x,hg x⟩ : Icc (0:ℝ) 1)
  have hg' : Continuous G := (hc.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr hcomp
  exact continuous_subtype_val.comp hg'

theorem left_cont (hq : 0 < q) : Continuous (left q) := by
  refine inverse_cont (minus_cont hq) (minus_incr hq).injOn (fun x => (left_spec hq x).1) ?_
  simp_rw [fun x => (left_spec hq x).2]
  fun_prop

theorem right_cont (hq : 0 < q) (hq' : q < 1) : Continuous (right q) := by
  refine inverse_cont (plus_cont hq) (plus_decr hq hq').injOn
    (fun x => (right_spec hq hq' x).1) ?_
  simp_rw [fun x => (right_spec hq hq' x).2]
  fun_prop

theorem L_cont (hq : 0 < q) (hq' : q < 1) : Continuous (L q) := by
  apply (left_cont hq).if_le (right_cont hq hq') continuous_id continuous_const
  intro x hx
  change x = 1 at hx
  rw [hx,left_one hq,right_one hq hq']

theorem N_cont (hq : 0 < q) (hq' : q < 1) : Continuous (N q) := by
  apply ((plus_cont hq).comp (left_cont hq)).if_le
    ((minus_cont hq).comp (right_cont hq hq')) continuous_id continuous_const
  intro x hx
  change x = 1 at hx
  simp [hx,left_one hq,right_one hq hq',plus_one hq,minus_one hq]

theorem M_cont (hq : 0 < q) (hq' : q < 1) (hr : 0 < r) : ContinuousAt (M q) r := by
  have hc : ContinuousAt (fun t => L q t/t) r :=
    (L_cont hq hq').continuousAt.div continuousAt_id hr.ne'
  apply hc.congr
  filter_upwards [Ioi_mem_nhds hr] with t ht
  rw [M,if_neg (ne_of_gt ht)]

theorem U_cont (hq : 0 < q) (hq' : q < 1/2) : Continuous (U q) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  refine continuousAt_of_dominated (μ := volume.restrict (Ioo (0:ℝ) 1)) (F := uTerm q)
    (Eventually.of_forall fun x => (u_integrable hq hq' x).integrable.aestronglyMeasurable)
    ?_ ((weight_integrable hq' (by linarith : -1 < q)).integrable.mul_const (b q)) ?_
  · apply Eventually.of_forall
    intro x
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact u_bound hq hq' x hz
  apply Eventually.of_forall
  intro z
  exact continuousAt_const.mul ((N_cont hq (by linarith)).continuousAt.comp
    (continuousAt_id.div_const _))

theorem V_cont (hq : 0 < q) (hq' : q < 1/2) (hr : 0 < r) : ContinuousAt (V q) r := by
  have he := Ioi_mem_nhds (show r/2 < r by linarith)
  have hr' : 0 < r/2 := by positivity
  refine continuousAt_of_dominated (μ := volume.restrict (Ioo (0:ℝ) 1)) (F := vTerm q)
    ?_ ?_ ((weight_integrable hq' (by linarith : -1 < 2*q-1)).integrable.const_mul
      (2*q/(r/2))) ?_
  · filter_upwards [he] with x hx
    exact (v_integrable hq hq' (hr'.trans hx)).integrable.aestronglyMeasurable
  · filter_upwards [he] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    apply (v_bound hq hq' (hr'.trans hx) hz).trans
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) hr' (le_of_lt hx)) (weight_pos hq' _ hz).le
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact continuousAt_const.mul
    ((M_cont hq (by linarith) (mul_pos hr (pow_unit hq hz).1)).comp (f := fun x => x*z^q)
      (continuousAt_id.mul continuousAt_const))

theorem difference_cont (hq : 0 < q) (hq' : q < 1/2) :
    ContinuousOn (fun r => U q r - V q r) (Ioi 0) :=
  fun _ hr => ((U_cont hq hq').continuousAt.sub (V_cont hq hq' hr)).continuousWithinAt


/-- Only the curvature comparison on (0,1) remains in the overlap hypotheses. -/
theorem data (hq : 0 < q) (hq' : q < 1/2)
    (h : ∀ r ∈ Ioo (0 : ℝ) 1, deriv (fun t => U q t - V q t) r = 0 →
      deriv (deriv (fun t => U q t - V q t)) r < 0) :
    Arc.OverlapData (U q) (V q) (b q) where
  cutoff := b_gt (by linarith)
  cont := difference_cont hq hq'
  pos := fun _ hr => V_pos hq hq' hr
  vanish := fun _ hr => U_vanish hq hq' hr
  ratio := ratio hq hq'
  critical := h

end Lp.Overlap
end

#print axioms Lp.Overlap.ratio
#print axioms Lp.Overlap.U_vanish
#print axioms Lp.Overlap.V_pos
#print axioms Lp.Overlap.data

