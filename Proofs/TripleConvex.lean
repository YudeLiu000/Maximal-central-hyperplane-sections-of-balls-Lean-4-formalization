import KDDelta
import TripleVelocity
import ProfileRec

/-! Section 3, lines 456–502. Closed interval indicators and the squared
positive parts of the eight corners. Then differentiate off the knots. -/
noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Lp.Triple
open Layers Curv
variable {a b c t r u v s z : ℝ}

def closedBox (a : ℝ) := (Icc (-a) a).indicator (fun _ => (1:ℝ))

def tripleBox (a b c r : ℝ) :=
  ∫ x, closedBox a (r-x) * (∫ y, closedBox b y * closedBox c (x-y))

private theorem away (x : ℝ) : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := by
  simp [ae_iff]

theorem closed_pair (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    (∫ x, closedBox b x * closedBox c (t-x)) = length b c t := by
  rw [← box_int hb hc]
  apply integral_congr_ae
  filter_upwards [away (-b), away b,
    away (t-c), away (t+c)] with x h₁ h₂ h₃ h₄
  have h : x ∈ Icc (-b) b ↔ |x| < b := by
    rw [mem_Icc,abs_lt]
    constructor
    · exact fun h => ⟨lt_of_le_of_ne h.1 h₁.symm, lt_of_le_of_ne h.2 h₂⟩
    exact fun h => ⟨h.1.le,h.2.le⟩
  have h' : t-x ∈ Icc (-c) c ↔ |t-x| < c := by
    rw [mem_Icc,abs_lt]
    constructor
    · intro h
      exact ⟨lt_of_le_of_ne h.1 (fun e => h₄ (by linarith)),lt_of_le_of_ne h.2 (fun e => h₃ (by linarith))⟩
    exact fun h => ⟨h.1.le,h.2.le⟩
  simp only [closedBox,indicator,h,h',box]

theorem tripleBox_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (r : ℝ) :
    tripleBox a b c r = ∫ x in (r-a)..(r+a), length b c x := by
  unfold tripleBox
  simp_rw [closed_pair hb hc]
  have he : (fun x => closedBox a (r-x) * length b c x) =
      (Icc (r-a) (r+a)).indicator (length b c) := by
    ext x
    have h : r-x ∈ Icc (-a) a ↔ x ∈ Icc (r-a) (r+a) := by
      simp only [mem_Icc]; constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    simp only [closedBox,indicator,h]
    split <;> simp
  rw [he,integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc]

private theorem sqplus_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0)^2) (2 * max x 0) x := by
  have hpos (x : ℝ) : HasDerivAt (fun t => t^2) (2*x) x := by
    simpa using (hasDerivAt_id' x).pow 2
  have he (x : ℝ) (hx : 0 ≤ x) : (max x 0)^2 = x^2 := by rw [max_eq_left hx]
  have he' (x : ℝ) (hx : x ≤ 0) : (max x 0)^2 = 0 := by rw [max_eq_right hx]; norm_num
  rcases lt_trichotomy 0 x with h|h|h
  · rw [max_eq_left h.le]
    exact (hpos x).congr_of_eventuallyEq
      ((eventually_gt_nhds h).mono fun t ht => he t ht.le)
  · subst x
    rw [max_self,mul_zero]
    have ha : HasDerivWithinAt (fun t : ℝ => (max t 0)^2) 0 (Ici 0) 0 := by
      have hd := hpos 0
      rw [mul_zero] at hd
      exact hd.hasDerivWithinAt.congr (fun t ht => he t ht) (he _ le_rfl)
    have hb : HasDerivWithinAt (fun t : ℝ => (max t 0)^2) 0 (Iic 0) 0 :=
      (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
        (fun t ht => he' t ht) (he' _ le_rfl)
    exact (ha.union hb).hasDerivAt (Eventually.of_forall fun t => le_total 0 t)
  rw [max_eq_right h.le,mul_zero]
  exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    ((eventually_lt_nhds h).mono fun t ht => he' t ht.le)

def posSq (x : ℝ) := max x 0 ^ 2

theorem value_sq (t x : ℝ) :
    HasDerivAt (fun u => -posSq (t-u)) (2*max (t-x) 0) x := by
  have hd := ((sqplus_deriv (t-x)).comp x ((hasDerivAt_id' x).const_sub t)).neg
  norm_num [Function.comp_def,posSq] at hd
  exact hd

/-- Area of the simplex slice with only the first cap imposed. -/
theorem capped_simplex (T a : ℝ) :
    2 * (∫ u in (0:ℝ)..2*a, max (T-u) 0) = posSq T - posSq (T-2*a) := by
  have hi : Continuous (fun u => 2 * max (T-u) 0) := by fun_prop
  rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => value_sq T t) (hi.intervalIntegrable _ _),sub_zero]
  ring

/-- At coordinate sum T, remove the regions above the second and third caps
and restore their intersection. The first coordinate still ranges over [0,2a]. -/
def capped_slice (a b c T : ℝ) :=
  ∫ u in (0:ℝ)..2*a, max (T-u) 0 - max (T-2*c-u) 0 -
    max (T-2*b-u) 0 + max (T-2*b-2*c-u) 0

theorem box_to_slice (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (r : ℝ) :
    tripleBox a b c r = capped_slice a b c (a+b+c-r) := by
  have ht : (∫ u in (0:ℝ)..2*a, length b c (u+(r-a))) =
      ∫ x in (r-a)..(r+a), length b c x := by
    rw [intervalIntegral.integral_comp_add_right, zero_add,show 2*a+(r-a)=r+a by ring]
  rw [tripleBox_integral ha hb hc,←ht,capped_slice]
  apply intervalIntegral.integral_congr
  intro x _
  unfold length
  ring_nf

theorem slice_inclusion_exclusion (a b c T : ℝ) :
    2 * capped_slice a b c T = (posSq T - posSq (T-2*a)) -
      (posSq (T-2*c) - posSq (T-2*c-2*a)) - (posSq (T-2*b) - posSq (T-2*b-2*a)) +
      (posSq (T-2*b-2*c) - posSq (T-2*b-2*c-2*a)) := by
  have hi (z : ℝ) : IntervalIntegrable (fun u => max (z-u) 0) volume 0 (2*a) :=
    (show Continuous (fun u => max (z-u) 0) by fun_prop).intervalIntegrable _ _
  rw [capped_slice,intervalIntegral.integral_add (((hi T).sub (hi (T-2*c))).sub
    (hi (T-2*b))) (hi (T-2*b-2*c)),intervalIntegral.integral_sub
    ((hi T).sub (hi (T-2*c))) (hi (T-2*b)),intervalIntegral.integral_sub (hi T) (hi (T-2*c))]
  simp only [mul_add,mul_sub,capped_simplex]

theorem length_integral (x y b c : ℝ) :
    2 * (∫ t in x..y, length b c t) =
      (posSq (b+c-x) - posSq (b-c-x) - posSq (-b+c-x) + posSq (-b-c-x)) -
      (posSq (b+c-y) - posSq (b-c-y) - posSq (-b+c-y) + posSq (-b-c-y)) := by
  have he : (∫ t in x..y, length b c t) =
      capped_slice ((y-x)/2) b c (b+c-x) := by
    have ht : (∫ u in (0:ℝ)..2*((y-x)/2), length b c (u+x)) =
        ∫ t in x..y, length b c t := by
      rw [intervalIntegral.integral_comp_add_right,zero_add,
        show 2*((y-x)/2)+x = y by ring]
    rw [← ht,capped_slice]
    apply intervalIntegral.integral_congr
    intro u _
    unfold length
    ring_nf
  rw [he,slice_inclusion_exclusion]
  ring_nf

/-- Inclusion–exclusion on the eight corners of the product of intervals. -/
theorem triple_formula_all (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (r : ℝ) :
    2 * tripleBox a b c r =
      posSq (a+b+c-r) - (posSq (b+c-a-r)+posSq (a+c-b-r)+posSq (a+b-c-r)) +
      (posSq (-(b+c-a)-r)+posSq (-(a+c-b)-r)+posSq (-(a+b-c)-r)) -
      posSq (-(a+b+c)-r) := by
  rw [box_to_slice ha hb hc,slice_inclusion_exclusion]
  ring_nf

theorem triple_formula (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hr : 0 ≤ r) :
    2 * tripleBox a b c r =
      posSq (a+b+c-r) - (posSq (b+c-a-r)+posSq (a+c-b-r)+posSq (a+b-c-r)) +
      (posSq (-(b+c-a)-r)+posSq (-(a+c-b)-r)+posSq (-(a+b-c)-r)) := by
  rw [triple_formula_all ha hb hc,
    show posSq (-(a+b+c)-r) = 0 by rw [posSq,max_eq_right (by linarith)];norm_num,
    sub_zero]

theorem tripleBox_slope (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (r : ℝ) :
    HasDerivAt (tripleBox a b c) (kd a b c r) r := by
  have hd := ((((value_sq (a+b+c) r).sub
    (((value_sq (b+c-a) r).add (value_sq (a+c-b) r)).add (value_sq (a+b-c) r))).add
    (((value_sq (-(b+c-a)) r).add (value_sq (-(a+c-b)) r)).add (value_sq (-(a+b-c)) r))).sub
    (value_sq (-(a+b+c)) r)).const_mul (-(1/2))
  convert hd using 1
  · funext t
    simp only [Pi.add_apply,Pi.sub_apply]
    by_cases ht : 0 ≤ t
    · have h0 : posSq (-(a+b+c)-t) = 0 := by
        rw [posSq,max_eq_right (by linarith)]
        norm_num
      linarith only [triple_formula ha hb hc ht,h0]
    linarith only [triple_formula_all ha hb hc t]
  unfold kd length
  ring_nf

def knot (r s z : ℝ) : ℝ :=
  if |s-z| < r ∧ r < s+z then s-z else 0

private theorem cut_curvature (hr : 0 < r) (h : |t| ≠ r) :
    ∃ d, HasDerivAt (cut t) d r ∧
      r*d - cut t r = (if |t| < r then t else 0) - t := by
  rcases h.lt_or_gt with h|h
  · have he (u : ℝ) (hu : |t| < u) : cut t u = 0 := by
      rw [cut,max_eq_right (sub_nonpos.mpr (lt_of_le_of_lt (le_abs_self t) hu).le),
        max_eq_right (sub_nonpos.mpr (lt_of_le_of_lt (neg_le_abs t) hu).le),sub_zero]
    refine ⟨0,(hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq ?_,?_⟩
    · filter_upwards [lt_mem_nhds h] with u hu
      exact he u hu
    rw [he r h,if_pos h]
    ring
  rw [if_neg h.not_gt]
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht] at h
    have he (u : ℝ) (hu : u ∈ Ioo 0 t) : cut t u = t-u := by
      rw [cut,max_eq_left (sub_nonneg.mpr hu.2.le),
        max_eq_right (by linarith [hu.1] : -t-u ≤ 0),sub_zero]
    refine ⟨-1,((hasDerivAt_id' r).const_sub t).congr_of_eventuallyEq ?_,?_⟩
    · filter_upwards [Ioo_mem_nhds hr h] with u hu
      exact he u hu
    rw [he r ⟨hr,h⟩]
    ring
  rw [abs_of_nonpos ht] at h
  have he (u : ℝ) (hu : u ∈ Ioo 0 (-t)) : cut t u = u+t := by
    rw [cut,max_eq_right (by linarith [hu.1] : t-u ≤ 0),
      max_eq_left (sub_nonneg.mpr hu.2.le)]
    ring
  refine ⟨1,((hasDerivAt_id' r).add_const t).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [Ioo_mem_nhds hr h] with u hu
    exact he u hu
  rw [he r ⟨hr,h⟩]
  ring

theorem box_curvature (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hr : 0 < r)
    (h₀ : a+b+c ≠ r) (h₁ : |b+c-a| ≠ r) (h₂ : |a+c-b| ≠ r) (h₃ : |a+b-c| ≠ r) :
    DifferentiableAt ℝ (deriv (tripleBox a b c)) r ∧
    r * deriv (deriv (tripleBox a b c)) r - deriv (tripleBox a b c) r =
      knot r (b+c) a + knot r (a+c) b + knot r (a+b) c := by
  have hh : |a+b+c| = a+b+c := abs_of_pos (by positivity)
  obtain ⟨d₀,hd₀,he₀⟩ := cut_curvature hr (show |a+b+c| ≠ r by rwa [hh])
  obtain ⟨d₁,hd₁,he₁⟩ := cut_curvature hr h₁
  obtain ⟨d₂,hd₂,he₂⟩ := cut_curvature hr h₂
  obtain ⟨d₃,hd₃,he₃⟩ := cut_curvature hr h₃
  have h : HasDerivAt (kd a b c) (d₁+d₂+d₃-d₀) r := by
    apply (((hd₁.add hd₂).add hd₃).sub hd₀).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with x hx
    exact kd_eq a b c x hx
  rw [show deriv (tripleBox a b c) = kd a b c from
    funext fun x => (tripleBox_slope ha hb hc x).deriv]
  refine ⟨h.differentiableAt,?_⟩
  rw [h.deriv,kd_eq a b c r hr]
  rw [hh] at he₀
  unfold knot
  rw [show b+c+a=a+b+c by ring,show a+c+b=a+b+c by ring]
  rcases h₀.lt_or_gt with h'|h'
  · rw [if_pos h'] at he₀
    rw [if_pos (show |b+c-a| < r by rw [abs_lt];constructor <;> linarith)] at he₁
    rw [if_pos (show |a+c-b| < r by rw [abs_lt];constructor <;> linarith)] at he₂
    rw [if_pos (show |a+b-c| < r by rw [abs_lt];constructor <;> linarith)] at he₃
    simp only [h'.not_gt,and_false,if_false]
    linarith only [he₀,he₁,he₂,he₃]
  rw [if_neg h'.not_gt] at he₀
  simp only [h',and_true]
  linarith only [he₀,he₁,he₂,he₃]

/-- Lipschitz control independent of all three half-widths. -/
theorem kd_lip (a b c x y : ℝ) : |kd a b c x - kd a b c y| ≤ 8*|x-y| := by
  have h (w u v : ℝ) :
      |max (w-u) 0 - max (w-v) 0| ≤ |u-v| := by
    refine (abs_max_sub_max_le_abs (w-u) (w-v) 0).trans_eq ?_
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
  have h₁ (w u v : ℝ) : |cut w u - cut w v| ≤ 2*|u-v| := by
    rw [cut,cut,sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (h w u v) (h (-w) u v)).trans_eq (by ring))
  have h₂ (t : ℝ) : kd a b c t =
      cut (b+c-a) t + cut (a+c-b) t + cut (a+b-c) t - cut (a+b+c) t := by
    unfold kd length cut
    ring_nf
  rw [h₂,h₂,sub_sub_sub_comm,add_sub_add_comm,add_sub_add_comm]
  refine (abs_sub _ _).trans ?_
  linarith only [abs_add_le (cut (b+c-a) x-cut (b+c-a) y) (cut (a+c-b) x-cut (a+c-b) y),
    abs_add_le (cut (b+c-a) x-cut (b+c-a) y + (cut (a+c-b) x-cut (a+c-b) y))
      (cut (a+b-c) x-cut (a+b-c) y),
    h₁ (b+c-a) x y,h₁ (a+c-b) x y,h₁ (a+b-c) x y,h₁ (a+b+c) x y]

theorem kd_zero (a b c : ℝ) : kd a b c 0 = 0 := by
  have h (t : ℝ) : cut t 0 = t := by
    simp only [cut,sub_zero]
    rcases le_total 0 t with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  have h₂ : kd a b c 0 =
      cut (b+c-a) 0 + cut (a+c-b) 0 + cut (a+b-c) 0 - cut (a+b+c) 0 := by
    unfold kd length cut
    ring_nf
  rw [h₂,h,h,h,h]
  ring

def contribution (r s z : ℝ) := knot r s z / r

theorem contribution_bound (hr : 0 < r) (s z : ℝ) :
    ‖contribution r s z‖ ≤ 1 := by
  rw [contribution,Real.norm_eq_abs,abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
  unfold knot
  split
  · exact (by assumption : |s-z| < r ∧ r < s+z).1.le
  simpa using hr.le

theorem contribution_meas {X : Type*} [MeasurableSpace X] {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (r : ℝ) :
    Measurable (fun x => contribution r (f x) (g x)) := by
  have h : MeasurableSet {x : X | |f x-g x| < r ∧ r < f x + g x} :=
    (measurableSet_lt (show Measurable (fun x => |f x-g x|) by fun_prop) measurable_const).inter
      (measurableSet_lt measurable_const (hf.add hg))
  exact (Measurable.ite h (hf.sub hg) measurable_const).div_const _

theorem kd_deriv (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hr : 0 < r)
    (h₀ : a+b+c ≠ r) (h₁ : |b+c-a| ≠ r) (h₂ : |a+c-b| ≠ r) (h₃ : |a+b-c| ≠ r) :
    HasDerivAt (kd a b c) (kd a b c r / r + contribution r (b+c) a +
        contribution r (a+c) b + contribution r (a+b) c) r := by
  obtain ⟨hd,h⟩ := box_curvature ha hb hc hr h₀ h₁ h₂ h₃
  rw [show deriv (tripleBox a b c) = kd a b c from
    funext fun x => (tripleBox_slope ha hb hc x).deriv] at hd h
  convert hd.hasDerivAt using 1
  unfold contribution
  field_simp
  linarith only [h]

def pointTerm (A B : ℝ → ℝ) (r : ℝ) (z : ℝ × ℝ) :=
  A z.1 * B z.2 * contribution r z.1 z.2

theorem point_int {A B : ℝ → ℝ} (ha : Integrable A posVol) (hb : Integrable B posVol)
    (hr : 0 < r) : Integrable (pointTerm A B r) quad := by
  have hi := ha.mul_prod hb
  apply hi.norm.mono' (hi.aestronglyMeasurable.mul
    (contribution_meas measurable_fst measurable_snd r).aestronglyMeasurable)
  filter_upwards with z
  change ‖A z.1 * B z.2 * contribution r z.1 z.2‖ ≤ ‖A z.1 * B z.2‖
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (contribution_bound hr _ _)

def pairDomain (v : ℝ) : Set (ℝ × ℝ) :=
  {z | z.2 < z.1 ∧ z.1-z.2 < v ∧ v < z.1+z.2}

def pairTerm (A B : ℝ → ℝ) (v : ℝ) :=
  (pairDomain v).indicator (fun z => (z.1-z.2)*B z.1*B z.2*(A z.1/B z.1-A z.2/B z.2))

theorem point_half_integral {A B : ℝ → ℝ} (ha : Integrable A posVol) (hb : Integrable B posVol)
    (hpos : ∀ x, 0 < x → 0 < B x) (hv : 0 < v) :
    Integrable (pairTerm A B v) quad ∧
      v * (∫ z, pointTerm A B v z ∂quad) = ∫ z, pairTerm A B v z ∂quad := by
  let F := pointTerm A B v
  let D := {z : ℝ × ℝ | z.2 < z.1}
  have hD : MeasurableSet D := measurableSet_lt measurable_snd measurable_fst
  let U := D.indicator F
  let V := D.indicator (fun z => F z.swap)
  have hi : Integrable F quad := point_int ha hb hv
  have hj : Integrable (fun z => F z.swap) quad := hi.swap
  have hu : Integrable U quad := hi.indicator hD
  have hw : Integrable V quad := hj.indicator hD
  have hf : F = (fun z => U z + V z.swap) := by
    funext z
    rcases lt_trichotomy z.2 z.1 with h|h|h
    · simp [U,V,D,h,not_lt.mpr h.le]
    · simp [U,V,D,F,pointTerm,contribution,knot,h]
    · simp [U,V,D,h,not_lt.mpr h.le]
  have he : (fun z => v * (U z + V z)) =ᵐ[quad] pairTerm A B v := by
    filter_upwards [quad_ae] with z hz
    have h1 := (hpos _ hz.1).ne'
    have h2 := (hpos _ hz.2).ne'
    by_cases h : z.2 < z.1
    · simp only [U,V,D,indicator,mem_setOf_eq,h,if_true,F,pointTerm,contribution,
        Prod.fst_swap,Prod.snd_swap,knot,abs_sub_comm z.2 z.1,abs_of_pos (sub_pos.mpr h),
        add_comm z.2 z.1,pairTerm,pairDomain,true_and]
      split
      · field_simp
        ring
      · ring
    simp [U,V,D,pairTerm,pairDomain,h]
  refine ⟨((hu.add hw).const_mul v).congr he,?_⟩
  rw [←integral_congr_ae he,integral_const_mul,integral_add hu hw]
  change v * (∫ z, F z ∂quad) = _
  have hw' : Integrable (fun z => V z.swap) quad := hw.swap
  rw [hf,integral_add hu hw',quad,integral_prod_swap]

theorem point_pos {A B : ℝ → ℝ} (ha : Integrable A posVol) (hb : Integrable B posVol)
    (hpos : ∀ x, 0 < x → 0 < B x)
    (hm : StrictMonoOn (fun x => A x / B x) (Ioi 0)) (hv : 0 < v) :
    0 < ∫ z, pointTerm A B v z ∂quad := by
  obtain ⟨hi,he⟩ := point_half_integral ha hb hpos hv
  have hlt (z : ℝ × ℝ) (h : z ∈ pairDomain v) (hz : 0 < z.2) :
      0 < pairTerm A B v z := by
    have hs := hz.trans h.1
    rw [pairTerm,indicator_of_mem h]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr h.1) (hpos _ hs)) (hpos _ hz))
      (sub_pos.mpr (hm hz hs h.1))
  have hn : 0 ≤ᵐ[quad] pairTerm A B v := by
    filter_upwards [quad_ae] with z hz
    by_cases h : z ∈ pairDomain v
    · exact (hlt z h hz.2).le
    simp [pairTerm,h]
  have hp : 0 < ∫ z, pairTerm A B v z ∂quad := by
    apply (integral_pos_iff_support_of_nonneg_ae hn hi).mpr
    rw [quad,posVol,Measure.prod_restrict,Measure.restrict_apply'
      (measurableSet_Ioi.prod measurableSet_Ioi)]
    let R := Ioo (15*v/16) (17*v/16) ×ˢ Ioo (7*v/16) (9*v/16)
    have hr : 0 < (volume.prod volume) R := by
      unfold R
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos
        (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (by linarith))).ne'
        (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (by linarith))).ne'
    apply hr.trans_le
    apply measure_mono
    intro z hz
    constructor
    · have hz' : 0 < z.2 := by linarith [hz.2.1]
      have h : z.2 < z.1 := by linarith [hz.2.2,hz.1.1]
      exact (hlt z ⟨h,by linarith [hz.1.2,hz.2.1],by linarith [hz.1.1,hz.2.1]⟩ hz').ne'
    · exact ⟨show 0 < z.1 by linarith [hz.1.1],show 0 < z.2 by linarith [hz.2.1]⟩
  rw [←he] at hp
  exact pos_of_mul_pos_right hp hv.le

variable {p α β γ : ℝ}
private abbrev Widths := ℝ × ℝ × ℝ
private abbrev widths (p α β γ : ℝ) :=
  (law p α).prod ((law p β).prod (law p γ))

private theorem apart (p γ x : ℝ) : ∀ᵐ y ∂law p γ, y ≠ x :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (away x))

private theorem widths_regular (hp : 2 < p) (hb : 0 < β) (hc : 0 < γ)
    (r : ℝ) : ∀ᵐ z ∂widths p α β γ, 0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2 ∧
      z.1 + z.2.1 + z.2.2 ≠ r ∧ |z.2.1 + z.2.2 - z.1| ≠ r ∧
      |z.1 + z.2.2 - z.2.1| ≠ r ∧ |z.1 + z.2.1 - z.2.2| ≠ r := by
  letI := width_finite hp hb
  letI := width_finite hp hc
  have hα : ∀ᵐ z ∂widths p α β γ, 0 < z.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := law p α)
      (ν := (law p β).prod (law p γ))).ae (law_ae p α)
  have hβγ : ∀ᵐ z ∂widths p α β γ, 0 < z.2.1 ∧ 0 < z.2.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := law p α)
      (ν := (law p β).prod (law p γ))).ae (law_prod p β γ)
  apply hα.and
  apply (hβγ.mono fun _ h => h.1).and
  apply (hβγ.mono fun _ h => h.2).and
  apply (Measure.ae_prod_iff_ae_ae (by
    repeat' first | apply MeasurableSet.inter | exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl)).mpr
  filter_upwards with a
  apply (Measure.ae_prod_iff_ae_ae (by
    repeat' first | apply MeasurableSet.inter | exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl)).mpr
  filter_upwards with b
  filter_upwards [apart p γ (r-a-b),apart p γ (r+a-b),apart p γ (-r+a-b),
    apart p γ (r+b-a),apart p γ (-r+b-a),apart p γ (a+b-r),apart p γ (a+b+r)]
    with c h₀ h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨fun h => h₀ (by linarith),?_,?_,?_⟩
  · intro h
    rcases le_total 0 (b+c-a) with h'|h'
    · rw [abs_of_nonneg h'] at h
      exact h₁ (by linarith)
    rw [abs_of_nonpos h'] at h
    exact h₂ (by linarith)
  · intro h
    rcases le_total 0 (a+c-b) with h'|h'
    · rw [abs_of_nonneg h'] at h
      exact h₃ (by linarith)
    rw [abs_of_nonpos h'] at h
    exact h₄ (by linarith)
  · intro h
    rcases le_total 0 (a+b-c) with h'|h'
    · rw [abs_of_nonneg h'] at h
      exact h₅ (by linarith)
    rw [abs_of_nonpos h'] at h
    exact h₆ (by linarith)

private theorem three_fubini {F : Widths → ℝ}
    [IsFiniteMeasure (law p α)] [IsFiniteMeasure (law p β)] [IsFiniteMeasure (law p γ)]
    (hi : Integrable F (widths p α β γ)) :
    (∫ z, F z ∂widths p α β γ) =
      ∫ a, ∫ b, ∫ c, F (a,b,c) ∂law p γ ∂law p β ∂law p α := by
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with a ha
  exact integral_prod _ ha

private theorem increasing_sum (hp : 2 < p) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ)
    (ht : Triangle p α β γ) (hr : 0 < r) :
    0 < ∫ a, ∫ b, ∫ c, contribution r (b+c) a ∂law p γ ∂law p β ∂law p α := by
  have hf := sum_integrable hp hb hc
  have hg : Integrable (d p α) posVol := (d_int hp ha).integrableOn
  have hi := point_int hf hg hr
  have h := point_pos hf hg (fun _ hx => d_positive hp ha hx) (sum_strict hp ha hb hc ht) hr
  rw [quad,integral_prod_symm _ hi] at h
  rw [width_integral hp ha]
  refine h.trans_eq ?_
  apply integral_congr_ae
  filter_upwards with a
  have hh := tested_sum hp hb hc (contribution_meas measurable_id measurable_const r)
    (fun s => contribution_bound hr s a)
  simp_rw [width_integral hp hb,width_integral hp hc]
  simp only [id_eq] at hh
  unfold posVol
  rw [← hh]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  dsimp only [pointTerm]
  ring

private theorem increasing_second (hp : 2 < p) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ)
    (ht : Triangle p α β γ) (hr : 0 < r) :
    0 < ∫ a, ∫ b, ∫ c, contribution r (a+c) b ∂law p γ ∂law p β ∂law p α := by
  letI := width_finite hp ha
  letI := width_finite hp hb
  letI := width_finite hp hc
  have hi : Integrable (Function.uncurry (fun a b => ∫ c, contribution r (a+c) b ∂law p γ))
      ((law p α).prod (law p β)) := by
    apply (integrable_const (∫ _ : ℝ, (1:ℝ) ∂law p γ)).mono'
    · have hm := contribution_meas (f := fun z : (ℝ × ℝ) × ℝ => z.1.1+z.2)
        (g := fun z => z.1.2) (by fun_prop) (by fun_prop) r
      exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards with z
    apply norm_integral_le_of_norm_le (integrable_const (1:ℝ))
    exact Eventually.of_forall fun c => contribution_bound hr _ _
  rw [integral_integral_swap hi]
  exact increasing_sum hp hb ha hc ⟨ht.2.1,ht.1,by rw [add_comm]; exact ht.2.2⟩ hr

private theorem increasing_third (hp : 2 < p) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ)
    (ht : Triangle p α β γ) (hr : 0 < r) :
    0 < ∫ a, ∫ b, ∫ c, contribution r (a+b) c ∂law p γ ∂law p β ∂law p α := by
  letI := width_finite hp hb
  letI := width_finite hp hc
  have ht' : Triangle p α γ β := ⟨by rw [add_comm]; exact ht.1,ht.2.2,ht.2.1⟩
  refine (increasing_second hp ha hc hb ht' hr).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with a
  have hi : Integrable (Function.uncurry (fun b c => contribution r (a+b) c))
      ((law p β).prod (law p γ)) := by
    apply (integrable_const (1:ℝ)).mono'
    · exact (contribution_meas (f := fun z : ℝ × ℝ => a+z.1)
        (by fun_prop) measurable_snd r).aestronglyMeasurable
    exact Eventually.of_forall fun z => contribution_bound hr _ _
  exact (integral_integral_swap hi).symm

private def boxD (t : ℝ) (z : Widths) := kd z.1 z.2.1 z.2.2 t

/-- Closed-interval layer formula for one density; the width law has no atoms. -/
theorem closed_width_tail (hp : 2 < p) (ha : 0 < α) (x : ℝ) :
    (∫ a, closedBox a x ∂law p α) = f p α x := by
  rw [← box_tail hp ha]
  apply integral_congr_ae
  filter_upwards [apart p α |x|] with a ha'
  have he : x ∈ Icc (-a) a ↔ |x| < a := by
    rw [mem_Icc,← abs_le]
    exact ⟨fun h => h.lt_of_ne ha'.symm,fun h => h.le⟩
  simp only [closedBox,indicator,he,box]

private theorem length_pos_aux (hb : 0 < b) (hc : 0 < c) (x : ℝ) :
    0 ≤ length b c x := by
  rw [← box_int hb hc]
  exact integral_nonneg fun _ => mul_nonneg (box_nonneg _ _) (box_nonneg _ _)

private theorem pair_width_int (hp : 2 < p) (hb : 0 < β) (hc : 0 < γ) (x : ℝ) :
    Integrable (fun z : ℝ × ℝ => length z.1 z.2 x) ((law p β).prod (law p γ)) := by
  letI := width_finite hp hc
  apply (integrable_prod_iff (by unfold length; fun_prop)).mpr
  constructor
  · filter_upwards [law_pos p β] with b hb'
    exact length_int hp hc hb' x
  apply (length_avg_int hp hb hc x).congr
  filter_upwards [law_pos p β] with b hb'
  apply integral_congr_ae
  filter_upwards [law_pos p γ] with c hc'
  exact (Real.norm_of_nonneg (length_pos_aux hb' hc' x)).symm

private def boxValue (t : ℝ) (z : Widths) := tripleBox z.1 z.2.1 z.2.2 t

/-- Expand the density itself in the three interval factors before differentiating. -/
private theorem three_layers (hp : 2 < p) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ)
    (t : ℝ) : Integrable (boxValue t) (widths p α β γ) ∧
      three p α β γ t = ∫ z, boxValue t z ∂widths p α β γ := by
  letI := width_finite hp ha
  letI := width_finite hp hb
  letI := width_finite hp hc
  let μ := widths p α β γ
  let V (x : ℝ) (z : Widths) := closedBox z.1 (t-x) * length z.2.1 z.2.2 x
  have hm : Measurable (Function.uncurry V) := by
    have hs : MeasurableSet {y : ℝ × Widths | -y.2.1 ≤ t-y.1 ∧ t-y.1 ≤ y.2.1} :=
      (measurableSet_le
        (show Measurable (fun y : ℝ × Widths => -y.2.1) by fun_prop)
        (show Measurable (fun y : ℝ × Widths => t-y.1) by fun_prop)).inter
        (measurableSet_le
          (show Measurable (fun y : ℝ × Widths => t-y.1) by fun_prop)
          (show Measurable (fun y : ℝ × Widths => y.2.1) by fun_prop))
    have hi : Measurable (fun y : ℝ × Widths => closedBox y.2.1 (t-y.1)) :=
      (show Measurable (fun _ : ℝ × Widths => (1:ℝ)) from measurable_const).indicator hs
    exact hi.mul (show Measurable (fun y : ℝ × Widths => length y.2.2.1 y.2.2.2 y.1)
      by unfold length;fun_prop)
  have hV (x : ℝ) : Integrable (V x) μ := by
    have hA : Integrable (fun a => closedBox a (t-x)) (law p α) := by
      have hs : MeasurableSet {a : ℝ | -a ≤ t-x ∧ t-x ≤ a} :=
        (measurableSet_le
          (show Measurable (fun a : ℝ => -a) by fun_prop)
          (show Measurable (fun _ : ℝ => t-x) from measurable_const)).inter
          (measurableSet_le
            (show Measurable (fun _ : ℝ => t-x) from measurable_const)
            (show Measurable (fun a : ℝ => a) from measurable_id))
      exact (integrable_const (1:ℝ)).indicator hs
    exact hA.mul_prod (pair_width_int hp hb hc x)
  have havg (x : ℝ) : (∫ z, V x z ∂μ) = f p α (t-x) * two p β γ x := by
    rw [three_fubini (hV x)]
    simp only [V,integral_const_mul,integral_mul_const,closed_width_tail hp ha,two,
      pair_boxes hp hb hc]
  have hI : Integrable (Function.uncurry V) (volume.prod μ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall hV,?_⟩
    have hf := f_cont hp α
    have hg := two_cont hp hb hc
    have hi : Integrable (fun x => f p α (t-x) * two p β γ x) := by
      apply ((two_int hp hb hc).norm.const_mul (Layers.c p / α)).mono' (by fun_prop)
      filter_upwards with x
      rw [norm_mul,Real.norm_of_nonneg (f_pos hp ha _).le]
      exact mul_le_mul_of_nonneg_right (f_le hp ha _) (norm_nonneg _)
    apply hi.congr
    filter_upwards with x
    rw [← havg]
    apply integral_congr_ae
    filter_upwards [widths_regular (α := α) hp hb hc t] with z hz
    have hn : 0 ≤ closedBox z.1 (t-x) := by
      simp only [closedBox,indicator]
      split <;> norm_num
    exact (Real.norm_of_nonneg (mul_nonneg hn
      (length_pos_aux hz.2.1 hz.2.2.1 x))).symm
  have he : (fun z => ∫ x, V x z) =ᵐ[μ] boxValue t := by
    filter_upwards [widths_regular (α := α) hp hb hc t] with z hz
    unfold boxValue tripleBox V
    simp_rw [closed_pair hz.2.1 hz.2.2.1]
  refine ⟨hI.integral_prod_right.congr he,?_⟩
  rw [← integral_congr_ae he,← integral_integral_swap (f := V) hI]
  exact integral_congr_ae (Eventually.of_forall fun x => (havg x).symm)

theorem velocity_by_layers (hp : 2 < p) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ)
    (t : ℝ) : HasDerivAt (three p α β γ) (velocity p α β γ t) t := by
  letI := width_finite hp ha
  letI := width_finite hp hb
  letI := width_finite hp hc
  let μ := widths p α β γ
  have hi : Integrable (boxD t) μ := by
    apply (integrable_const (8*|t|)).mono' (by unfold boxD kd length;fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs]
    simpa only [kd_zero,sub_zero] using kd_lip z.1 z.2.1 z.2.2 t 0
  have hv : velocity p α β γ t = ∫ z, boxD t z ∂μ := by
    rw [three_fubini hi,velocity]
    exact integral_congr_ae (Eventually.of_forall fun a => kd_averaged hp hb hc a t)
  rw [funext (fun r => (three_layers hp ha hb hc r).2),hv]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := boxValue) (F' := boxD) one_pos
    (Eventually.of_forall (fun r => (three_layers hp ha hb hc r).1.aestronglyMeasurable))
    (three_layers hp ha hb hc t).1 hi.aestronglyMeasurable ?_
    (integrable_const (8*(|t|+1))) ?_).2
  · filter_upwards with z
    intro r hr
    have hl : |r| ≤ |t|+1 := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hr
      exact abs_le.mpr ⟨by linarith [neg_le_abs t],by linarith [le_abs_self t]⟩
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 8))
    simpa only [boxD,kd_zero,sub_zero] using kd_lip z.1 z.2.1 z.2.2 r 0
  filter_upwards [widths_regular (α := α) hp hb hc t] with z hz
  intro r _
  exact tripleBox_slope hz.1 hz.2.1 hz.2.2.1 r

private theorem curvature_DCT (hp : 2 < p) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ)
    (hr : 0 < r) :
    HasDerivAt (velocity p α β γ)
      (velocity p α β γ r / r +
        (∫ a, ∫ b, ∫ c, contribution r (b+c) a ∂law p γ ∂law p β ∂law p α) +
        (∫ a, ∫ b, ∫ c, contribution r (a+c) b ∂law p γ ∂law p β ∂law p α) +
        (∫ a, ∫ b, ∫ c, contribution r (a+b) c ∂law p γ ∂law p β ∂law p α)) r := by
  letI := width_finite hp ha
  letI := width_finite hp hb
  letI := width_finite hp hc
  let μ := widths p α β γ
  have hi (t : ℝ) : Integrable (boxD t) μ := by
    apply (integrable_const (8*|t|)).mono' (by unfold boxD kd length; fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs]
    simpa only [kd_zero,sub_zero] using kd_lip z.1 z.2.1 z.2.2 t 0
  have he (t : ℝ) : velocity p α β γ t = ∫ z, boxD t z ∂μ := by
    rw [three_fubini (hi t),velocity]
    exact integral_congr_ae (Eventually.of_forall fun a => kd_averaged hp hb hc a t)
  let F := fun z : Widths => contribution r (z.2.1+z.2.2) z.1
  let G := fun z : Widths => contribution r (z.1+z.2.2) z.2.1
  let H := fun z : Widths => contribution r (z.1+z.2.1) z.2.2
  have hint (f g : Widths → ℝ) (hf : Measurable f) (hg : Measurable g) :
      Integrable (fun z => contribution r (f z) (g z)) μ :=
    (integrable_const (1:ℝ)).mono' (contribution_meas hf hg r).aestronglyMeasurable
      (Eventually.of_forall fun _ => contribution_bound hr _ _)
  have hf : Integrable F μ := hint _ _ (by fun_prop) (by fun_prop)
  have hg : Integrable G μ := hint _ _ (by fun_prop) (by fun_prop)
  have hh : Integrable H μ := hint _ _ (by fun_prop) (by fun_prop)
  let D := fun z => boxD r z/r + F z + G z + H z
  have hD : Integrable D μ := ((((hi r).div_const r).add hf).add hg).add hh
  have hd : HasDerivAt (fun t => ∫ z, boxD t z ∂μ) (∫ z, D z ∂μ) r := by
    refine (hasDerivAt_integral_of_dominated_loc_of_lip
      (F := boxD) (F' := D) (x₀ := r) one_pos
      (Eventually.of_forall fun t => (hi t).aestronglyMeasurable)
      (hi r) hD.aestronglyMeasurable ?_ (integrable_const (8:ℝ)) ?_).2
    · filter_upwards with z
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x _ y _
      change dist (boxD x z) (boxD y z) ≤ |(8:ℝ)| * dist x y
      rw [Real.dist_eq,Real.dist_eq,abs_of_pos (by norm_num : (0:ℝ) < 8)]
      exact kd_lip _ _ _ x y
    filter_upwards [widths_regular (α := α) hp hb hc r] with z hz
    exact kd_deriv hz.1 hz.2.1 hz.2.2.1 hr hz.2.2.2.1 hz.2.2.2.2.1
      hz.2.2.2.2.2.1 hz.2.2.2.2.2.2
  unfold D at hd
  have hf' : Integrable (fun z => boxD r z/r + F z) μ := ((hi r).div_const r).add hf
  have hg' : Integrable (fun z => boxD r z/r + F z + G z) μ := hf'.add hg
  rw [integral_add hg' hh, integral_add hf' hg,integral_add ((hi r).div_const r) hf,
    integral_div,three_fubini hf,three_fubini hg,three_fubini hh] at hd
  rw [funext he]
  exact hd

theorem three_curvature (hp : 2 < p) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ)
    (ht : Triangle p α β γ) (hr : 0 < r) :
    DifferentiableAt ℝ (deriv (three p α β γ)) r ∧
    deriv (three p α β γ) r < r * deriv (deriv (three p α β γ)) r := by
  have h₁ := increasing_sum hp ha hb hc ht hr
  have h₂ := increasing_second hp ha hb hc ht hr
  have h₃ := increasing_third hp ha hb hc ht hr
  have hd := curvature_DCT hp ha hb hc hr
  have he : deriv (three p α β γ) = velocity p α β γ :=
    funext fun t => (velocity_by_layers hp ha hb hc t).deriv
  rw [he, hd.deriv, mul_add, mul_add, mul_add, mul_div_cancel₀ _ hr.ne']
  exact ⟨hd.differentiableAt,by linarith only [mul_pos hr h₁,mul_pos hr h₂,mul_pos hr h₃]⟩

theorem velocity_strict (hp : 2 < p) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ)
    (ht : Triangle p α β γ) :
    StrictMonoOn (fun t => velocity p α β γ t / t) (Ioi 0) := by
  have hd (t : ℝ) (ht' : 0 < t) : DifferentiableAt ℝ (velocity p α β γ) t ∧
      velocity p α β γ t < t * deriv (velocity p α β γ) t := by
    have h := three_curvature hp ha hb hc ht ht'
    rw [show deriv (three p α β γ) = velocity p α β γ from
      funext fun x => (velocity_by_layers hp ha hb hc x).deriv] at h
    exact h
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro t ht'
    exact (((hd t ht').1.hasDerivAt.fun_div (hasDerivAt_id' t) (ne_of_gt ht')).continuousAt).continuousWithinAt
  rw [interior_Ioi]
  intro t ht'
  have ht₀ : 0 < t := ht'
  rw [((hd t ht₀).1.hasDerivAt.fun_div (hasDerivAt_id' t) ht₀.ne').deriv,mul_one,mul_comm _ t]
  exact div_pos (sub_pos.mpr (hd t ht₀).2) (sq_pos_of_pos ht₀)

theorem three_convex (hp : 2 < p) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ)
    (ht : Triangle p α β γ) :
    StrictConvexOn ℝ (Ici 0) (fun y => three p α β γ (√y)) := by
  have hcont : Continuous (three p α β γ) := continuous_iff_continuousAt.mpr fun t =>
    (velocity_by_layers hp ha hb hc t).continuousAt
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt (fun x => three p α β γ (√x)) (velocity p α β γ (√y) / √y / 2) y := by
    have h := (velocity_by_layers hp ha hb hc (√y)).comp y ((hasDerivAt_id' y).sqrt hy.ne')
    convert h using 1
    ring
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ici _) (hcont.comp continuous_sqrt).continuousOn
  rw [interior_Ici]
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have h := velocity_strict hp ha hb hc ht (Real.sqrt_pos.mpr hx') (Real.sqrt_pos.mpr hy')
    (Real.sqrt_lt_sqrt hx'.le hxy)
  simp only [Function.comp_def]
  rw [(hd x hx').deriv,(hd y hy').deriv]
  exact div_lt_div_of_pos_right h two_pos

open Density Diagonal

theorem scaled_standard {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    g q = f (1/q) (1/sigma q) := by
  rw [standard_eq hq]
  funext x
  rw [FourierTail.standard,Layers.f,Layers.c,Overlap.J,one_div_one_div,add_comm (1:ℝ) q,
    show x / (1 / sigma q) = sigma q * x by rw [div_eq_mul_inv,one_div (sigma q),inv_inv,mul_comm],
    div_eq_mul_inv _ (1/sigma q),one_div (sigma q),inv_inv]
  ring

theorem test_convex {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictConvexOn ℝ (Ici 0) (test 2 q) := by
  have hs := Diagonal.sigma_pos hq.1
  let a := 1/sigma q
  have ha : 0 < a := by unfold a; positivity
  have he : test 2 q = fun y => three (1/q) a a a (√y) := by
    funext y
    have he' : test 2 q y = profile 2 q (√y) := by
      rw [profile,test,test,Real.sqrt_sq (Real.sqrt_nonneg y)]
    rw [he',profile_succ 1 hq,← integral_sub_left_eq_self _ volume (√y)]
    simp_rw [sub_sub_cancel,profile_succ 0 hq,profile_zero hq,scaled_standard hq]
    rfl
  rw [he]
  apply three_convex (q_domain hq) ha ha ha
  unfold Triangle
  dsimp only
  have h := Real.rpow_pos_of_pos ha ((1/q)/(1/q-1))
  exact ⟨by linarith,by linarith,by linarith⟩

end Lp.Triple
end
#print axioms Lp.Triple.three_convex
#print axioms Lp.Triple.test_convex

#print axioms Lp.Triple.triple_formula
#print axioms Lp.Triple.box_curvature
#print axioms Lp.Triple.three_curvature
