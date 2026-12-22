import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Lemma 3.6, Step 2. Preservation of the one-sided order by interval convolution.

The proof uses genuine Lebesgue integrals. `box t f` is convolution with
the unnormalized indicator of [-t,t]. The invariant carries positivity
of the primitive, rather than imposing it as a condition at each step.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Lp.Width

def QOrder (Q : ℝ → ℝ) (t : ℝ) : Prop :=
  0 < Q t ∧ ∀ ⦃u s : ℝ⦄, 0 ≤ u → u ≤ s → t ≤ s → 0 ≤ Q s → Q s ≤ Q u

def box (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ r in x-t..x+t, f r
def prim (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ r in (0:ℝ)..x, f r

theorem hasDeriv_prim {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (prim f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem prim_sub {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    prim f b - prim f a = ∫ r in a..b, f r :=
  intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

theorem box_eq {f : ℝ → ℝ} (hf : Continuous f) (t x : ℝ) :
    box t f x = prim f (x+t) - prim f (x-t) := (prim_sub hf _ _).symm

theorem hasDeriv_box {f : ℝ → ℝ} (hf : Continuous f) (t x : ℝ) :
    HasDerivAt (box t f) (f (x+t) - f (x-t)) x := by
  rw [show box t f = fun y => prim f (y+t) - prim f (y-t) from funext (box_eq hf t)]
  have ha := (hasDeriv_prim hf (x+t)).comp x ((hasDerivAt_id' x).add_const t)
  have hb := (hasDeriv_prim hf (x-t)).comp x ((hasDerivAt_id' x).sub_const t)
  simpa only [Function.comp_def, mul_one] using ha.sub hb

theorem continuous_box {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    Continuous (box t f) :=
  continuous_iff_continuousAt.mpr fun x => (hasDeriv_box hf t x).continuousAt

theorem even_box {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x) (t : ℝ) :
    ∀ x, box t f (-x) = box t f x := by
  intro x
  have h := intervalIntegral.integral_comp_neg (a := x-t) (b := x+t) f
  simp only [he] at h
  simpa only [box, show -(x+t) = -x-t by ring, show -(x-t) = -x+t by ring] using h.symm

theorem odd_prim {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x) : ∀ x, prim f (-x) = -prim f x := by
  intro x
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) f
  simp only [he, neg_zero] at h
  rw [intervalIntegral.integral_symm (a := 0) (b := -x)] at h
  unfold prim
  linarith

/-- For an odd integrand the part of the interval symmetric about zero cancels. -/
theorem odd_box {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ x, f (-x) = -f x) (t x : ℝ) :
    box t f x = ∫ r in |x-t|..x+t, f r := by
  have h : prim f (x-t) = prim f |x-t| := by
    rcases le_total 0 (x-t) with ha | ha
    · rw [abs_of_nonneg ha]
    rw [abs_of_nonpos ha]
    have heq := intervalIntegral.integral_comp_neg (a := 0) (b := x-t) f
    simp only [he, intervalIntegral.integral_neg, neg_zero] at heq
    rw [intervalIntegral.integral_symm (a := 0) (b := -(x-t))] at heq
    exact neg_injective heq
  rw [box_eq hf, h, prim_sub hf]

/-- The primitive of a box average is the corresponding box average
of the primitive, with zero integration constant for an even input. -/
theorem prim_box {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ x, f (-x) = f x) (t x : ℝ) :
    prim (box t f) x = box t (prim f) x := by
  have hc : Continuous (prim f) :=
    continuous_iff_continuousAt.mpr fun y => (hasDeriv_prim hf y).continuousAt
  have hd : ∀ y, HasDerivAt (box t (prim f)) (box t f y) y := by
    intro y
    rw [box_eq hf]
    exact hasDeriv_box hc _ _
  have hz : box t (prim f) 0 = 0 := by
    have hs := intervalIntegral.integral_comp_neg (a := -t) (b := t) (prim f)
    simp only [odd_prim he, intervalIntegral.integral_neg, neg_neg] at hs
    simp only [box, zero_sub, zero_add]
    linarith
  change (∫ y in (0:ℝ)..x, box t f y) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    ((continuous_box hf t).intervalIntegrable _ _), hz, sub_zero]

structure OrderedKernel (Q : ℝ → ℝ) (t : ℝ) : Prop where
  width : 0 ≤ t
  cont : Continuous Q
  even : ∀ x, Q (-x) = Q x
  positive : ∀ x : ℝ, 0 < x → 0 < prim Q x
  order : QOrder Q t

namespace OrderedKernel
variable {Q : ℝ → ℝ} {a t : ℝ} (h : OrderedKernel Q a)
include h

theorem positive_to_width {u : ℝ} (hu : 0 ≤ u) (hua : u ≤ a) : 0 < Q u :=
  h.order.1.trans_le (h.order.2 hu hua le_rfl h.order.1.le)

theorem initial {u s : ℝ} (hu : 0 ≤ u) (hus : u ≤ s) (hs : 0 ≤ Q s) : 0 ≤ Q u := by
  rcases le_total a s with has | hsa
  · exact hs.trans (h.order.2 hu hus has hs)
  exact (h.positive_to_width hu (hus.trans hsa)).le

theorem prim_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ prim Q s := by
  rcases hs.eq_or_lt with hs | hs
  · simp [← hs, prim]
  exact (h.positive s hs).le

theorem box_inside (ha : a ≤ t) {u : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    box t Q t ≤ box t Q u := by
  have h₁ : t+u ≤ t+t := by linarith
  have h₂ : 0 ≤ t-u := sub_nonneg.mpr hut
  have h₃ : a ≤ t+u := by linarith
  let c := max (Q (t+u)) 0
  have hboth : (∫ r in t+u..t+t, Q r) ≤ (t-u) * c ∧
      (t-u) * c ≤ prim Q (t-u) := by
    rcases lt_or_ge (Q (t+u)) 0 with hneg | hpos
    · have hright (r) (hr : r ∈ Icc (t+u) (t+t)) : Q r < 0 :=
        lt_of_not_ge fun hr' => hneg.not_ge (h.initial (h.width.trans h₃) hr.1 hr')
      rw [show c = 0 from max_eq_right hneg.le,mul_zero]
      have hil := intervalIntegral.integral_mono_on (μ := volume) h₁ (h.cont.intervalIntegrable _ _)
        ((continuous_const (y := (0:ℝ))).intervalIntegrable _ _)
        (fun r hr => (hright r hr).le)
      rw [intervalIntegral.integral_const, smul_eq_mul,mul_zero] at hil
      exact ⟨hil, h.prim_nonneg h₂⟩
    rw [show c = Q (t+u) from max_eq_left hpos]
    constructor
    · have hil := intervalIntegral.integral_mono_on (μ := volume) h₁ (h.cont.intervalIntegrable _ _)
        ((continuous_const (y := Q (t+u))).intervalIntegrable _ _) (fun r hr => by
          rcases lt_or_ge (Q r) 0 with hn | hp
          · exact hn.le.trans hpos
          exact h.order.2 (h.width.trans h₃) hr.1 (h₃.trans hr.1) hp)
      rw [intervalIntegral.integral_const, smul_eq_mul, show t+t-(t+u) = t-u by ring] at hil
      exact hil
    have hil := intervalIntegral.integral_mono_on (μ := volume) h₂
      ((continuous_const (y := Q (t+u))).intervalIntegrable _ _) (h.cont.intervalIntegrable _ _)
      (fun _ hr => h.order.2 hr.1 (hr.2.trans (by linarith)) h₃ hpos)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hil
    exact hil
  obtain ⟨hup,hlo⟩ := hboth
  rw [← prim_sub h.cont] at hup
  rw [box_eq h.cont, box_eq h.cont, sub_self, show u-t = -(t-u) by ring, odd_prim h.even,
    show u+t = t+u by ring, show prim Q 0 = 0 by simp [prim]]
  linarith

theorem box_derivative_closed (ht : 0 < t) (ha : a ≤ t) {s : ℝ} (hs : t ≤ s)
    (hQ : 0 ≤ box t Q s) (r : ℝ) (hr' : r ∈ Icc t s) :
    deriv (box t Q) r = Q (r+t)-Q (r-t) ∧ deriv (box t Q) r ≤ 0 := by
  have hmeet : ∃ x ∈ Icc (s-t) (s+t), 0 ≤ Q x := by
    by_contra! hneg
    have hlt : s-t < s+t := by linarith
    have hpos := intervalIntegral.integral_pos (f := fun x => - Q x) hlt h.cont.neg.continuousOn
      (fun r hr => (neg_pos.mpr (hneg r ⟨hr.1.le, hr.2⟩)).le)
      ⟨s-t, left_mem_Icc.mpr hlt.le, neg_pos.mpr (hneg _ (left_mem_Icc.mpr hlt.le))⟩
    rw [intervalIntegral.integral_neg] at hpos
    exact hQ.not_gt (neg_pos.mp hpos)
  obtain ⟨x,hx,hpos⟩ := hmeet
  have hleft (u) (hu : u ∈ Icc 0 (s-t)) : 0 ≤ Q u :=
    h.initial hu.1 (hu.2.trans hx.1) hpos
  refine ⟨(hasDeriv_box h.cont t r).deriv,?_⟩
  rw [(hasDeriv_box h.cont t r).deriv]
  apply sub_nonpos.mpr
  have hrt := sub_nonneg.mpr hr'.1
  have hend := hleft (s-t) (right_mem_Icc.mpr (sub_nonneg.mpr hs))
  have hlow := h.initial hrt (by linarith [hr'.2] : r-t ≤ s-t) hend
  rcases lt_or_ge (Q (r+t)) 0 with hn | hp
  · exact hn.le.trans hlow
  exact h.order.2 hrt (by linarith) (by linarith [hr'.1]) hp

theorem box_outside (ht : 0 < t) (ha : a ≤ t) {s : ℝ} (hs : t ≤ s)
    (hQ : 0 ≤ box t Q s) : AntitoneOn (box t Q) (Icc t s) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc t s) (continuous_box h.cont t).continuousOn
  · exact fun r _ => (hasDeriv_box h.cont t r).differentiableAt.differentiableWithinAt
  intro r hr
  exact (h.box_derivative_closed ht ha hs hQ r (interior_subset hr)).2
theorem convolve (ht : 0 < t) (ha : a ≤ t) : OrderedKernel (box t Q) t := by
  refine ⟨ht.le, continuous_box h.cont t, even_box h.even t, ?_, ?_⟩
  · intro x hx
    have hc : Continuous (prim Q) :=
      continuous_iff_continuousAt.mpr fun y => (hasDeriv_prim h.cont y).continuousAt
    rw [prim_box h.cont h.even, odd_box hc (odd_prim h.even)]
    have hlt : |x-t| < x+t := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact intervalIntegral.integral_pos hlt hc.continuousOn
      (fun _ hr => h.prim_nonneg ((abs_nonneg _).trans hr.1.le))
      ⟨x+t, right_mem_Icc.mpr hlt.le, h.positive _ (add_pos hx ht)⟩
  · constructor
    · unfold box
      rw [sub_self]
      exact h.positive _ (add_pos ht ht)
    intro u s hu hus hts hpos
    have hanti := h.box_outside ht ha hts hpos
    rcases le_total t u with htu | hut
    · exact hanti ⟨htu, hus⟩ (right_mem_Icc.mpr hts) hus
    exact (hanti (left_mem_Icc.mpr hts) (right_mem_Icc.mpr hts) hts).trans
      (h.box_inside ha hu hut)

end OrderedKernel

/-! ### Iteration and the differential operator λ F − F'' -/

/-- Widths are written in decreasing order, so the outermost box has the
largest width. The empty list corresponds to the original density. -/
def boxes : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | t :: ts, f => box t (boxes ts f)

def topWidth : List ℝ → ℝ
  | [] => 0
  | t :: _ => t

def Admissible : List ℝ → Prop
  | [] => True
  | t :: ts => 0 < t ∧ topWidth ts ≤ t ∧ Admissible ts

theorem OrderedKernel.iterate {Q : ℝ → ℝ} (h : OrderedKernel Q 0)
    {ts : List ℝ} (ht : Admissible ts) : OrderedKernel (boxes ts Q) (topWidth ts) := by
  induction ts with
  | nil => exact h
  | cons t ts ih => exact (ih ht.2.2).convolve ht.1 ht.2.1

def qFun (lam : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := lam * f x - deriv (deriv f) x

structure Smooth2 (f : ℝ → ℝ) : Prop where
  d : ∀ x, DifferentiableAt ℝ f x
  dd : ∀ x, DifferentiableAt ℝ (deriv f) x
  cont2 : Continuous (deriv (deriv f))

theorem deriv_box_eq {f : ℝ → ℝ} (hd : ∀ x, DifferentiableAt ℝ f x)
    (hc : Continuous (deriv f)) (t : ℝ) :
    deriv (box t f) = box t (deriv f) := by
  funext x
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  rw [(hasDeriv_box hfc t x).deriv]
  exact (intervalIntegral.integral_deriv_eq_sub (fun y _ => hd y) (hc.intervalIntegrable _ _)).symm

namespace Smooth2
variable {f : ℝ → ℝ} (h : Smooth2 f)
include h

theorem cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (h.d x).continuousAt
theorem cont1 : Continuous (deriv f) :=
  continuous_iff_continuousAt.mpr fun x => (h.dd x).continuousAt

theorem dd_box (t : ℝ) : deriv (deriv (box t f)) = box t (deriv (deriv f)) := by
  rw [deriv_box_eq h.d h.cont1 t, deriv_box_eq h.dd h.cont2 t]

theorem convolve (t : ℝ) : Smooth2 (box t f) := by
  refine ⟨fun x => (hasDeriv_box h.cont t x).differentiableAt, ?_, ?_⟩
  · rw [deriv_box_eq h.d h.cont1 t]
    exact fun x => (hasDeriv_box h.cont1 t x).differentiableAt
  · rw [h.dd_box t]
    exact continuous_box h.cont2 t

theorem q_box (lam t : ℝ) : qFun lam (box t f) = box t (qFun lam f) := by
  funext x
  unfold qFun
  rw [h.dd_box t]
  unfold box
  rw [intervalIntegral.integral_sub ((continuous_const.mul h.cont).intervalIntegrable _ _)
    (h.cont2.intervalIntegrable _ _), intervalIntegral.integral_const_mul]

theorem iterate (ts : List ℝ) : Smooth2 (boxes ts f) := by
  induction ts with
  | nil => exact h
  | cons t ts ih => exact ih.convolve t

theorem q_boxes (lam : ℝ) (ts : List ℝ) :
    qFun lam (boxes ts f) = boxes ts (qFun lam f) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [boxes, (h.iterate ts).q_box, ih, boxes]

end Smooth2

/-- Construct the induction invariant directly from a nonnegative smooth
even density with negative derivative on the open positive half-line. -/
theorem kernel_of_base {f : ℝ → ℝ} {lam : ℝ} (h : Smooth2 f)
    (hl : 0 ≤ lam) (hn : ∀ x, 0 ≤ f x) (hd : deriv f 0 = 0)
    (hneg : ∀ x : ℝ, 0 < x → deriv f x < 0)
    (he : ∀ x, qFun lam f (-x) = qFun lam f x) (ho : QOrder (qFun lam f) 0) :
    OrderedKernel (qFun lam f) 0 := by
  refine ⟨le_rfl, (continuous_const.mul h.cont).sub h.cont2, he, ?_, ho⟩
  intro x hx
  have hi : 0 ≤ ∫ y in (0 : ℝ)..x, lam * f y :=
    intervalIntegral.integral_nonneg hx.le fun y _ => mul_nonneg hl (hn y)
  unfold prim qFun
  rw [intervalIntegral.integral_sub ((continuous_const.mul h.cont).intervalIntegrable _ _)
    (h.cont2.intervalIntegrable _ _),
    intervalIntegral.integral_deriv_eq_sub (fun y _ => h.dd y) (h.cont2.intervalIntegrable _ _), hd]
  linarith [hneg x hx]

/-! ### The initial radial marginal

Put a = R^(-k). For the rescaled tail use y = a x^k and translate the integration variable.
-/

def decay (k : ℕ) (a x : ℝ) := Real.exp (-a * x ^ k)
def integrand (k : ℕ) (a x : ℝ) := x * decay k a x
def tail (k : ℕ) (a x : ℝ) := ∫ r in Ioi |x|, integrand k a r
def initialF (c a : ℝ) (k : ℕ) (x : ℝ) := c * tail k a x
def rate (k : ℕ) (a x : ℝ) := a * k * x ^ (k - 2)

section Base
variable {a c lam : ℝ} {k : ℕ}

theorem integrable_radial (ha : 0 < a) (hk : 2 ≤ k) :
    IntegrableOn (integrand k a) (Ioi 0) := by
  have hp : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (by norm_num) hp ha
  simpa only [Real.rpow_one, Real.rpow_natCast, integrand, decay] using hi

theorem odd_integrand (hk : Even k) (a : ℝ) : ∀ x, integrand k a (-x) = -integrand k a x := by
  intro x
  simp only [integrand, decay, hk.neg_pow, neg_mul]

theorem cont_integrand (k : ℕ) (a : ℝ) : Continuous (integrand k a) := by
  unfold integrand decay
  fun_prop

theorem tail_formula (ha : 0 < a) (hk : 2 ≤ k) (he : Even k) (x : ℝ) :
    tail k a x = tail k a 0 - prim (integrand k a) x := by
  have hi := integrable_radial ha hk
  have h := setIntegral_union (μ := volume) (Ioc_disjoint_Ioi_same (a := (0:ℝ)) (b := |x|))
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi (abs_nonneg x)))
  rw [Ioc_union_Ioi_eq_Ioi (abs_nonneg x), ← intervalIntegral.integral_of_le (abs_nonneg x)] at h
  have hp : prim (integrand k a) x = prim (integrand k a) |x| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    rw [abs_of_nonpos hx]
    have heq := intervalIntegral.integral_comp_neg (a := 0) (b := x) (integrand k a)
    simp only [odd_integrand he a, intervalIntegral.integral_neg, neg_zero] at heq
    rw [intervalIntegral.integral_symm (a := 0) (b := -x)] at heq
    exact neg_injective heq
  rw [hp]
  unfold tail prim
  rw [abs_zero]
  linarith

theorem tail_nonneg (k : ℕ) (a x : ℝ) : 0 ≤ tail k a x := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro r hr
  exact mul_nonneg ((abs_nonneg x).trans hr.le) (Real.exp_pos _).le

theorem hasDeriv_tail (ha : 0 < a) (hk : 2 ≤ k) (he : Even k) (x : ℝ) :
    HasDerivAt (tail k a) (-integrand k a x) x := by
  rw [show tail k a = fun y => tail k a 0 - prim (integrand k a) y from
    funext (tail_formula ha hk he)]
  simpa only [zero_sub] using
    (hasDerivAt_const x (tail k a 0)).sub (hasDeriv_prim (cont_integrand k a) x)

theorem hasDeriv_decay (hk : 2 ≤ k) (a x : ℝ) :
    HasDerivAt (decay k a) (-(rate k a x * integrand k a x)) x := by
  have hd := (((hasDerivAt_id' x).fun_pow k).const_mul (-a)).exp
  convert hd using 1
  unfold rate integrand decay
  rw [show k - 1 = k - 2 + 1 by omega, pow_succ]
  ring

theorem tail_bound (ha : 0 < a) (hk : 2 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    rate k a x * tail k a x ≤ decay k a x := by
  have hi := (integrable_radial ha hk).mono_set (Ioi_subset_Ioi hx)
  have hl := intervalIntegral_tendsto_integral_Ioi x hi
    (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop)
  unfold tail
  rw [abs_of_nonneg hx]
  apply le_of_tendsto (hl.const_mul (rate k a x))
  filter_upwards [eventually_ge_atTop x] with y hy
  change rate k a x * (∫ r in x..y, integrand k a r) ≤ _
  rw [← intervalIntegral.integral_const_mul]
  have hc : Continuous (fun r => rate k a r * integrand k a r) := by
    unfold rate integrand decay
    fun_prop
  have hu := intervalIntegral.integral_mono_on (μ := volume) hy
    ((continuous_const (y := rate k a x) |>.mul (cont_integrand k a)).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) (fun r hr => by
      have hr₀ := hx.trans hr.1
      have hle : rate k a x ≤ rate k a r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hr.1 _) (by positivity)
      exact mul_le_mul_of_nonneg_right hle (mul_nonneg hr₀ (Real.exp_pos _).le))
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := y)
    (f := fun r => -decay k a r) (f' := fun r => rate k a r * integrand k a r)
    (fun r _ => by simpa only [neg_neg] using (hasDeriv_decay hk a r).neg)
    (hc.intervalIntegrable _ _)
  exact hu.trans (by rw [hd]; linarith [show 0 < decay k a y from Real.exp_pos _])

theorem initial_deriv (ha : 0 < a) (hk : 2 ≤ k) (he : Even k) (c : ℝ) :
    deriv (initialF c a k) = fun x => -c * integrand k a x := by
  funext x
  unfold initialF
  rw [((hasDeriv_tail ha hk he x).const_mul c).deriv]
  ring

theorem hasDeriv_integrand (hk : 2 ≤ k) (a x : ℝ) :
    HasDerivAt (integrand k a) (decay k a x * (1 - a * k * x ^ k)) x := by
  have hd := (hasDerivAt_id' x).fun_mul (hasDeriv_decay hk a x)
  have heq : x ^ (k - 2) * x ^ 2 = x ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  convert hd using 1
  unfold rate integrand
  conv_lhs => rw [← heq]
  ring

theorem initial_second (ha : 0 < a) (hk : 2 ≤ k) (he : Even k) (c : ℝ) :
    deriv (deriv (initialF c a k)) =
      fun x => -c * (decay k a x * (1 - a * k * x ^ k)) := by
  rw [initial_deriv ha hk he]
  exact funext fun x => ((hasDeriv_integrand hk a x).const_mul (-c)).deriv

theorem initial_smooth (ha : 0 < a) (hk : 2 ≤ k) (he : Even k) (c : ℝ) :
    Smooth2 (initialF c a k) := by
  refine ⟨fun x => ((hasDeriv_tail ha hk he x).const_mul c).differentiableAt, ?_, ?_⟩
  · rw [initial_deriv ha hk he]
    exact fun x => ((hasDeriv_integrand hk a x).const_mul (-c)).differentiableAt
  rw [initial_second ha hk he]
  unfold decay
  fun_prop

def translatedTail (k : ℕ) (y r : ℝ) :=
  (y+r)^((2:ℝ)/k-1) * Real.exp (-r)

theorem translated_eq (ha : 0 < a) (hk : 2 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    (∫ r in Ioi (0:ℝ), translatedTail k (a*x^k) r) =
      ((k:ℝ)*a^((2:ℝ)/k)) * (tail k a x / decay k a x) := by
  let g : ℝ → ℝ := fun r => a*r^k
  let U : ℝ → ℝ := fun t => t^((2:ℝ)/k-1) * Real.exp (-t)
  have hk₀ : 0 < k := by omega
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk₀
  have hmono : StrictMonoOn g (Ici 0) := by
    intro r hr t _ hrt
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hrt hr hk₀.ne') ha
  have himage : g '' Ioi x = Ioi (a*x^k) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨r,hr,rfl⟩
      exact hmono hx (hx.trans (le_of_lt hr)) hr
    intro t ht
    have ht₀ : 0 < t := lt_of_le_of_lt (by positivity : 0 ≤ a*x^k) ht
    let r := (t/a)^((k:ℝ)⁻¹)
    have hr : 0 < r := by unfold r; positivity
    have he : g r = t := by
      unfold g r
      rw [← Real.rpow_natCast,← Real.rpow_mul (div_pos ht₀ ha).le,inv_mul_cancel₀ hK.ne',
        Real.rpow_one,mul_div_cancel₀ _ ha.ne']
    exact ⟨r, (hmono.lt_iff_lt hx hr.le).mp (by rw [he];exact ht),he⟩
  have hd : ∀ r ∈ Ioi x, HasDerivWithinAt g (a*(k*r^(k-1))) (Ioi x) r := by
    intro r _
    simpa only [mul_one] using (((hasDerivAt_id' r).pow k).const_mul a).hasDerivWithinAt
      (s := Ioi x)
  have h := integral_image_eq_integral_abs_deriv_smul (f' := fun r => a*(k*r^(k-1)))
    measurableSet_Ioi hd (hmono.injOn.mono (fun _ h => hx.trans (le_of_lt h))) U
  rw [himage] at h
  have he : (fun r => a*x^k+r) ⁻¹' Ioi (a*x^k) = Ioi 0 := by ext;simp
  have ht := (measurePreserving_add_left volume (a*x^k)).setIntegral_preimage_emb
    (Homeomorph.addLeft _).measurableEmbedding U (Ioi (a*x^k))
  rw [he,h] at ht
  have hu : (fun r => U (a*x^k+r)) = fun r => decay k a x * translatedTail k (a*x^k) r := by
    ext r
    unfold U decay translatedTail
    rw [neg_add,Real.exp_add,neg_mul]
    ring
  change (∫ r in Ioi (0:ℝ), U (a*x^k+r)) = _ at ht
  rw [hu,integral_const_mul] at ht
  have hpos : 0 < decay k a x := Real.exp_pos _
  rw [← mul_div_assoc,eq_div_iff hpos.ne',mul_comm,ht,tail,abs_of_nonneg hx,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr₀ : 0 < r := hx.trans_lt hr
  have he' : (a*r^k)^((2:ℝ)/k-1) = (a^((2:ℝ)/k) * r^2)/(a*r^k) := by
    rw [Real.rpow_sub (by positivity),Real.rpow_one,Real.mul_rpow ha.le (by positivity),
      ← Real.rpow_natCast_mul hr₀.le,mul_div_cancel₀ _ hK.ne',Real.rpow_two]
  have hk' : r^(k-1) = r^k / r := by
    rw [eq_div_iff hr₀.ne',← pow_succ,Nat.sub_add_cancel hk₀]
  unfold U g integrand decay
  dsimp only
  rw [smul_eq_mul,abs_of_pos (by positivity : 0 < a*((k:ℝ)*r^(k-1))),he',hk',neg_mul]
  field_simp

theorem translated_integrable (ha : 0 < a) (hk : 2 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (translatedTail k (a*x^k)) (Ioi (0:ℝ)) := by
  by_contra hi
  have h := translated_eq ha hk hx
  rw [integral_undef hi] at h
  have hpos : 0 < tail k a x := by
    rw [tail,abs_of_nonneg hx]
    have hi' := (integrable_radial ha hk).mono_set (Ioi_subset_Ioi hx)
    apply (integral_pos_iff_support_of_nonneg_ae _ hi').mpr
    · apply (show 0 < volume (Ioi x) from isOpen_Ioi.measure_pos _ nonempty_Ioi).trans_le
      rw [Measure.restrict_apply (measurableSet_support (cont_integrand k a).measurable)]
      apply measure_mono
      intro r hr
      exact ⟨(mul_pos (hx.trans_lt hr) (Real.exp_pos _)).ne',hr⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (mul_pos (hx.trans_lt hr) (Real.exp_pos _)).le
  have hk₀ : 0 < k := by omega
  have hd : 0 < decay k a x := Real.exp_pos _
  exact (show 0 < ((k:ℝ)*a^((2:ℝ)/k)) * (tail k a x / decay k a x) by positivity).ne h

theorem tail_ratio (ha : 0 < a) (hk : 2 ≤ k) (_he : Even k) :
    AntitoneOn (fun x => tail k a x / decay k a x) (Ici 0) := by
  intro x hx y hy hxy
  have hK : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk₀ : 0 < (k:ℝ) := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ) * a^((2:ℝ)/k))
  dsimp only
  rw [← translated_eq ha hk (show 0 ≤ y from hy),← translated_eq ha hk (show 0 ≤ x from hx)]
  apply setIntegral_mono_on (translated_integrable ha hk hy) (translated_integrable ha hk hx)
    measurableSet_Ioi
  intro r hr
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hx' : 0 ≤ x := hx
  have hr' : 0 < r := hr
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx' hxy k) ha.le) le_rfl)
    (sub_nonpos.mpr ((div_le_one hk₀).mpr hK))

def factor (k : ℕ) (a lam x : ℝ) := 1 - a * k * x ^ k + lam * (tail k a x / decay k a x)

theorem q_factor (ha : 0 < a) (hk : 2 ≤ k) (he : Even k) (c lam x : ℝ) :
    qFun lam (initialF c a k) x = c * decay k a x * factor k a lam x := by
  unfold qFun
  rw [initial_second ha hk he]
  have hp : 0 < decay k a x := Real.exp_pos _
  unfold initialF factor
  field_simp
  ring

/-- The translated-tail identity in the parameter a = 1 / R^k. -/
theorem q_translated (ha : 0 < a) (hk : 2 ≤ k) (he : Even k) (hc : 0 < c)
    (lam : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    c⁻¹ * Real.exp (a*x^k) * qFun lam (initialF c a k) x =
      1 - k * (a*x^k) + lam / ((k:ℝ)*a^((2:ℝ)/k)) *
        ∫ r in Ioi (0:ℝ), translatedTail k (a*x^k) r := by
  have hk₀ : 0 < k := by omega
  rw [q_factor ha hk he,translated_eq ha hk hx]
  unfold factor decay
  rw [neg_mul,Real.exp_neg]
  field_simp

theorem factor_strict (ha : 0 < a) (hk : 2 ≤ k) (he : Even k) (hl : 0 ≤ lam) :
    StrictAntiOn (factor k a lam) (Ici 0) := by
  intro x hx y hy hxy
  have hk₀ : 0 < k := by omega
  exact add_lt_add_of_lt_of_le
    (sub_lt_sub_left (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx hk₀.ne')
      (show 0 < a * (k:ℝ) by positivity)) _)
    (mul_le_mul_of_nonneg_left (tail_ratio ha hk he hx hy hxy.le) hl)

theorem factor_anti (ha : 0 < a) (hk : 2 ≤ k) (he : Even k) (hl : 0 ≤ lam) :
    AntitoneOn (factor k a lam) (Ici 0) :=
  (factor_strict ha hk he hl).antitoneOn

theorem initial_order (ha : 0 < a) (hk : 2 ≤ k) (he : Even k) (hc : 0 < c) (hl : 0 ≤ lam) :
    QOrder (qFun lam (initialF c a k)) 0 := by
  constructor
  · apply pos_of_mul_pos_right _ (by positivity : 0 ≤ c⁻¹ * Real.exp (a*0^k))
    rw [q_translated ha hk he hc lam le_rfl,zero_pow (show k ≠ 0 by omega),
      mul_zero,mul_zero,sub_zero]
    apply add_pos_of_pos_of_nonneg one_pos
    apply mul_nonneg (by positivity)
    apply setIntegral_nonneg measurableSet_Ioi
    intro r hr
    have hr' : 0 < r := hr
    unfold translatedTail
    positivity
  intro u s hu hus hs hpos
  rw [q_factor ha hk he] at hpos
  rw [q_factor ha hk he, q_factor ha hk he]
  have hp : 0 < c * decay k a s := mul_pos hc (Real.exp_pos _)
  have hfs : 0 ≤ factor k a lam s := nonneg_of_mul_nonneg_right hpos hp
  have he' : decay k a s ≤ decay k a u :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hu hus k) (neg_nonpos.mpr ha.le))
  exact mul_le_mul (mul_le_mul_of_nonneg_left he' hc.le)
    (factor_anti ha hk he hl hu hs hus) hfs (mul_pos hc (Real.exp_pos _)).le

/-- The base case of Lemma 3.6 for every even k ≥ 2. -/
theorem initial_kernel (ha : 0 < a) (hk : 2 ≤ k) (he : Even k) (hc : 0 < c) (hl : 0 ≤ lam) :
    OrderedKernel (qFun lam (initialF c a k)) 0 := by
  apply kernel_of_base (initial_smooth ha hk he c) hl
  · exact fun x => mul_nonneg hc.le (tail_nonneg k a x)
  · rw [initial_deriv ha hk he]
    simp [integrand]
  · intro x hx
    rw [initial_deriv ha hk he]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (mul_pos hx (Real.exp_pos _))
  · intro x
    unfold qFun
    rw [initial_second ha hk he]
    simp only [initialF, tail, abs_neg, decay, he.neg_pow]
  exact initial_order ha hk he hc hl

/-- Preserve the sign of the derivative of the residual marginal at each
step. This gives primitive positivity for the next step directly by FTC. -/
theorem radial_recur (ha : 0 < a) (hk : 2 ≤ k) (he : Even k)
    (hc : 0 < c) (hl : 0 ≤ lam) {ts : List ℝ} (ht : Admissible ts) :
    let f := boxes ts (initialF c a k)
    (∀ x, 0 ≤ f x) ∧ (∀ x, f (-x) = f x) ∧
    (∀ x, 0 < x → deriv f x < 0) ∧ OrderedKernel (qFun lam f) (topWidth ts) := by
  induction ts with
  | nil =>
    refine ⟨fun x => mul_nonneg hc.le (tail_nonneg _ _ x),?_,?_,initial_kernel ha hk he hc hl⟩
    · intro x
      simp only [boxes,initialF,tail,abs_neg]
    intro x hx
    rw [boxes,initial_deriv ha hk he]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (mul_pos hx (Real.exp_pos _))
  | cons t ts ih =>
    obtain ⟨hn,he',hneg,h⟩ := ih ht.2.2
    let f := boxes ts (initialF c a k)
    have hs := (initial_smooth ha hk he c).iterate ts
    have ht₀ := ht.1
    have hn' (x) : 0 ≤ box t f x :=
      intervalIntegral.integral_nonneg (show x-t ≤ x+t by linarith) (fun r _ => hn r)
    have ha' : StrictAntiOn f (Ici 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _) hs.cont.continuousOn
      rw [interior_Ici]
      exact hneg
    have hneg' (x : ℝ) (hx : 0 < x) : deriv (box t f) x < 0 := by
      have habs : f |x-t| = f (x-t) := by
        rcases le_total 0 (x-t) with hu|hu
        · rw [abs_of_nonneg hu]
        rw [abs_of_nonpos hu]
        exact he' _
      rw [(hasDeriv_box hs.cont t x).deriv,sub_neg]
      change f (x+t) < f (x-t)
      rw [← habs]
      exact ha' (abs_nonneg (x-t)) (add_pos hx ht₀).le (abs_lt.mpr ⟨by linarith,by linarith⟩)
    have hd : deriv (box t f) 0 = 0 := by
      rw [(hasDeriv_box hs.cont t 0).deriv,zero_add,zero_sub,he',sub_self]
    have hq : qFun lam (box t f) = box t (qFun lam f) := hs.q_box _ _
    refine ⟨hn',even_box he' _,hneg',ht₀.le,?_,?_,?_,?_⟩
    · rw [boxes,hq]
      exact continuous_box h.cont t
    · rw [boxes,hq]
      exact even_box h.even t
    · intro x hx
      have hs' := hs.convolve t
      have hi : 0 ≤ ∫ y in (0:ℝ)..x, lam * box t f y :=
        intervalIntegral.integral_nonneg hx.le (fun y _ => mul_nonneg hl (hn' y))
      change 0 < prim (qFun lam (box t f)) x
      unfold prim qFun
      rw [intervalIntegral.integral_sub ((continuous_const.mul hs'.cont).intervalIntegrable _ _)
        (hs'.cont2.intervalIntegrable _ _),intervalIntegral.integral_deriv_eq_sub
        (fun y _ => hs'.dd y) (hs'.cont2.intervalIntegrable _ _),hd]
      linarith [hneg' x hx]
    · rw [boxes,hq,topWidth]
      constructor
      · unfold box
        rw [sub_self]
        exact h.positive _ (add_pos ht₀ ht₀)
      intro u s hu hus hts hpos
      have hanti := h.box_outside ht₀ ht.2.1 hts hpos
      rcases le_total t u with htu|hut
      · exact hanti ⟨htu,hus⟩ (right_mem_Icc.mpr hts) hus
      exact (hanti (left_mem_Icc.mpr hts) (right_mem_Icc.mpr hts) hts).trans
        (h.box_inside ht.2.1 hu hut)

end Base

/-! ### Order-independent finite convolution -/

theorem boxes_cont {f : ℝ → ℝ} (h : Continuous f) (ts : List ℝ) : Continuous (boxes ts f) := by
  induction ts with
  | nil => exact h
  | cons t ts ih => exact continuous_box ih t

theorem box_box {f : ℝ → ℝ} (h : Continuous f) (u t x : ℝ) :
    box u (box t f) x = box t (prim f) (x+u) - box t (prim f) (x-u) := by
  have hp : Continuous (prim f) :=
    continuous_iff_continuousAt.mpr fun y => (hasDeriv_prim h y).continuousAt
  have hd (y : ℝ) : HasDerivAt (box t (prim f)) (box t f y) y := by
    rw [box_eq h]
    exact hasDeriv_box hp _ _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    ((continuous_box h t).intervalIntegrable _ _)

theorem box_comm {f : ℝ → ℝ} (h : Continuous f) (u t : ℝ) :
    box u (box t f) = box t (box u f) := by
  funext x
  have hp : Continuous (prim f) :=
    continuous_iff_continuousAt.mpr fun y => (hasDeriv_prim h y).continuousAt
  rw [box_box h, box_box h, box_eq hp, box_eq hp, box_eq hp, box_eq hp]
  ring_nf

theorem boxes_perm {f : ℝ → ℝ} (h : Continuous f) {xs ys : List ℝ} (hp : xs.Perm ys) :
    boxes xs f = boxes ys f := by
  induction hp with
  | nil => rfl
  | cons t _ ih => exact congrArg (box t) ih
  | swap x y ts => exact box_comm (boxes_cont h ts) y x
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem sort_widths (ts : List ℝ) (hp : ∀ x ∈ ts, 0 < x) :
    ∃ us : List ℝ, us.Perm ts ∧ Admissible us ∧ (∀ x ∈ ts, x ≤ topWidth us) ∧
      (topWidth us = 0 ∨ topWidth us ∈ ts) := by
  let r := fun x y : ℝ => decide (y ≤ x)
  have hsort := List.sorted_mergeSort (le := r)
    (by intro x y z; simp only [r, decide_eq_true_eq]; exact fun h₁ h₂ => h₂.trans h₁)
    (by intro x y; simp [r, le_total y x]) ts
  have hs : (ts.mergeSort r).Pairwise (fun x y => y ≤ x) := by
    simpa only [r, decide_eq_true_eq] using hsort
  have hperm := List.mergeSort_perm ts r
  have hp' : ∀ x ∈ ts.mergeSort r, 0 < x := fun x hx => hp x (hperm.mem_iff.mp hx)
  have had : ∀ us : List ℝ, us.Pairwise (fun x y => y ≤ x) →
      (∀ x ∈ us, 0 < x) → Admissible us := by
    intro us
    induction us with
    | nil => exact fun _ _ => trivial
    | cons t us ih =>
      intro hs' hpos
      obtain ⟨hmax, hrest⟩ := List.pairwise_cons.mp hs'
      have ht := hpos t (by simp)
      refine ⟨ht, ?_, ih hrest (fun x hx => hpos x (by simp [hx]))⟩
      cases us with
      | nil => exact ht.le
      | cons t' us => exact hmax t' (by simp)
  refine ⟨_, hperm, had _ hs hp', ?_, ?_⟩
  · intro x hx
    have hm := hperm.mem_iff.mpr hx
    generalize heq : ts.mergeSort r = us at hm hs ⊢
    cases us with
    | nil => simp at hm
    | cons t us =>
      rcases List.mem_cons.mp hm with hxt | hxt
      · exact hxt.le
      · exact (List.pairwise_cons.mp hs).1 x hxt
  · generalize heq : ts.mergeSort r = us at hperm ⊢
    cases us with
    | nil => exact .inl rfl
    | cons t us => exact .inr (hperm.mem_iff.mp (by simp [topWidth]))

/-- The marginal used in the manuscript, with radial scale R and mass factor c. -/
def radialMarginal (R c : ℝ) (k : ℕ) (x : ℝ) :=
  c * ∫ r in Ioi |x|, r * Real.exp (-(r / R) ^ k)

theorem marginal_eq (R c : ℝ) (k : ℕ) : radialMarginal R c k = initialF c (R ^ k)⁻¹ k := by
  funext x
  have he (r : ℝ) : -(r / R) ^ k = -(R ^ k)⁻¹ * r ^ k := by
    rw [div_pow, div_eq_mul_inv, neg_mul, mul_comm (r ^ k)]
  simp only [radialMarginal, initialF, tail, integrand, decay, he]

/-- Step 2 in the paper, for any ordering of the half-widths and also for the
empty list. The last two hypotheses say t is the largest width, or zero if
there are no intervals. -/
theorem radial_order {R c lam t : ℝ} {k : ℕ} {ts : List ℝ}
    (hR : 0 < R) (hc : 0 < c) (hk : 2 ≤ k) (he : Even k) (hl : 0 ≤ lam)
    (hp : ∀ x ∈ ts, 0 < x)
    (hmax : ∀ x ∈ ts, x ≤ t) (hm : t = 0 ∨ t ∈ ts) :
    OrderedKernel (qFun lam (boxes ts (radialMarginal R c k))) t := by
  obtain ⟨us,hperm,had,hub,hmem⟩ := sort_widths ts hp
  have h₀ : 0 ≤ t := hm.elim (fun h => h.symm.le) fun h => (hp t h).le
  have ha : 0 < (R ^ k)⁻¹ := by positivity
  have ho := (radial_recur ha hk he hc hl had).2.2.2
  have heq : topWidth us = t := by
    apply le_antisymm
    · exact hmem.elim (fun h => h.le.trans h₀) (hmax _)
    · exact hm.elim (fun h => h.le.trans ho.width) (hub _)
  rw [marginal_eq, ← boxes_perm (initial_smooth ha hk he c).cont hperm,
    ← heq]
  exact ho

theorem radial_qorder {R c lam t : ℝ} {k : ℕ} {ts : List ℝ}
    (hR : 0 < R) (hc : 0 < c) (hk : 2 ≤ k) (he : Even k) (hl : 0 ≤ lam)
    (hp : ∀ x ∈ ts, 0 < x)
    (hmax : ∀ x ∈ ts, x ≤ t) (hm : t = 0 ∨ t ∈ ts) :
    QOrder (qFun lam (boxes ts (radialMarginal R c k))) t :=
  (radial_order hR hc hk he hl hp hmax hm).order

end Lp.Width
end

#print axioms Lp.Width.radial_qorder

