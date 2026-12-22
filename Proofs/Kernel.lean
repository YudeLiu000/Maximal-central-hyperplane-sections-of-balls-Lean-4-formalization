import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Lemmas 3.5 and 3.1: from weak comparison at fixed
product to strict comparison under a mixing integral. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace Lp.PairKernel

def ray (K : ℝ → ℝ → ℝ) (r x : ℝ) := K x (r/x)

/-- Only used on the positive half-line. No strict comparison is assumed. -/
structure Profile (K : ℝ → ℝ → ℝ) (c : ℝ) : Prop where
  swap : ∀ a b : ℝ, 0 < a → 0 < b → K a b = K b a
  analytic : ∀ r : ℝ, 0 < r → AnalyticOnNhd ℝ (ray K r) (Ioi 0)
  decay : ∀ r : ℝ, 0 < r → Tendsto (ray K r) atTop (𝓝 0)
  positive : ∀ a b : ℝ, 0 < a → 0 < b → 0 < K a b
  ordered : ∀ r : ℝ, 0 < r → ∀ x : ℝ, 0 < x → c ≤ x → r ≤ x^2 →
    ∀ y : ℝ, x ≤ y → ray K r y ≤ ray K r x

variable {c r x y : ℝ} {K : ℝ → ℝ → ℝ}

theorem Profile.on_segment (h : Profile K c) (hr : 0 < r)
    (hx : 0 < x) (hc : c ≤ x) (hs : r ≤ x^2) (y : ℝ) :
    AntitoneOn (ray K r) (Icc x y) := by
  intro u hu v _ huv
  exact h.ordered r hr u (hx.trans_le hu.1) (hc.trans hu.1)
    (hs.trans (pow_le_pow_left₀ hx.le hu.1 2)) v huv

/-- Interior derivative consequence of the comparison. The passage to
strictness only uses closed-segment order, including both endpoints. -/
theorem Profile.weak (h : Profile K c) (r : ℝ) (hr : 0 < r)
    (x : ℝ) (hx : 0 < x) (hc : c < x) (hs : r < x^2) :
    deriv (ray K r) x ≤ 0 := by
  let S := {y : ℝ | 0 < y ∧ c < y ∧ r < y^2}
  have ho : IsOpen S :=
    (isOpen_lt continuous_const continuous_id).inter
      ((isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const (continuous_id.pow 2)))
  have hm : AntitoneOn (ray K r) S := fun a ha b _ hab =>
    h.ordered r hr a ha.1 ha.2.1.le ha.2.2.le b hab
  rw [← derivWithin_of_isOpen ho (show x ∈ S from ⟨hx,hc,hs⟩)]
  exact hm.derivWithin_nonpos

theorem Profile.strict (h : Profile K c) (hr : 0 < r)
    (hx : 0 < x) (hc : c ≤ x) (hs : r ≤ x^2) (hxy : x < y) :
    ray K r y < ray K r x := by
  have hm := h.on_segment hr hx hc hs y
  have h₁ : x ∈ Icc x y := left_mem_Icc.mpr hxy.le
  have h₂ : y ∈ Icc x y := right_mem_Icc.mpr hxy.le
  refine lt_of_le_of_ne (hm h₁ h₂ hxy.le) ?_
  intro he
  obtain ⟨z,hxz,hzy⟩ := exists_between hxy
  have hloc : ray K r =ᶠ[𝓝 z] (fun _ => ray K r x) := by
    filter_upwards [Ioo_mem_nhds hxz hzy] with u hu
    have hu' : u ∈ Icc x y := Ioo_subset_Icc_self hu
    exact le_antisymm (hm h₁ hu' hu'.1) (he.ge.trans (hm hu' h₂ hu'.2))
  have hall : EqOn (ray K r) (fun _ => ray K r x) (Ioi 0) :=
    (h.analytic r hr).eqOn_of_preconnected_of_eventuallyEq
      (fun _ _ => analyticAt_const) isPreconnected_Ioi (hx.trans hxz) hloc
  have hev : ray K r =ᶠ[atTop] (fun _ => ray K r x) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    exact hall hu
  have hzero : ray K r x = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) (h.decay r hr)
  exact (h.positive x (r/x) hx (div_pos hr hx)).ne' hzero

/-- The actual radial application needs just symmetry and the conclusion of
the fixed-product lemma. This form avoids recovering strictness twice. -/
structure StrictProfile (K : ℝ → ℝ → ℝ) (c : ℝ) : Prop where
  swap : ∀ a b : ℝ, 0 < a → 0 < b → K a b = K b a
  strict : ∀ {r x y : ℝ}, 0 < r → 0 < x → c ≤ x → r ≤ x^2 → x < y →
    ray K r y < ray K r x

theorem Profile.toStrict (h : Profile K c) : StrictProfile K c :=
  ⟨h.swap,fun hr hx hc hs hxy => h.strict hr hx hc hs hxy⟩

theorem StrictProfile.compare (h : StrictProfile K c) {α β v : ℝ}
    (hβ : 0 < β) (hc : c ≤ β) (hab : β < α) (hv : v ∈ Ioo (0:ℝ) 1) :
    K α (β*v) < K (α*v) β := by
  have ha := hβ.trans hab
  have hr : 0 < α * (β*v) := mul_pos ha (mul_pos hβ hv.1)
  have hel : ray K (α*(β*v)) α = K α (β*v) := by
    unfold ray
    rw [mul_div_cancel_left₀ _ ha.ne']
  rw [← hel]
  rcases le_total (α*v) β with le | le
  · have hr' : α*(β*v) ≤ β^2 := by nlinarith [mul_le_mul_of_nonneg_right le hβ.le]
    have hs := h.strict hr hβ hc hr' hab
    have eq : α*(β*v)/β = α*v := by field_simp
    unfold ray at *
    rw [eq, h.swap _ _ hβ (mul_pos ha hv.1)] at hs
    exact hs
  · have hm := hβ.trans_le le
    have hr' : α*(β*v) ≤ (α*v)^2 := by nlinarith [mul_le_mul_of_nonneg_right le hm.le]
    have hs := h.strict hr hm (hc.trans le) hr' (mul_lt_of_lt_one_right ha hv.2)
    have eq : α*(β*v)/(α*v) = β := by have := hv.1; field_simp
    unfold ray at hs
    rw [eq] at hs
    exact hs

theorem Profile.compare (h : Profile K c) {α β v : ℝ}
    (hβ : 0 < β) (hc : c ≤ β) (hab : β < α) (hv : v ∈ Ioo (0:ℝ) 1) :
    K α (β*v) < K (α*v) β :=
  h.toStrict.compare hβ hc hab hv

def gain (K : ℝ → ℝ → ℝ) (α β v : ℝ) := K (α*v) β - K α (β*v)

/-- Any positive mixing measure supported inside the open unit interval
gives the strict sign, including the beta radial law in Lemma 3.1. -/
theorem StrictProfile.integral_pos (h : StrictProfile K c) {α β : ℝ} {μ : Measure ℝ}
    (hβ : 0 < β) (hc : c ≤ β) (hab : β < α)
    (hμ : 0 < μ (Ioo (0:ℝ) 1)) (hi : IntegrableOn (gain K α β) (Ioo 0 1) μ) :
    0 < ∫ v in Ioo (0:ℝ) 1, gain K α β v ∂μ := by
  have hpos (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : 0 < gain K α β v :=
    sub_pos.mpr (h.compare hβ hc hab hv)
  have hn : 0 ≤ᵐ[μ.restrict (Ioo (0:ℝ) 1)] gain K α β := by
    filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ioo] with v hv
    exact (hpos v hv).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr
  exact hμ.trans_le (measure_mono fun v hv => ⟨(hpos v hv).ne',hv⟩)

theorem Profile.integral_pos (h : Profile K c) {α β : ℝ} {μ : Measure ℝ}
    (hβ : 0 < β) (hc : c ≤ β) (hab : β < α)
    (hμ : 0 < μ (Ioo (0:ℝ) 1)) (hi : IntegrableOn (gain K α β) (Ioo 0 1) μ) :
    0 < ∫ v in Ioo (0:ℝ) 1, gain K α β v ∂μ :=
  h.toStrict.integral_pos hβ hc hab hμ hi

end Lp.PairKernel
end

