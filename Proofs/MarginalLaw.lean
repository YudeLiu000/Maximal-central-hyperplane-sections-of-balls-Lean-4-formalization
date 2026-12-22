import ProfileDensity
import Mathlib.Analysis.Convex.Continuous

/-! The one-dimensional marginal of an independent rotation-invariant
remainder. The profile need only be convex on the open half-line.
Its value at zero never affects an integral. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers

def addLaw (ν μ : Measure ℝ) : Measure ℝ :=
  (ν.prod μ).map (fun z => z.1+z.2)

instance addLaw_prob (ν μ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (addLaw ν μ) := Measure.isProbabilityMeasure_map (by fun_prop)

theorem offset_sum (ν μ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {H : ℝ → ℝ} (h : TestControl H) (x : ℝ) :
    offset (addLaw ν μ) H x = offset ν (offset μ H) x := by
  obtain ⟨B,hB⟩ := h.bounded
  have hc := h.cont
  have hi : Integrable (fun z : ℝ × ℝ => H (x+(z.1+z.2))) (ν.prod μ) :=
    (integrable_const B).mono' (by fun_prop) (Eventually.of_forall fun _ => hB _)
  unfold offset addLaw
  rw [integral_map (by fun_prop) (by fun_prop),integral_prod _ hi]
  simp_rw [add_assoc]

structure RadialMarginal (ν : Measure ℝ) (G : ℝ → ℝ) : Prop where
  anti : AntitoneOn G (Ioi 0)
  convex : ConvexOn ℝ (Ioi 0) G
  nonneg : ∀ y, 0 < y → 0 ≤ G y
  integ : Integrable (fun x : ℝ => G (x^2))
  law : ν = volume.withDensity (fun x : ℝ => ENNReal.ofReal (G (x^2)))

namespace RadialMarginal
variable {ν : Measure ℝ} {G : ℝ → ℝ}

theorem away (t : ℝ) : ∀ᵐ x : ℝ, x ≠ t := by simp [ae_iff]

theorem marginal_nn (h : RadialMarginal ν G) :
    ∀ᵐ x : ℝ, 0 ≤ G (x^2) :=
  (away 0).mono fun _ hx => h.nonneg _ (sq_pos_of_ne_zero hx)

theorem marginal_int (h : RadialMarginal ν G) (f : ℝ → ℝ) :
    (∫ x, f x ∂ν) = ∫ x, G (x^2) * f x := by
  rw [h.law,integral_withDensity_eq_integral_toReal_smul₀
    h.integ.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [h.marginal_nn] with x hx
  rw [ENNReal.toReal_ofReal hx,smul_eq_mul]

variable [IsProbabilityMeasure ν]

theorem mass (h : RadialMarginal ν G) : (∫ x : ℝ, G (x^2)) = 1 := by
  simpa using (h.marginal_int (fun _ => 1)).symm

theorem offset_law (h : RadialMarginal ν G) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {H : ℝ → ℝ} (hc : TestControl H) (x : ℝ) :
    offset (addLaw ν μ) H x = ∫ y, G (y^2) * offset μ H (x-y) := by
  rw [offset_sum ν μ hc,offset,h.marginal_int,← integral_neg_eq_self]
  simp_rw [neg_sq, ← sub_eq_add_neg]

theorem positive_at (h : RadialMarginal ν G) :
    ∃ t : ℝ, 0 < t ∧ 0 < G (t^2) := by
  by_contra! hn
  have he : (∫ x : ℝ, G (x^2)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h.marginal_nn,away 0] with x hx hx'
    exact le_antisymm (by simpa using hn |x| (abs_pos.mpr hx')) hx
  exact one_ne_zero (h.mass.symm.trans he)

theorem small_at (h : RadialMarginal ν G) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ G t < ε := by
  by_contra! hn
  have hi : IntegrableOn (fun _ => ε) (Ioc (0:ℝ) (2/ε)) := continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hh := setIntegral_mono_on hi h.integ.integrableOn
    measurableSet_Ioc (fun x hx => hn (x^2) (sq_pos_of_pos hx.1))
  have he := hh.trans (setIntegral_le_integral h.integ h.marginal_nn)
  rw [h.mass,setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,div_mul_cancel₀ _ hε.ne'] at he
  norm_num at he

theorem vanish (h : RadialMarginal ν G) : Tendsto G atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact hb.trans_le (h.nonneg _ hx)
  intro b hb
  obtain ⟨t,ht,hs⟩ := h.small_at hb
  filter_upwards [eventually_ge_atTop t] with x hx
  exact (h.anti ht (ht.trans_le hx) hx).trans_lt hs

omit [IsProbabilityMeasure ν] in
theorem cont (h : RadialMarginal ν G) {y : ℝ} (hy : 0 < y) : ContinuousAt G y :=
  (h.convex.continuousOn isOpen_Ioi).continuousAt (isOpen_Ioi.mem_nhds hy)

theorem drop (h : RadialMarginal ν G) {x : ℝ} (hx : 0 < x) :
    ∃ t : ℝ, 0 < t ∧ G ((2*x+t)^2) < G (t^2) := by
  obtain ⟨r,hr,hs⟩ := h.positive_at
  obtain ⟨z,hz,hz'⟩ := h.small_at hs
  by_contra! hn
  have hi (n : ℕ) : G (r^2) ≤ G ((2*x*n+r)^2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      exact ih.trans (by
        rw [Nat.cast_succ,show 2*x*((n:ℝ)+1)+r = 2*x+(2*x*n+r) by ring]
        exact hn _ (by positivity))
  obtain ⟨n,hn'⟩ := exists_nat_gt (√z / (2*x))
  have hl := (div_lt_iff₀ (by positivity : 0 < 2*x)).mp hn'
  have hq : z ≤ (2*x*n+r)^2 := by
    have he := pow_le_pow_left₀ (Real.sqrt_nonneg z)
      (show √z ≤ 2*x*n+r by linarith) 2
    rwa [Real.sq_sqrt hz.le] at he
  exact hz'.not_ge ((hi n).trans (h.anti hz (hz.trans_le hq) hq))

end RadialMarginal
end Lp.Layers
end
