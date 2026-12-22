import Trapezoid
import Fold
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Section 3, Step 1. The actual interval convolution

Slicing by t = u+r yields both the ordinary and the signed convolution.
All integrals below are Lebesgue integrals. The endpoints may be included
or excluded since they have measure zero.
-/
open MeasureTheory Set
namespace Lp.Width
noncomputable section

variable {w z v t : ℝ} {Q : ℝ → ℝ}

/-- Lower and upper endpoints of [-w,w] ∩ [t-z,t+z], and the two
identities used to integrate 1 and u-r = 2u-t along that interval. -/
theorem strip_geometry (_hz : 0 < z) (hw : z < w) (ht : |t| ≤ w+z) :
    min w (t+z) - max (-w) (t-z) = trap w z t ∧
    min w (t+z) + max (-w) (t-z) - t = clip w z t := by
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  rcases le_total t (z-w) with h | h
  · unfold trap clip
    rw [min_eq_right (by linarith : t+z ≤ w), max_eq_left (by linarith : t-z ≤ -w),
        min_eq_left (by linarith : t ≤ w-z), max_eq_left h,
        abs_of_nonpos (by linarith : t ≤ 0), max_eq_left (by linarith : 0 ≤ w+z-(-t)),
        min_eq_right (by linarith : w+z-(-t) ≤ 2*z)]
    constructor <;> ring
  rcases le_total t (w-z) with h' | h'
  · have hx : |t| ≤ w-z := abs_le.mpr ⟨by linarith,h'⟩
    rw [trap_plateau hx, clip_plateau hx, min_eq_right (by linarith : t+z ≤ w),
      max_eq_right (by linarith : -w ≤ t-z)]
    constructor <;> ring
  · unfold trap clip
    rw [min_eq_left (by linarith : w ≤ t+z), max_eq_right (by linarith : -w ≤ t-z),
        min_eq_right h', max_eq_right (by linarith : z-w ≤ w-z),
        abs_of_nonneg (by linarith : 0 ≤ t), max_eq_left (by linarith : 0 ≤ w+z-t),
        min_eq_right (by linarith : w+z-t ≤ 2*z)]
    constructor <;> ring

private theorem cc_int {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ u in Icc a b, f u) = ∫ u in a..b, f u := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

/-- Convolution W of two closed interval indicators. -/
def intervalKernel (w z t : ℝ) :=
  ∫ u, (Icc (-w) w).indicator (fun _ => (1:ℝ)) u *
    (Icc (-z) z).indicator (fun _ => (1:ℝ)) (t-u)

theorem intervalKernel_strip (w z t : ℝ) :
    intervalKernel w z t = ∫ _ in Icc (-w) w ∩ Icc (t-z) (t+z), (1:ℝ) := by
  rw [intervalKernel,← integral_indicator (measurableSet_Icc.inter measurableSet_Icc)]
  apply integral_congr_ae
  filter_upwards with u
  have he : t-u ∈ Icc (-z) z ↔ u ∈ Icc (t-z) (t+z) := by
    rw [mem_Icc,mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  by_cases h : u ∈ Icc (-w) w
  · by_cases h' : u ∈ Icc (t-z) (t+z) <;> simp [h,he,h']
  simp [h]

private theorem strip_set (w z t : ℝ) :
    Icc (-w) w ∩ Icc (t-z) (t+z) = Icc (max (-w) (t-z)) (min w (t+z)) := by
  ext u
  simp only [mem_inter_iff, mem_Icc, max_le_iff, le_min_iff]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩⟩

theorem intervalKernel_eq (hz : 0 < z) (hw : z < w) (t : ℝ) :
    intervalKernel w z t = trap w z t := by
  rw [intervalKernel_strip,strip_set]
  rcases le_or_gt |t| (w+z) with ht | ht
  · have he := (strip_geometry hz hw ht).1
    have hle := sub_nonneg.mp ((trap_nonneg hz _ _).trans he.ge)
    rw [cc_int hle,intervalIntegral.integral_const,smul_eq_mul,mul_one,he]
  have hlt : min w (t+z) < max (-w) (t-z) := by
    rcases lt_abs.mp ht with hp | hn
    · exact lt_of_le_of_lt (min_le_left _ _) (lt_max_of_lt_right (by linarith))
    exact lt_of_le_of_lt (min_le_right _ _) (lt_max_of_lt_left (by linarith))
  rw [Icc_eq_empty_of_lt hlt,setIntegral_empty,trap_outside hz ht.le]

private theorem strip_affine (hz : 0 < z) (hw : z < w) (ht : |t| ≤ w+z)
    (a b k : ℝ) :
    (∫ u in Icc (-w) w ∩ Icc (t-z) (t+z), (a+b*(2*u-t))*k) =
      (a+b*clip w z t)*trap w z t*k := by
  let l := max (-w) (t-z)
  let r := min w (t+z)
  have h₂ : r+l-t = clip w z t := (strip_geometry hz hw ht).2
  have hle : l ≤ r := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ht
    exact max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
  have h₁ : r-l = trap w z t := by
    rw [← intervalKernel_eq hz hw,intervalKernel_strip,strip_set,cc_int hle,
      intervalIntegral.integral_const,smul_eq_mul,mul_one]
  have he : Continuous (fun x : ℝ => 2*x) := continuous_const.mul continuous_id
  have hc : Continuous (fun x : ℝ => 2*x-t) := (continuous_const.mul continuous_id).sub continuous_const
  have hc' : Continuous (fun x : ℝ => b*(2*x-t)) := continuous_const.mul hc
  have hx : Icc (-w) w ∩ Icc (t-z) (t+z) = Icc l r := strip_set _ _ _
  rw [hx, cc_int hle, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add (intervalIntegrable_const) (hc'.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (he.intervalIntegrable _ _)
      (intervalIntegrable_const),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul, ← h₁, ← h₂]
  ring

/-- An integral over a rectangle may be sliced at t=u+r. -/
theorem strip_change (hz : 0 < z) (hw : z < w)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ u in -w..w, ∫ r in -z..z, f u (u+r)) =
    ∫ t in -(w+z)..(w+z), ∫ u in Icc (-w) w ∩ Icc (t-z) (t+z), f u t := by
  let A := Icc (-w) w
  let B := Icc (-(w+z)) (w+z)
  let S := {p : ℝ × ℝ | p.2 ∈ Icc (p.1-z) (p.1+z)}
  let g : ℝ → ℝ → ℝ := fun u t => (Icc (u-z) (u+z)).indicator (f u) t
  have hs : MeasurableSet S := by
    have ha : Continuous (fun p : ℝ × ℝ => p.1-z) := continuous_fst.sub continuous_const
    have hb : Continuous (fun p : ℝ × ℝ => p.1+z) := continuous_fst.add continuous_const
    exact (isClosed_le ha continuous_snd).measurableSet.inter
      (isClosed_le continuous_snd hb).measurableSet
  have hg : Function.uncurry g = S.indicator (Function.uncurry f) := by
    funext p
    by_cases h : p ∈ S
    · have h' : p.2 ∈ Icc (p.1-z) (p.1+z) := h
      exact (indicator_of_mem h' (f p.1)).trans (indicator_of_mem h (Function.uncurry f)).symm
    · have h' : p.2 ∉ Icc (p.1-z) (p.1+z) := h
      exact (indicator_of_notMem h' (f p.1)).trans (indicator_of_notMem h (Function.uncurry f)).symm
  have hint : Integrable (Function.uncurry g) ((volume.restrict A).prod (volume.restrict B)) := by
    rw [hg, Measure.prod_restrict]
    have hcomp : IsCompact (A ×ˢ B) := isCompact_Icc.prod isCompact_Icc
    have hint' : IntegrableOn (Function.uncurry f) (A ×ˢ B) (volume.prod volume) :=
      hf.continuousOn.integrableOn_compact hcomp
    exact hint'.integrable.indicator hs
  rw [← cc_int (by linarith : -w ≤ w), ← cc_int (by linarith : -(w+z) ≤ w+z)]
  calc
    _ = ∫ u in A, ∫ t in B, g u t := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      have hs' : Icc (u-z) (u+z) ⊆ B := by
        intro t ht
        exact ⟨by linarith [hu.1, ht.1], by linarith [hu.2, ht.2]⟩
      change (∫ r in -z..z, f u (u+r)) =
        ∫ t in B, (Icc (u-z) (u+z)).indicator (f u) t
      rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hs',
        cc_int (by linarith : u-z ≤ u+z), intervalIntegral.integral_comp_add_left (f u),
        ← sub_eq_add_neg]
    _ = ∫ t in B, ∫ u in A, g u t := integral_integral_swap hint
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t _
      have he : (fun u => g u t) = (Icc (t-z) (t+z)).indicator (fun u => f u t) := by
        funext u
        have hiff : t ∈ Icc (u-z) (u+z) ↔ u ∈ Icc (t-z) (t+z) := by
          constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
        by_cases h : t ∈ Icc (u-z) (u+z)
        · exact (indicator_of_mem h (f u)).trans (indicator_of_mem (hiff.mp h) (fun u => f u t)).symm
        · exact (indicator_of_notMem h (f u)).trans
            (indicator_of_notMem (mt hiff.mpr h) (fun u => f u t)).symm
      exact (congrArg (fun k : ℝ → ℝ => ∫ u in A, k u) he).trans
        (setIntegral_indicator measurableSet_Icc)

/-- Both convolution formulas of Step 1 in a single identity. -/
theorem two_width_integral (hz : 0 < z) (hw : z < w)
    (hQ : Continuous Q) (v a b : ℝ) :
    (∫ u in -w..w, ∫ r in -z..z, (a+b*(u-r))*Q (v-u-r)) =
    ∫ t in -(w+z)..(w+z), (a+b*clip w z t)*trap w z t*Q (v-t) := by
  let f : ℝ → ℝ → ℝ := fun u t => (a+b*(2*u-t))*Q (v-t)
  have hf : Continuous (Function.uncurry f) :=
    (continuous_const.add (continuous_const.mul
      ((continuous_const.mul continuous_fst).sub continuous_snd))).mul
      (hQ.comp (continuous_const.sub continuous_snd))
  calc
    _ = ∫ u in -w..w, ∫ r in -z..z, f u (u+r) := by
      apply intervalIntegral.integral_congr
      intro u _
      apply intervalIntegral.integral_congr
      intro r _
      change (a+b*(u-r))*Q (v-u-r) = (a+b*(2*u-(u+r)))*Q (v-(u+r))
      rw [show 2*u-(u+r) = u-r by ring, show v-(u+r) = v-u-r by ring]
    _ = _ := by
      rw [strip_change hz hw hf]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by linarith : -(w+z) ≤ w+z)]
      intro t ht
      exact strip_affine hz hw (abs_le.mpr ht) a b (Q (v-t))

theorem plain_integral (hz : 0 < z) (hw : z < w) (hQ : Continuous Q) (v : ℝ) :
    (∫ u in -w..w, ∫ r in -z..z, Q (v-u-r)) =
    ∫ t in -(w+z)..(w+z), trap w z t*Q (v-t) := by
  simpa only [zero_mul,add_zero,one_mul] using two_width_integral hz hw hQ v 1 0

theorem signed_integral (hz : 0 < z) (hw : z < w) (hQ : Continuous Q) (v : ℝ) :
    (∫ u in -w..w, ∫ r in -z..z, (u-r)*Q (v-u-r)) =
    ∫ t in -(w+z)..(w+z), clip w z t*trap w z t*Q (v-t) := by
  simpa only [zero_add,one_mul] using two_width_integral hz hw hQ v 0 1


/-- Fold K*Q at v. The extra interval [L,v+(v+L)] contributes zero.
This equality needs evenness of Q, but no symmetry of K. -/
theorem kernel_fold {K : ℝ → ℝ} {L : ℝ} (hv : 0 ≤ v)
    (hk : Continuous K) (hs : ∀ x, L ≤ x → K x = 0)
    (hQ : Continuous Q) (he : ∀ x, Q (-x) = Q x) :
    (∫ t in -L..L, K t * Q (v-t)) =
    ∫ u in (0:ℝ)..v+L, (K (v-u) + K (v+u))*Q u := by
  let g := fun t => K t * Q (v-t)
  have hg : Continuous g := hk.mul (hQ.comp (continuous_const.sub continuous_id))
  have h₁ : Continuous (fun u => g (v-u)) := hg.comp (continuous_const.sub continuous_id)
  have h₂ : Continuous (fun u => g (v+u)) := hg.comp (continuous_const.add continuous_id)
  have hz : (∫ t in L..v+(v+L), g t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := L) (b := v+(v+L)) (μ := volume) (E := ℝ)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : L ≤ v+(v+L))]
    intro t ht
    exact show K t * Q (v-t) = 0 by rw [hs t ht.1,zero_mul]
  symm
  calc
    _ = ∫ u in (0:ℝ)..v+L, g (v-u)+g (v+u) := by
      apply intervalIntegral.integral_congr
      intro u _
      change (K (v-u)+K (v+u))*Q u =
        K (v-u)*Q (v-(v-u))+K (v+u)*Q (v-(v+u))
      rw [show v-(v-u) = u by ring, show v-(v+u) = -u by ring, he, add_mul]
    _ = ∫ t in -L..L, g t := by
      rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
        intervalIntegral.integral_comp_sub_left g, intervalIntegral.integral_comp_add_left g,
        sub_zero, add_zero, show v-(v+L) = -L by ring,
        intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hg.intervalIntegrable (-L) L) (hg.intervalIntegrable L _), hz, add_zero]

/-- The implication in Step 1, expressed entirely as rectangle integrals.
All quantities in FoldData are concrete kernel data for trap and clip. -/
theorem double_integral_comparison {s : ℝ} (hz : 0 < z) (hw : z < w)
    (h : FoldData (trap w z) (fun t => clip w z t * trap w z t) Q v (w+z) s)
    (he : ∀ x, Q (-x) = Q x)
    (hp : 0 ≤ ∫ u in -w..w, ∫ r in -z..z, Q (v-u-r)) :
    0 ≤ ∫ u in -w..w, ∫ r in -z..z, (u-r)*Q (v-u-r) := by
  have hv := h.left.trans h.center
  have h₁ := kernel_fold (L := w+z) hv h.tc
    (fun x hx => (h.support x (hx.trans (le_abs_self _))).1) h.qc he
  have h₂ := kernel_fold (L := w+z) hv h.kc
    (fun x hx => (h.support x (hx.trans (le_abs_self _))).2) h.qc he
  rw [plain_integral hz hw h.qc v,h₁] at hp
  rw [signed_integral hz hw h.qc v]
  exact (h.weighted hp).trans h₂.ge

end
end Lp.Width

