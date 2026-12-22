import Blocks
import QOrder

/-! The increasing width ratio for the triple in Lemma 3.4, Step 2.
A weighted primitive gives a positive boundary term. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Triple

def primitive (w : ℝ → ℝ) (a x : ℝ) := ∫ u in a..x, w u
def ratio (w φ : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..1, t * w u * Real.exp (-t * φ u)
def variation (w φ : ℝ → ℝ) (t u : ℝ) :=
  (w u - t*w u*φ u) * Real.exp (-t * φ u)

variable {w φ d : ℝ → ℝ} {a x t : ℝ}

theorem primitive_deriv (hw : Continuous w) (a x : ℝ) :
    HasDerivAt (primitive w a) (w x) x :=
  intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
    (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt

theorem primitive_cont (hw : Continuous w) (a : ℝ) : Continuous (primitive w a) :=
  continuous_iff_continuousAt.mpr fun x => (primitive_deriv hw a x).continuousAt

theorem weighted_phi_chain (hw : Continuous w) (hp : ∀ u ∈ Ioo (0:ℝ) 1, 0 < w u)
    (hc : Continuous φ) (hd : Continuous d) (hder : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt φ (d u) u)
    (hr : MonotoneOn (fun u => d u/w u) (Ioo (0:ℝ) 1))
    (ha : a ∈ Ioo (0:ℝ) 1) (ha' : φ a ≤ 0) (hx : x ∈ Ioo (0:ℝ) 1) :
    w x * φ x ≤ w x * (φ x - φ a) ∧
      w x * (φ x - φ a) ≤ primitive w a x * d x := by
  have aux {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (huv : u ≤ v) :
      d u * w v ≤ d v * w u :=
    (div_le_div_iff₀ (hp u hu) (hp v hv)).mp (hr hu hv huv)
  have key {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (huv : u ≤ v) :
      (∫ r in u..v, d r) = φ v-φ u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hc.continuousOn
      (fun r h => hder r ⟨hu.1.trans h.1,h.2.trans hv.2⟩) (hd.intervalIntegrable _ _)
  have hneg := mul_nonpos_of_nonneg_of_nonpos (hp x hx).le ha'
  refine ⟨by linarith,?_⟩
  have hw' : Continuous (fun u => d x*w u) := continuous_const.mul hw
  have hd' : Continuous (fun u => d u*w x) := hd.mul continuous_const
  unfold primitive
  rcases le_total a x with h|h
  · have he := intervalIntegral.integral_mono_on (μ := volume) h (hd'.intervalIntegrable _ _)
      (hw'.intervalIntegrable _ _) (fun u hu => aux
        ⟨ha.1.trans_le hu.1,hu.2.trans_lt hx.2⟩ hx hu.2)
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,key ha hx h] at he
    linarith
  have he := intervalIntegral.integral_mono_on (μ := volume) h (hw'.intervalIntegrable _ _)
    (hd'.intervalIntegrable _ _) (fun u hu => aux hx
      ⟨hx.1.trans_le hu.1,hu.2.trans_lt ha.2⟩ hu.1)
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,key hx ha h] at he
  rw [intervalIntegral.integral_symm]
  linarith

theorem weighted_phi (hw : Continuous w) (hp : ∀ u ∈ Ioo (0:ℝ) 1, 0 < w u)
    (hc : Continuous φ) (hd : Continuous d) (hder : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt φ (d u) u)
    (hr : MonotoneOn (fun u => d u/w u) (Ioo (0:ℝ) 1))
    (ha : a ∈ Ioo (0:ℝ) 1) (ha' : φ a ≤ 0) (hx : x ∈ Ioo (0:ℝ) 1) :
    w x * φ x ≤ primitive w a x * d x := by
  have both := weighted_phi_chain hw hp hc hd hder hr ha ha' hx
  exact both.1.trans both.2

theorem positive_variation (hw : Continuous w) (hp : ∀ u ∈ Ioo (0:ℝ) 1, 0 < w u)
    (hc : Continuous φ) (hd : Continuous d) (hder : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt φ (d u) u)
    (hr : MonotoneOn (fun u => d u/w u) (Ioo (0:ℝ) 1))
    (ha : a ∈ Ioo (0:ℝ) 1) (ha' : φ a ≤ 0) (ht : 0 < t) :
    0 < ∫ u in (0:ℝ)..1, variation w φ t u := by
  let P := primitive w a
  have hpc := primitive_cont hw a
  let H (u : ℝ) := P u * Real.exp (-t*φ u)
  let G (u : ℝ) := (w u - t * P u * d u) * Real.exp (-t*φ u)
  have hW (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ w u := by
    have h : Ioo (0:ℝ) 1 ⊆ {v | 0 ≤ w v} := fun v hv => (hp v hv).le
    exact closure_minimal h (isClosed_le continuous_const hw)
      (show u ∈ closure (Ioo (0:ℝ) 1) by rw [closure_Ioo zero_ne_one]; exact hu)
  have hP₁ : 0 < P 1 := intervalIntegral.integral_pos ha.2 hw.continuousOn
    (fun u hu => hW u ⟨ha.1.le.trans hu.1.le,hu.2⟩)
    ⟨a,left_mem_Icc.mpr ha.2.le,hp a ha⟩
  have hP₀ : P 0 < 0 := by
    unfold P primitive
    rw [intervalIntegral.integral_symm,neg_lt_zero]
    exact intervalIntegral.integral_pos ha.1 hw.continuousOn
      (fun u hu => hW u ⟨hu.1.le,hu.2.trans ha.2.le⟩)
      ⟨a,right_mem_Icc.mpr ha.1.le,hp a ha⟩
  have hH : Continuous H := by unfold H P; fun_prop
  have hG : Continuous G := by unfold G P; fun_prop
  have hv : Continuous (variation w φ t) := by unfold variation; fun_prop
  have hD (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : HasDerivAt H (G u) u := by
    have hh := (primitive_deriv hw a u).mul ((hder u hu).const_mul (-t)).exp
    unfold H G P
    convert hh using 1
    ring
  have hpos : 0 < ∫ u in (0:ℝ)..1, G u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      hH.continuousOn hD (hG.intervalIntegrable _ _)]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos hP₀ (Real.exp_pos _)).trans
      (mul_pos hP₁ (Real.exp_pos _)))
  refine hpos.trans_le (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (hG.intervalIntegrable _ _) (hv.intervalIntegrable _ _) ?_)
  intro u hu
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply sub_le_sub_left
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (weighted_phi hw hp hc hd hder hr ha ha' hu) ht.le

theorem ratio_deriv (hw : Continuous w) (hc : Continuous φ) (t : ℝ) :
    HasDerivAt (ratio w φ) (∫ u in (0:ℝ)..1, variation w φ t u) t := by
  let F (s u : ℝ) := s * w u * Real.exp (-s * φ u)
  have hF (s : ℝ) : Continuous (F s) := by unfold F; fun_prop
  have hV (s : ℝ) : Continuous (variation w φ s) := by unfold variation; fun_prop
  have hD (s u : ℝ) : HasDerivAt (fun r => F r u) (variation w φ s u) s := by
    have h := ((hasDerivAt_id' s).mul_const (w u)).mul
      (((hasDerivAt_id' s).neg.mul_const (φ u)).exp)
    simp only [Pi.neg_apply] at h
    unfold F variation
    convert h using 1
    ring
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hvar : Continuous (fun z : ℝ × ℝ => variation w φ z.1 z.2) := by
    unfold variation
    fun_prop
  obtain ⟨M,hM⟩ := ((isCompact_closedBall t 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hvar.continuousOn
  have hi : Integrable (F t) μ := (hF t).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hb : ∀ᵐ u ∂μ, ∀ r ∈ Metric.ball t 1, ‖variation w φ r u‖ ≤ M := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with u hu
    exact fun r hr => hM (r,u) ⟨Metric.ball_subset_closedBall hr,Ioc_subset_Icc_self hu⟩
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := variation w φ) (bound := fun _ => M) zero_lt_one
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    hi (hV t).aestronglyMeasurable hb (integrable_const M)
    (Eventually.of_forall fun u s _ => hD s u)
  rw [show ratio w φ = (fun r => ∫ x, F r x ∂μ) by
    funext r; rw [ratio,intervalIntegral.integral_of_le zero_le_one],
    intervalIntegral.integral_of_le zero_le_one]
  exact he.2

theorem strict_ratio (hw : Continuous w) (hp : ∀ u ∈ Ioo (0:ℝ) 1, 0 < w u)
    (hc : Continuous φ) (hd : Continuous d) (hder : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt φ (d u) u)
    (hr : MonotoneOn (fun u => d u/w u) (Ioo (0:ℝ) 1))
    (ha : a ∈ Ioo (0:ℝ) 1) (ha' : φ a ≤ 0) :
    StrictMonoOn (ratio w φ) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun t _ => (ratio_deriv hw hc t).continuousAt.continuousWithinAt)
  intro t ht
  rw [(ratio_deriv hw hc t).deriv]
  exact positive_variation hw hp hc hd hder hr ha ha' (interior_subset ht)

end Lp.Triple
end
