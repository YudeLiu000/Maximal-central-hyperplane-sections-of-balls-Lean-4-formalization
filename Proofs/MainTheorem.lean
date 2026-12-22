import ExactReduction
import Restore5Inputs
import LocalShape
import Dimension
import Curvature
import ArcEstimates
import DiagonalDensity
import WTestDerivative
import ConvolutionDerivative
import FourierInversion
import TripleRatio
import OverlapIntegrals
import LayerSlope
import PairOverlap
import RadialBeta
import DerivativeTest
import ThreeFormula
import MomentWindow
import SmoothRay
import ActualDensity
import PairSpec
import SumDensity
import CapIntegral
import OverlapCurvature
import ExactDiagonalBlocks

import FullDensity
import FullChord
import MainPart
import Exact3Balance

/-! Theorem 1.1, for the initial manuscript copy. Here all seven
analytic hypotheses are discharged for the Euclidean section volume. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp

theorem arc_estimates_proved
    {n : ℕ} {p : ℝ} (hn : 3 ≤ n) (hp : 2 < p) : Arc.Estimates n p := by
  unfold Arc.Estimates
  dsimp only
  split
  · rename_i he
    subst n
    have hq : 1/p ∈ Ioo (0:ℝ) (1/2) := ⟨one_div_pos.mpr (by linarith),
      one_div_lt_one_div_of_lt (by norm_num) hp⟩
    exact ⟨_,_,Overlap.prefactor p,Overlap.Manuscript.unconditionalOverlapData hq,
      fun _ ht => Overlap.prefactor_pos hp ht.1, fun _ ht => Overlap.prefactor_diff hp ht.1,
      fun _ ht => Overlap.three_formula hp ht.1,Overlap.density_integrable hp⟩
  · exact Arc.Fourier.full_chord (by omega) hp

theorem diagonal_sign
    {n : ℕ} (hn : 3 ≤ n) (q : ℝ) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    0 < deriv (W n) q := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  have hm : 1 ≤ m := by omega
  apply (div_pos_iff_of_pos_right
    (show 0 < ((m:ℝ)+2)*√(2*Real.pi*((m:ℝ)+2)) by have := Real.pi_pos; positivity)).mp
  rw [Density.W_normalized_deriv m hq]
  exact Density.test_positive hq (Space.diagonal_test_convex hq hm)

open Arc.Fourier in
theorem first_lobe_fourier (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    ∃ P : ℕ → ℝ, Tendsto P atTop (𝓝 1) ∧ ∀ m : ℕ, 4 ≤ m →
      |W m q - P m| ≤ √((m : ℝ) / 4) * (2 / 9) ^ (m - 4) * (W 4 q - P 4) := by
  let P : ℕ → ℝ := fun n => 2/√π * LobeFamily.manuscriptI q (1/(n:ℝ))
  have heq (n : ℕ) (hn : 0 < n) : P n = diagonalMain q n := by
    unfold P diagonalMain
    rw [LobeFamily.manuscriptI_eq hq (by positivity)]
  refine ⟨P,?_,?_⟩
  case refine_2 =>
    intro m hm
    rw [heq m (by omega),heq 4 (by decide)]
    exact main_error hq hm
  obtain ⟨hc,he,hz,-⟩ := iconvex hq
  have hi : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝[≥] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => mem_Ici.mpr (by positivity)⟩
  have h := ((hc 0 (mem_Ici.mpr le_rfl)).tendsto.comp hi).const_mul (2/√π)
  have hp := sqrt_pos.mpr pi_pos
  rw [hz,show 2/√π*(√π/2) = 1 by field_simp] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [heq n hn]
  exact congrArg (fun t => 2/√π*t) (he _ (by positivity : 0 < 1/(n:ℝ)))

theorem all_inputs : AnalyticInputs where
  balancing := fun _ hp => (Space.exact_radial hp).balance hp
  arc_estimates := fun hn hp =>
    (arc_estimates_proved hn hp).physical hn hp
  deriv_pos := diagonal_sign
  inc_n := fun hq => Space.exact_diagonal hq
  fourier := first_lobe_fourier
  log_deriv := log_deriv_proved
  curvature := Overlap.Manuscript.curvature_proved

theorem wn :
    (∀ n, 3 ≤ n → StrictMonoOn (W n) (Ioo (0:ℝ) (1/2))) ∧
    (∀ q ∈ Ioo (0:ℝ) (1/2), StrictMonoOn (fun n => W n q) (Ici 3) ∧
      (∀ n, 3 ≤ n → W n q < 1) ∧ Tendsto (fun n => W n q) atTop (𝓝 1)) := by
  have h := all_inputs.comparison.toCrossing
  exact ⟨fun _ hn => h.inc_q hn,fun _ hq => ⟨h.inc_n hq,fun _ hn => h.lt_one hn hq,h.conv hq⟩⟩

theorem wtwo :
    (∀ q ∈ Ioc (0:ℝ) (4/17), deriv (W 2) q < 0) ∧
    (∀ q ∈ Ico (4/17:ℝ) (1/2), W 2 q < W 3 q) := by
  refine ⟨fun q hq => ?_,fun _ hq => all_inputs.comparison.toCrossing.vs_three hq⟩
  exact (Bounds.pair_deriv_negative (fun _ h => W_two_positive h) log_deriv_proved hq).2

theorem manuscript_crossing : CrossingHyp W where
  cont_two := all_inputs.comparison.toCrossing.cont_two
  cont := fun hn => all_inputs.comparison.toCrossing.cont hn
  near_zero := all_inputs.comparison.toCrossing.near_zero
  inc_q := fun hn => wn.1 _ hn
  inc_n := fun hq => (wn.2 _ hq).1
  conv := fun hq => (wn.2 _ hq).2.2
  dec_two := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) ?_ ?_
    · exact all_inputs.comparison.toCrossing.cont_two.mono fun _ hq =>
        ⟨hq.1,hq.2.trans_lt (by norm_num)⟩
    exact fun _ hq => wtwo.1 _ (interior_subset hq)
  vs_three := fun hq => wtwo.2 _ hq

theorem thresholds_proved : ∃ (pn : ℕ → ℝ) (pInf : ℝ), Thresholds W pn pInf :=
  exists_thresholds manuscript_crossing

theorem main_theorem : ManuscriptTheorem :=
  classification_with_thresholds all_inputs thresholds_proved

theorem global_bound {n : ℕ} {p : ℝ} (hn : 3 ≤ n) (hp : 2 < p)
    {a : E n} (ha : ‖a‖ = 1) :
    sectionVol p a ≤ max (sectionVol p (diag n 2)) (sectionVol p (diag n n)) :=
  all_bounded hn hp all_inputs ha

theorem arc_interior {n : ℕ} {p s : ℝ} (hn : 3 ≤ n) (hp : 2 < p) (hs : s ∈ Ioo (0:ℝ) 1) :
    sectionVol p (arc n s) < max (sectionVol p (diag n 2)) (sectionVol p (diag n n)) := by
  simpa only [arc_zero,arc_one] using arc_by_dimension hn hp all_inputs hs

theorem shape_proved {n : ℕ} {p s : ℝ} {a : E n}
    (hn : 3 ≤ n) (hp : 2 < p) (hs : s ∈ Icc (0:ℝ) 1) (ha : a ∈ level n (arcM n s)) :
    (IsLocalMaxOn (fun x => sectionVol p x) (level n (arcM n s)) a ↔ Orbit a (arc n s)) ∧
    (IsMaxOn (fun x => sectionVol p x) (level n (arcM n s)) a ↔ Orbit a (arc n s)) :=
  shape_on_level hn hp hs ha

end Lp
end

#print axioms Lp.Space.exact_radial
#print axioms Lp.arc_estimates_proved
#print axioms Lp.diagonal_sign
#print axioms Lp.all_inputs
#print axioms Lp.shape_proved
#print axioms Lp.arc_interior
#print axioms Lp.main_theorem
