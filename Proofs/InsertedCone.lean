import SingleWidths

/-! Bounded continuous scalar profiles can be added, scaled and passed
through the independent remainder and the two signed derivatives. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
open Width
variable {p a b c₀ r M : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {F G : ℝ → ℝ}

structure TestControl (F : ℝ → ℝ) : Prop where
  cont : Continuous F
  bounded : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C

namespace TestControl

theorem add (hf : TestControl F) (hg : TestControl G) : TestControl (fun x => F x + G x) := by
  obtain ⟨C,hC⟩ := hf.bounded
  obtain ⟨D,hD⟩ := hg.bounded
  exact ⟨hf.cont.add hg.cont, C+D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem scale (hf : TestControl F) (u : ℝ) : TestControl (fun x => u * F x) := by
  obtain ⟨C,hC⟩ := hf.bounded
  exact ⟨continuous_const.mul hf.cont, ‖u‖*C,fun x => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)⟩

theorem affine (hf : TestControl F) (u : ℝ) : TestControl (fun x => F (u-x)) := by
  obtain ⟨C,hC⟩ := hf.bounded
  exact ⟨hf.cont.comp (continuous_const.sub continuous_id),C,fun _ => hC _⟩

theorem shifted (hf : TestControl F) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    TestControl (offset ν F) := by
  obtain ⟨C,hC⟩ := hf.bounded
  exact ⟨offset_cont ν hf.cont hC,C,offset_bound ν hC⟩

theorem sign (hf : TestControl F) (hp : 2 < p) (ha : 0 < a) : TestControl (signed p a F) := by
  obtain ⟨C,hC⟩ := hf.bounded
  exact ⟨signed_cont hp ha hf.cont hC,_,signed_bound hp ha hC⟩

theorem weighted (hf : TestControl F) (hp : 2 < p) (ha : 0 < a) :
    Integrable (fun x => d p a x * F x) := by
  obtain ⟨C,hC⟩ := hf.bounded
  apply ((d_int hp ha).norm.mul_const C).mono' ((d_cont hp a).mul hf.cont).aestronglyMeasurable
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

theorem shift_int (hf : TestControl F) (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) :
    Integrable (fun y => F (t+y)) ν := by
  obtain ⟨C,hC⟩ := hf.bounded
  exact (integrable_const C).mono' (hf.cont.comp
    (continuous_const.add continuous_id)).aestronglyMeasurable (Eventually.of_forall fun _ => hC _)

end TestControl

theorem inserted_add (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (hf : TestControl F) (hg : TestControl G) :
    inserted p ν (fun x => F x + G x) a b = inserted p ν F a b + inserted p ν G a b := by
  have he (x : ℝ) : offset ν (fun y => F y + G y) x = offset ν F x + offset ν G x :=
    integral_add (hf.shift_int ν x) (hg.shift_int ν x)
  have hs (x : ℝ) : signed p a (offset ν (fun y => F y+G y)) x =
      signed p a (offset ν F) x + signed p a (offset ν G) x := by
    unfold signed
    simp_rw [he,mul_add]
    exact integral_add (((hf.shifted ν).affine x).weighted hp ha)
      (((hg.shifted ν).affine x).weighted hp ha)
  unfold inserted
  simp_rw [hs,mul_add]
  exact integral_add (((hf.shifted ν).sign hp ha).weighted hp hb)
    (((hg.shifted ν).sign hp ha).weighted hp hb)

theorem inserted_scale (p a b u : ℝ) (ν₀ : Measure ℝ) (F : ℝ → ℝ) :
    inserted p ν₀ (fun x => u * F x) a b = u * inserted p ν₀ F a b := by
  have he (x : ℝ) : offset ν₀ (fun y => u * F y) x = u * offset ν₀ F x :=
    integral_const_mul _ _
  have hs (x : ℝ) : signed p a (offset ν₀ (fun y => u * F y)) x =
      u * signed p a (offset ν₀ F) x := by
    unfold signed
    simp_rw [he,mul_left_comm (d p a _) u,integral_const_mul]
  unfold inserted
  simp_rw [hs,mul_left_comm (d p b _) u,integral_const_mul]

theorem generated_add {g h : ℝ → ℝ} (hg : Generated p c₀ r g) (hh : Generated p c₀ r h) :
    Generated p c₀ r (fun x => g x + h x) := by
  let fs := fun t : ℝ => if t = 0 then g else h
  let μ := Measure.dirac (0:ℝ) + Measure.dirac 1
  have hi (t x : ℝ) : Integrable (fun u => fs u x) (Measure.dirac t) :=
    integrable_dirac (by simp)
  refine .mixture (fs := fs) (μ := μ) (fun t => ?_) ?_ ?_
  · unfold fs
    split <;> assumption
  · intro x _
    exact (hi 0 x).add_measure (hi 1 x)
  intro x _
  unfold μ
  rw [integral_add_measure (hi 0 x) (hi 1 x),integral_dirac,integral_dirac]
  simp [fs]

structure Prepared (p c₀ r : ℝ) (ν : Measure ℝ) (F : ℝ → ℝ) : Prop where
  nice : TestControl F
  ray : Generated p c₀ r (PairKernel.ray (inserted p ν F) r)

namespace Prepared

omit [IsProbabilityMeasure ν] in
theorem scale (hf : Prepared p c₀ r ν F) {u : ℝ} (hu : 0 ≤ u) :
    Prepared p c₀ r ν (fun x => u * F x) := by
  refine ⟨hf.nice.scale _,?_⟩
  have he : PairKernel.ray (inserted p ν (fun x => u * F x)) r =
      fun x => u * PairKernel.ray (inserted p ν F) r x := by
    funext x
    exact inserted_scale p x (r/x) u ν F
  rw [he]
  exact generated_scale hf.ray hu

theorem add (hf : Prepared p c₀ r ν F) (hg : Prepared p c₀ r ν G) (hp : 2 < p) (hr : 0 < r) :
    Prepared p c₀ r ν (fun x => F x + G x) := by
  refine ⟨hf.nice.add hg.nice,?_⟩
  have h' := generated_add hf.ray hg.ray
  refine .limit (fs := fun _ => _) (fun _ => h') ?_
  intro x hx
  unfold PairKernel.ray
  rw [inserted_add hp hx (div_pos hr hx) hf.nice hg.nice]
  exact tendsto_const_nhds

theorem limit {fs : ℕ → ℝ → ℝ} (hf : ∀ n, Prepared p c₀ r ν (fs n))
    (hp : 2 < p) (hr : 0 < r) (hF : TestControl F) (hb : ∀ n x, ‖fs n x‖ ≤ M)
    (hl : ∀ x, Tendsto (fun n => fs n x) atTop (𝓝 (F x))) :
    Prepared p c₀ r ν F := by
  refine ⟨hF, .limit (fs := fun n => PairKernel.ray (inserted p ν (fs n)) r)
    (fun n => (hf n).ray) ?_⟩
  intro a ha
  have he (x : ℝ) : Tendsto (fun n => offset ν (fs n) x) atTop (𝓝 (offset ν F x)) := by
    exact tendsto_integral_of_dominated_convergence (F := fun n y => fs n (x+y))
      (fun _ => M) (fun n => ((hf n).nice.shift_int ν x).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun _ => hb n _)
      (Eventually.of_forall fun y => hl (x+y))
  have hs (x : ℝ) : Tendsto (fun n => signed p a (offset ν (fs n)) x) atTop
      (𝓝 (signed p a (offset ν F) x)) := by
    unfold signed
    apply tendsto_integral_of_dominated_convergence (fun w => ‖d p a w‖ * M)
    · intro n
      exact ((((hf n).nice.shifted ν).affine x).weighted hp ha).aestronglyMeasurable
    · exact (d_int hp ha).norm.mul_const _
    · intro n
      filter_upwards with w
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (offset_bound ν (hb n) _) (norm_nonneg _)
    exact Eventually.of_forall fun w => (he (x-w)).const_mul _
  unfold PairKernel.ray inserted
  apply tendsto_integral_of_dominated_convergence
    (fun z => ‖d p (r/a) z‖ * (∫ w, ‖d p a w‖ * M))
  · intro n
    exact ((((hf n).nice.shifted ν).sign hp ha).weighted hp (div_pos hr ha)).aestronglyMeasurable
  · exact (d_int hp (div_pos hr ha)).norm.mul_const _
  · intro n
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (signed_bound hp ha (offset_bound ν (hb n)) _) (norm_nonneg _)
  exact Eventually.of_forall fun z => (hs z).const_mul _

end Prepared
end Lp.Layers
end
