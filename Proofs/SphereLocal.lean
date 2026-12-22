import ArcProjection
import Exact3Balance
import ArcRegular
import Dimension
import SmoothVolume

/-! Local maxima on the sphere and on the arc. This proves both
directions of the assertion following Proposition 3.2. -/
noncomputable section
open Set Real Filter Topology
namespace Lp
variable {n : ℕ} {a : E n} {p s : ℝ}

def arcProjection (hn : 3 ≤ n) (a : E n) := arc n (arcParameter hn a)

theorem projection_cont (hn : 3 ≤ n) : ContinuousOn (arcProjection hn) (Metric.sphere 0 1) := by
  intro x hx
  have h : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
  exact ((arc_continuousAt hn (parameter_mem hn h)).comp (arcParameter_cont hn h)).continuousWithinAt

theorem projection_fixes (hn : 3 ≤ n) (hs : s ∈ Icc (0:ℝ) 1) :
    arcProjection hn (arc n s) = arc n s := by rw [arcProjection,parameter_arc hn hs]

theorem projection_level (hn : 3 ≤ n) (ha : ‖a‖ = 1) :
    maxPair hn (arcProjection hn a) = maxPair hn a := by
  have hl := arc_level hn (parameter_mem hn ha)
  have hp := maxPair_level hn hl.1
  exact (level_unique hp hl).trans (level_unique (parameter_level hn ha) (maxPair_level hn ha))

theorem projection_dominates (hn : 3 ≤ n) (hp : 2 < p) (ha : ‖a‖ = 1) :
    sectionVol p a ≤ sectionVol p (arcProjection hn a) := by
  have ht := parameter_mem hn ha
  have hc := shape_on_level hn hp ht (arc_level hn ht)
  exact (hc.2.mpr (orbit_refl _)) (parameter_level hn ha)

theorem projection_equal_iff (hn : 3 ≤ n) (hp : 2 < p) (ha : ‖a‖ = 1) :
    sectionVol p a = sectionVol p (arcProjection hn a) ↔ Orbit a (arcProjection hn a) := by
  refine ⟨fun he => ?_,fun ho => ho.volume_eq p⟩
  have ht := parameter_mem hn ha
  apply (shape_on_level hn hp ht (parameter_level hn ha)).2.mp
  intro b hb
  have hc := shape_on_level hn hp ht (arc_level hn ht)
  exact ((hc.2.mpr (orbit_refl _)) hb).trans_eq he.symm

theorem sphere_local_iff (hn : 3 ≤ n) (hp : 2 < p) (ha : ‖a‖ = 1) :
    IsLocalMaxOn (fun x => sectionVol p x) (Metric.sphere 0 1) a ↔
      ∃ s ∈ Icc (0:ℝ) 1, Orbit a (arc n s) ∧
        IsLocalMaxOn (fun t => sectionVol p (arc n t)) (Icc 0 1) s := by
  constructor
  · intro hm
    obtain ⟨s,⟨hs,hlev⟩,_⟩ := parameter_unique hn ha
    have ht : ∀ᶠ x in 𝓝 a, x ∈ Metric.sphere (0 : E n) 1 → sectionVol p x ≤ sectionVol p a :=
      eventually_nhdsWithin_iff.mp hm
    have hl : IsLocalMaxOn (fun x => sectionVol p x) (level n (arcM n s)) a :=
      eventually_nhdsWithin_iff.mpr (ht.mono fun x h hx => h (level_sphere hx))
    have ho := (shape_on_level hn hp hs hlev).1.mp hl
    refine ⟨s,hs,ho,eventually_nhdsWithin_iff.mpr ?_⟩
    obtain ⟨f,hf,hfa,hf₀⟩ := ho.restore
    have he : Tendsto (fun t => f (arc n t)) (𝓝 s) (𝓝 a) := by
      simpa only [Function.comp_def,hfa] using
        (hf.continuousAt.comp (arc_continuousAt hn hs)).tendsto
    filter_upwards [he.eventually ht] with t ht'
    intro h
    have hy : f (arc n t) ∈ Metric.sphere (0 : E n) 1 :=
      level_sphere ((hf₀ _).level (arc_level hn h))
    exact ((hf₀ _).volume_eq p).trans_le ((ht' hy).trans_eq (ho.volume_eq p))
  rintro ⟨s,hs,ho,hm⟩
  have he : arcParameter hn a = s :=
    (parameter_unique hn (arc_level hn hs).1).unique
      ⟨parameter_mem hn ha,ho.level (parameter_level hn ha)⟩ ⟨hs,arc_level hn hs⟩
  have ht : ∀ᶠ t in 𝓝 s, t ∈ Icc (0:ℝ) 1 → sectionVol p (arc n t) ≤ sectionVol p (arc n s) :=
    eventually_nhdsWithin_iff.mp hm
  have hc := (arcParameter_cont hn ha).tendsto
  rw [he] at hc
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hc.eventually ht] with x hx
  intro hx'
  have hx₁ : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx'
  exact (projection_dominates hn hp hx₁).trans ((hx (parameter_mem hn hx₁)).trans_eq
    (ho.volume_eq p).symm)

/-- On a nonempty compact set the global candidates are exactly those local
maxima whose value dominates every local maximum. -/
theorem maximum_among_local {X : Type*} [TopologicalSpace X] {S : Set X}
    {f : X → ℝ} (hK : IsCompact S) (hne : S.Nonempty) (hc : ContinuousOn f S) (x : X) :
    IsMaxOn f S x ↔ IsLocalMaxOn f S x ∧
      ∀ y ∈ S, IsLocalMaxOn f S y → f y ≤ f x := by
  have hl (y : X) (hm : IsMaxOn f S y) : IsLocalMaxOn f S y :=
    eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hz => hm hz)
  constructor
  · exact fun h => ⟨hl x h,fun _ hy _ => h hy⟩
  rintro ⟨_,h⟩ y hy
  obtain ⟨z,hz,hm⟩ := hK.exists_isMaxOn hne hc
  exact (hm hy).trans (h z hz (hl z hm))

theorem sphere_global_iff (hn : 3 ≤ n) (hp : 2 < p) (ha : ‖a‖ = 1) :
    Maximizes p a ↔ ∃ s ∈ Icc (0:ℝ) 1, Orbit a (arc n s) ∧
      IsMaxOn (fun t => sectionVol p (arc n t)) (Icc 0 1) s := by
  have hsph (x : E n) : x ∈ Metric.sphere 0 1 ↔ ‖x‖ = 1 := by simp
  have he : Maximizes p a ↔ IsMaxOn (fun x => sectionVol p x) (Metric.sphere 0 1) a :=
    ⟨fun h x hx => h.2 x ((hsph x).mp hx),
      fun h => ⟨ha,fun x hx => h ((hsph x).mpr hx)⟩⟩
  have hsphere := maximum_among_local (isCompact_sphere (0 : E n) 1)
    ⟨a,(hsph a).mpr ha⟩ (Layers.LocalArea.sphere_continuous n hp) a
  have harc (s : ℝ) := maximum_among_local isCompact_Icc
    (nonempty_Icc.mpr zero_le_one)
    ((Arc.cont_by_density (show 2 ≤ n by omega) hp).mono Icc_subset_Ici_self) s
  rw [he,hsphere]
  constructor
  · rintro ⟨hl,hbest⟩
    obtain ⟨s,hs,ho,hm⟩ := (sphere_local_iff hn hp ha).mp hl
    refine ⟨s,hs,ho,(harc s).mpr ⟨hm,?_⟩⟩
    intro t ht hloc
    have ht₁ := (arc_level hn ht).1
    have hlocal := (sphere_local_iff hn hp ht₁).mpr ⟨t,ht,orbit_refl _,hloc⟩
    exact (hbest _ ((hsph _).mpr ht₁) hlocal).trans_eq (ho.volume_eq p)
  rintro ⟨s,hs,ho,hm⟩
  obtain ⟨hl,hbest⟩ := (harc s).mp hm
  refine ⟨(sphere_local_iff hn hp ha).mpr ⟨s,hs,ho,hl⟩,?_⟩
  intro b hb hloc
  obtain ⟨t,ht,hb',ht'⟩ := (sphere_local_iff hn hp ((hsph b).mp hb)).mp hloc
  exact (hb'.volume_eq p).trans_le ((hbest t ht ht').trans_eq (ho.volume_eq p).symm)

theorem shape_on_level_proved (hn : 3 ≤ n) (hp : 2 < p) (hs : s ∈ Icc (0:ℝ) 1)
    (ha : a ∈ level n (arcM n s)) :
    (IsLocalMaxOn (fun x => sectionVol p x) (level n (arcM n s)) a ↔ Orbit a (arc n s)) ∧
    (IsMaxOn (fun x => sectionVol p x) (level n (arcM n s)) a ↔ Orbit a (arc n s)) :=
  shape_on_level hn hp hs ha

theorem arc_tail_increase (hn : 5 ≤ n) (hp : 2 < p) :
    StrictMonoOn (fun s => sectionVol p (arc n s)) (Icc (Arc.onset p) 1) :=
  TwoClasses.arc_inc_onset hn hp

theorem diagonal_increase {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictMonoOn (fun n => W n q) (Ici 3) :=
  Space.exact_diagonal hq

end Lp
end
#print axioms Lp.sphere_local_iff
#print axioms Lp.sphere_global_iff
#print axioms Lp.shape_on_level_proved
#print axioms Lp.arc_tail_increase
#print axioms Lp.diagonal_increase
