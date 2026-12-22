import SmoothVolume

/-! # Local continuity and continuous differentiability of compact integrals

The domain is held fixed, while the parameter varies in a finite-dimensional
space. On a compact parameter neighborhood times the domain, both the
integrand and its derivative in the parameter have uniform bounds.
-/
noncomputable section
open MeasureTheory Set Real Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace Lp
namespace SmoothVolume

section Compact
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]


omit [NormedSpace ℝ Y] in
theorem integral_cont {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z]
    {F : X × Y → Z} {a : X} {K : Set Y} (hk : IsCompact K)
    (hs : ∀ᶠ b in 𝓝 a, ∀ y : Y, ContinuousAt F (b,y)) :
    ContinuousAt (fun b => ∫ y in K, F (b,y) ∂μ) a := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  have hkc := (isCompact_closedBall a r).prod hk
  have hfK : ContinuousOn F (Metric.closedBall a r ×ˢ K) :=
    fun p hp => (hsub hp.1 p.2).continuousWithinAt
  obtain ⟨C,hC⟩ := hkc.exists_bound_of_continuousOn hfK
  have ha : a ∈ Metric.closedBall a r := Metric.mem_closedBall_self hr.le
  have hc (b) (hb : b ∈ Metric.closedBall a r) : Continuous (fun y => F (b,y)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (hsub hb y).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have hm : ∀ᶠ b in 𝓝 a, AEStronglyMeasurable (fun y => F (b,y)) (μ.restrict K) := by
    filter_upwards [Metric.closedBall_mem_nhds a hr] with b hb
    exact (hc b hb).aestronglyMeasurable
  have hib : IntegrableOn (fun _ => C) K μ :=
    continuousOn_const.integrableOn_compact hk
  have hbnd : ∀ᶠ b in 𝓝 a, ∀ᵐ y ∂μ.restrict K, ‖F (b,y)‖ ≤ C := by
    filter_upwards [Metric.closedBall_mem_nhds a hr] with b hb
    filter_upwards [ae_restrict_mem hk.measurableSet] with y hy
    exact hC (b,y) ⟨hb,hy⟩
  refine continuousAt_of_dominated (F := fun b y => F (b,y)) hm hbnd hib ?_
  exact Eventually.of_forall fun y =>
    (hsub ha y).comp₂_of_eq (g := id) (h := fun _ => y) continuousAt_id continuousAt_const rfl

/-- Local joint C¹ regularity permits differentiation on a fixed compact domain. -/
theorem integral_deriv {F : X × Y → ℝ} {a : X} {K : Set Y} (hk : IsCompact K)
    (hs : ∀ᶠ b in 𝓝 a, ∀ y : Y, ContDiffAt ℝ 1 F (b,y)) :
    HasFDerivAt (fun b => ∫ y in K, F (b,y) ∂μ)
      (∫ y in K, (fderiv ℝ F (a,y)).comp ((ContinuousLinearMap.id ℝ X).prod 0) ∂μ) a := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let L : X →L[ℝ] X × Y := (ContinuousLinearMap.id ℝ X).prod 0
  let D := fun p : X × Y => (fderiv ℝ F p).comp L
  have hd (b : X) (hb : b ∈ Metric.closedBall a r) (y : Y) :
      HasFDerivAt (fun x => F (x,y)) (D (b,y)) b := by
    have hby := ((hsub hb y).differentiableAt le_rfl).hasFDerivAt
    have hin : HasFDerivAt (fun x => (x,y)) L b :=
      (hasFDerivAt_id b).prodMk (hasFDerivAt_const y b)
    exact hby.comp b hin
  have dc (p : X × Y) (hp : p.1 ∈ Metric.closedBall a r) : ContinuousAt D p := by
    have hfd : ContDiffAt ℝ 0 (fderiv ℝ F) p :=
      (hsub hp p.2).fderiv_right (by norm_num)
    exact (hfd.clm_comp contDiffAt_const).continuousAt
  have hkc := (isCompact_closedBall a r).prod hk
  have hdK : ContinuousOn D (Metric.closedBall a r ×ˢ K) :=
    fun p hp => (dc p hp.1).continuousWithinAt
  obtain ⟨C,hC⟩ := hkc.exists_bound_of_continuousOn hdK
  have ha : a ∈ Metric.closedBall a r := Metric.mem_closedBall_self hr.le
  have hc (b) (hb : b ∈ Metric.closedBall a r) : Continuous (fun y => F (b,y)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (hsub hb y).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have hdca : Continuous (fun y => D (a,y)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (dc (a,y) ha).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have hm : ∀ᶠ b in 𝓝 a, AEStronglyMeasurable (fun y => F (b,y)) (μ.restrict K) := by
    filter_upwards [Metric.closedBall_mem_nhds a hr] with b hb
    exact (hc b hb).aestronglyMeasurable
  have hi : IntegrableOn (fun y => F (a,y)) K μ :=
    (hc a ha).continuousOn.integrableOn_compact hk
  have hib : IntegrableOn (fun _ => C) K μ :=
    continuousOn_const.integrableOn_compact hk
  have hbnd : ∀ᵐ y ∂μ.restrict K, ∀ b ∈ Metric.ball a r, ‖D (b,y)‖ ≤ C := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with y hy
    exact fun b hb => hC (b,y) ⟨Metric.ball_subset_closedBall hb,hy⟩
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun b y => F (b,y)) (F' := fun b y => D (b,y))
    hr hm hi hdca.aestronglyMeasurable hbnd hib
    (Eventually.of_forall fun y b hb => hd b (Metric.ball_subset_closedBall hb) y))

/-- The partial derivative depends continuously on the parameter. -/
theorem integral_C1 {F : X × Y → ℝ} {a : X} {K : Set Y} (hk : IsCompact K)
    (hs : ∀ᶠ b in 𝓝 a, ∀ y : Y, ContDiffAt ℝ 1 F (b,y)) :
    ContDiffAt ℝ 1 (fun b => ∫ y in K, F (b,y) ∂μ) a := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hs
  let L : X →L[ℝ] X × Y := (ContinuousLinearMap.id ℝ X).prod 0
  let D := fun p : X × Y => (fderiv ℝ F p).comp L
  have hnear (b : X) (hb : b ∈ Metric.ball a r) :
      ∀ᶠ c in 𝓝 b, ∀ y : Y, ContDiffAt ℝ 1 F (c,y) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hb] with c hc
    exact hsub hc
  have hc (b : X) (hb : b ∈ Metric.ball a r) :
      ContinuousAt (fun x => ∫ y in K, D (x,y) ∂μ) b := by
    apply integral_cont hk
    filter_upwards [hnear b hb] with c hc
    intro y
    have hfd : ContDiffAt ℝ 0 (fderiv ℝ F) (c,y) :=
      (hc y).fderiv_right (by norm_num)
    exact (hfd.clm_comp contDiffAt_const).continuousAt
  have ht : ContDiffOn ℝ (0 + 1) (fun b => ∫ y in K, F (b,y) ∂μ) (Metric.ball a r) := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball).mpr ⟨?_,by simp,?_⟩
    · exact fun b hb =>
        (integral_deriv (μ := μ) hk (hnear b hb)).differentiableAt.differentiableWithinAt
    · have h : ContinuousOn (fun x => ∫ y in K, D (x,y) ∂μ) (Metric.ball a r) :=
        fun b hb => (hc b hb).continuousWithinAt
      exact contDiffOn_zero.mpr (h.congr fun b hb => (integral_deriv (μ := μ) hk (hnear b hb)).fderiv)
  simpa using ht.contDiffAt (Metric.ball_mem_nhds a hr)

end Compact
end SmoothVolume
end Lp
end
#print axioms Lp.SmoothVolume.integral_C1


/-! # Continuity in the normal and the exponent

The local reflection of the hyperplane used in the first derivative
calculation also identifies the integration domains for varying exponents.
The normal can be any nonzero vector, including vectors on coordinate axes.
-/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.SmoothVolume
variable {n : ℕ} {p : ℝ}

/-- An intrinsic Euclidean section has C¹ volume away from the zero normal. -/
theorem section_C1 {b : E n} (hb : b ≠ 0) (hp : 2 ≤ p) :
    ContDiffAt ℝ 1 (sectionVol p) b := by
  let a := unitDir b
  have ha : ‖a‖ = 1 := unit_norm hb
  have hne : a + unitDir b ≠ 0 := by
    change a + a ≠ 0
    rw [← two_smul ℝ]
    exact smul_ne_zero two_ne_zero (norm_ne_zero_iff.mp (by rw [ha]; norm_num))
  have hw : ∀ᶠ c in 𝓝 b, c ≠ 0 ∧ a + unitDir c ≠ 0 :=
    (eventually_ne_nhds hb).and
      ((continuousAt_const.add (unit_smooth hb).continuousAt).eventually_ne hne)
  let F := fun z : E n × plane a => cutoff (gauge p (flipPlane a (unitDir z.1) (z.2 : E n)))
  have hs : ∀ᶠ c in 𝓝 b, ∀ x : plane a, ContDiffAt ℝ 1 F (c,x) := by
    filter_upwards [hw] with c hc
    intro x
    exact (cutoff_smooth.comp (gauge_smooth n hp)).contDiffAt.comp (c,x)
      (flip_smooth hc.1 hc.2 x)
  let k := multiplier (Module.finrank ℝ (plane a)) p
  have hp' : 0 < p := by linarith
  have hk : 0 < k := multiplier_pos _ hp'
  have hd := integral_C1 (μ := volume) (compact_domain a) hs
  apply (hd.div_const k).congr_of_eventuallyEq
  filter_upwards [hw] with c hc
  change sectionVol p c = (∫ x in domain a, cutoff (gauge p
    (flipPlane a (unitDir c) (x : E n)))) / k
  rw [volume_formula a _ hp', flip_normal (ha.trans (unit_norm hc.1).symm), unit_volume hc.1]
  exact (mul_div_cancel_left₀ _ hk.ne').symm

theorem roots_C1 {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    ContDiffAt ℝ 1 roots x := by
  apply (contDiffAt_piLp 2).2
  intro i
  exact (contDiffAt_apply ℝ ℝ i x).sqrt (hx i).ne'

theorem multiplier_cont (d : ℕ) (hp : 0 < p) : ContinuousAt (multiplier d) p := by
  let H := fun z : ℝ × ℝ => weight z.2 * (z.2 ^ (1/z.1)) ^ d
  have hs : ∀ᶠ q in 𝓝 p, ∀ t : ℝ, ContinuousAt H (q,t) := by
    filter_upwards [lt_mem_nhds hp] with q hq
    intro t
    have hr : ContinuousAt (fun z : ℝ × ℝ => 1/z.1) (q,t) :=
      continuousAt_const.div continuousAt_fst hq.ne'
    have hc : ContinuousAt (fun z : ℝ × ℝ => z.2 ^ (1/z.1)) (q,t) :=
      continuousAt_snd.rpow hr (.inr (one_div_pos.mpr hq))
    exact ((weight_cont.comp continuous_snd).continuousAt).mul (hc.pow d)
  have hi := integral_cont (μ := volume) (K := Icc (0:ℝ) 1) isCompact_Icc hs
  apply hi.congr
  exact Eventually.of_forall fun q => integral_Icc_eq_integral_Ioc

theorem gauge_joint {X : Type*} [TopologicalSpace X] {v : X → E n} {q : X → ℝ} {b : X}
    (hv : ContinuousAt v b) (hq : ContinuousAt q b) (h : 0 < q b) :
    ContinuousAt (fun x => gauge (q x) (v x)) b := by
  suffices ∀ s : Finset (Fin n), ContinuousAt (fun x => ∑ i ∈ s, |v x i| ^ q x) b from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    have he : Continuous (fun y : E n => y i) := by fun_prop
    exact ((he.continuousAt.comp hv).abs.rpow hq (.inr h)).add ih

set_option maxHeartbeats 1200000 in
/-- Joint continuity of the raw volume, including normals with zero coordinates. -/
theorem section_joint {b : E n} (hb : b ≠ 0) (hp : 0 < p) :
    ContinuousAt (fun z : E n × ℝ => sectionVol z.2 z.1) (b,p) := by
  let a := unitDir b
  have ha : ‖a‖ = 1 := unit_norm hb
  have hne : a + unitDir b ≠ 0 := by
    change a + a ≠ 0
    rw [← two_smul ℝ]
    exact smul_ne_zero two_ne_zero (norm_ne_zero_iff.mp (by rw [ha]; norm_num))
  have hw : ∀ᶠ c in 𝓝 b, c ≠ 0 ∧ a + unitDir c ≠ 0 :=
    (eventually_ne_nhds hb).and
      ((continuousAt_const.add (unit_smooth hb).continuousAt).eventually_ne hne)
  have hf : Tendsto (fun z : E n × ℝ => z.1) (𝓝 (b,p)) (𝓝 b) := continuousAt_fst
  have hp' : ∀ᶠ z : E n × ℝ in 𝓝 (b,p), 0 < z.2 :=
    continuousAt_snd.eventually (lt_mem_nhds hp)
  have hnear := (hf.eventually hw).and hp'
  let F := fun z : (E n × ℝ) × plane a =>
    cutoff (gauge z.1.2 (flipPlane a (unitDir z.1.1) (z.2 : E n)))
  have hs : ∀ᶠ c in 𝓝 (b,p), ∀ x : plane a, ContinuousAt F (c,x) := by
    filter_upwards [hnear] with c hc
    intro x
    have hv : ContinuousAt (fun z : (E n × ℝ) × plane a =>
        flipPlane a (unitDir z.1.1) (z.2 : E n)) (c,x) := by
      have hproj : ContinuousAt (fun z : (E n × ℝ) × plane a => (z.1.1,z.2)) (c,x) :=
        by fun_prop
      have ht := (flip_smooth hc.1.1 hc.1.2 x).continuousAt.comp_of_eq hproj rfl
      exact ht
    have hq : ContinuousAt (fun z : (E n × ℝ) × plane a => z.1.2) (c,x) := by fun_prop
    have hg := cutoff_smooth.continuous.continuousAt.comp (gauge_joint hv hq hc.2)
    exact hg
  let d := Module.finrank ℝ (plane a)
  have hm : ContinuousAt (fun z : E n × ℝ => multiplier d z.2) (b,p) :=
    (multiplier_cont d hp).comp_of_eq continuousAt_snd rfl
  have ht := integral_cont (μ := volume) (compact_domain a) hs
  apply (ht.div hm (multiplier_pos d hp).ne').congr_of_eventuallyEq
  filter_upwards [hnear] with c hc
  change sectionVol c.2 c.1 = (∫ x in domain a, cutoff (gauge c.2
    (flipPlane a (unitDir c.1) (x : E n)))) / multiplier d c.2
  rw [volume_formula a _ hc.2, flip_normal (ha.trans (unit_norm hc.1.1).symm), unit_volume hc.1.1]
  exact (mul_div_cancel_left₀ _ (multiplier_pos d hc.2).ne').symm

end Lp.SmoothVolume
end
#print axioms Lp.SmoothVolume.section_joint
#print axioms Lp.SmoothVolume.section_C1

