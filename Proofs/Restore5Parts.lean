import R93ACParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Exact5AC
import OverlapU

/-! Integrating the scale derivative by parts after Tonelli, Section 5 Step 1. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace Lp.Overlap.Manuscript
variable {q r z t : ℝ}

theorem intervalAC_continuousAt {R : ℝ} {f : ℝ → ℝ} (h : IntervalAC f R)
    (hz : z ∈ Ioo (0:ℝ) R) : ContinuousAt f z := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := h ε hε
  refine ⟨min δ (min z (R-z)),lt_min hδ (lt_min hz.1 (sub_pos.mpr hz.2)),?_⟩
  intro u hu
  rw [Real.dist_eq,lt_min_iff,lt_min_iff] at hu
  have hu₀ : 0 ≤ u := by linarith [(abs_lt.mp hu.2.1).1]
  have hu₁ : u ≤ R := by linarith [(abs_lt.mp hu.2.2).2]
  have one (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ R) (hxy : x ≤ y) (hd : y-x < δ) :
      |f y - f x| < ε := by
    have hp : Set.Pairwise (↑(Finset.range 1)) (fun _ _ : ℕ => Disjoint (Ioc x y) (Ioc x y)) := by
      intro i hi j hj hij
      have hi' : i = 0 := by simpa using hi
      have hj' : j = 0 := by simpa using hj
      exact (hij (hi'.trans hj'.symm)).elim
    simpa using h 1 (fun _ => x) (fun _ => y) (fun _ _ => ⟨hx,hxy,hy⟩) hp (by simpa using hd)
  rw [Real.dist_eq]
  rcases le_total z u with he|he
  · exact one z u hz.1.le hu₁ he (abs_lt.mp hu.1).2
  rw [abs_sub_comm]
  exact one u z hu₀ hz.2.le he (by linarith [(abs_lt.mp hu.1).1])

def scaleDerivative (q z r : ℝ) := weight q 0 z * deriv (fun y => y*L q (r/y^q)) z
def scaleMean (q r : ℝ) := ∫ z in Ioo (0:ℝ) 1, scaleDerivative q z r

/-- Except for the one value where the inner argument is at the end of the
support, the two random variables in the derivative formula coincide. -/
theorem negNSlope_scale (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : 0 < r) :
    (fun z => negNSlope q z r) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      fun z => scaleDerivative q z r := by
  have hp := zero_lt_one.trans (b_gt (show q < 1 by linarith [hq.2]))
  have hn : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ (r/b q)^(1/q) := by
    simp [ae_iff,measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hn] with z hz hne
  have hc : r/z^q ≠ b q := by
    intro he
    have ht : r/b q = z^q := (div_eq_iff hp.ne').mpr (by
      rw [mul_comm];exact (div_eq_iff (Real.rpow_pos_of_pos hz.1 q).ne').mp he)
    apply hne
    rw [ht,← Real.rpow_mul hz.1.le,mul_one_div_cancel hq.1.ne',Real.rpow_one]
  rw [negNSlope,scaleDerivative,(scaled_L_derivative hq hr hz.1 hc).deriv]
def boundary (q r z : ℝ) := weight q 0 z * (z*L q (r/z^q) - z*L q r)
def interiorTerm (q r z : ℝ) :=
  scaleDerivative q z r - L q r * weight q 0 z + 2*q * fullLoss q r z

theorem boundary_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : 0 < r)
    (hz : z ∈ Ioo (0:ℝ) 1) (hne : r/z^q ≠ b q) :
    HasDerivAt (boundary q r) (interiorTerm q r z) z := by
  have h₁ := sub_pos.mpr hz.2
  have hw : HasDerivAt (weight q 0) (2*q*weight q 0 z / (1-z)) z := by
    have hd := ((hasDerivAt_id' z).const_sub 1).rpow_const (p := -2*q) (Or.inl h₁.ne')
    unfold weight
    simp only [Real.rpow_zero,one_mul]
    apply (hd.const_mul (1-2*q)).congr_deriv
    rw [Real.rpow_sub_one h₁.ne']
    ring
  have hd := (scaled_L_derivative hq hr hz.1 hne).sub ((hasDerivAt_id' z).mul_const (L q r))
  apply (hw.mul hd).congr_deriv
  simp only [interiorTerm,scaleDerivative,(scaled_L_derivative hq hr hz.1 hne).deriv,fullLoss,factor,Pi.sub_apply]
  ring

theorem boundary_zero (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    Tendsto (boundary q r) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (boundary q r) (𝓝[<] 1) (𝓝 0) := by
  have ha := sub_pos.mpr hr.2
  have hb : 0 < 1-2*q := by linarith [hq.2]
  have h₀ : Tendsto (fun z : ℝ => weight q 0 z * z) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ => weight q 0 z * z) 0 := by
      unfold weight
      simp only [Real.rpow_zero,one_mul]
      fun_prop (disch := norm_num)
    simpa using hc.continuousWithinAt (s := Ioi 0) |>.tendsto
  have h₁ : Tendsto (fun z : ℝ => (1-2*q)*(1-z)^(1-2*q)*(1/(1-r))) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ => (1-2*q)*(1-z)^(1-2*q)*(1/(1-r))) :=
      (continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
        (fun _ => Or.inr hb.le))).mul continuous_const
    simpa [Real.zero_rpow hb.ne'] using ((hc.continuousAt (x := 1)).continuousWithinAt
      (s := Iio 1)).tendsto
  constructor
  · refine squeeze_zero_norm' ?_ h₀
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds zero_lt_one)] with x hx hx'
    have hxx : x ∈ Ioo (0:ℝ) 1 := ⟨hx,hx'⟩
    have hw := weight_pos hq.2 0 hxx
    change ‖weight q 0 x * rawPrimitive q r x‖ ≤ weight q 0 x * x
    rw [norm_mul,Real.norm_of_nonneg hw.le]
    exact mul_le_mul_of_nonneg_left (raw_bounds hq hr hxx le_rfl hr.2).1 hw.le
  · refine squeeze_zero_norm' ?_ h₁
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds zero_lt_one)] with x hx hx'
    have hxx : x ∈ Ioo (0:ℝ) 1 := ⟨hx',hx⟩
    have hw := sub_pos.mpr hxx.2
    have hh := weight_pos hq.2 0 hxx
    change ‖weight q 0 x * rawPrimitive q r x‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg hh.le]
    apply (mul_le_mul_of_nonneg_left (raw_bounds hq hr hxx le_rfl hr.2).2 hh.le).trans
    rw [weight,Real.rpow_zero,one_mul,
      show (1-2*q) = -2*q+1 by ring,Real.rpow_add_one hw.ne']
    exact le_of_eq (by ring)

/-- Use the integral representation of the absolutely continuous primitive,
with no partition at the end of the support of L. -/
theorem raw_parts (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : 0 < r)
    {u v : ℝ} (hu : 0 < u) (hv : v < 1) (huv : u ≤ v) :
    (∫ z in u..v, interiorTerm q r z) = boundary q r v - boundary q r u := by
  let d (z : ℝ) := 2*q*weight q 0 z / (1-z)
  let g (z : ℝ) := deriv (scalePrimitive q r) z - L q r
  have hw (z : ℝ) (hz : z ∈ Icc u v) : HasDerivAt (weight q 0) (d z) z := by
    have h₁ := sub_pos.mpr (hz.2.trans_lt hv)
    have hd := ((hasDerivAt_id' z).const_sub 1).rpow_const (p := -2*q) (Or.inl h₁.ne')
    unfold d weight
    simp only [Real.rpow_zero,one_mul]
    apply (hd.const_mul (1-2*q)).congr_deriv
    rw [Real.rpow_sub_one h₁.ne']
    ring
  have hdi : IntervalIntegrable d volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le huv]
    intro z hz
    exact (((continuousAt_const.mul (hw z hz).continuousAt).div
      (continuousAt_const.sub continuousAt_id) (sub_pos.mpr (hz.2.trans_lt hv)).ne')).continuousWithinAt
  have hac := raw_absolute hq hr zero_le_one
  have hc : ContinuousOn (rawPrimitive q r) (Icc u v) := fun _ hz =>
    (intervalAC_continuousAt hac ⟨hu.trans_le hz.1,hz.2.trans_lt hv⟩).continuousWithinAt
  have hrec (x : ℝ) (hx : x ∈ Icc u v) : IntervalIntegrable g volume u x ∧
      (∫ z in u..x, g z) = rawPrimitive q r x - rawPrimitive q r u := by
    obtain ⟨hi,he⟩ := scale_recovers hq hr hu.le (hu.le.trans hx.1)
    have hj : IntervalIntegrable (fun _ => L q r) volume u x := intervalIntegrable_const
    refine ⟨hi.sub hj,?_⟩
    unfold g
    rw [intervalIntegral.integral_sub hi hj,he,intervalIntegral.integral_const,smul_eq_mul]
    unfold rawPrimitive
    ring
  refine Eq.trans ?_ (ac_parts_interval huv hw hdi hc (hrec v (right_mem_Icc.mpr huv)).1
    (fun _ h => (hrec _ h).2))
  apply intervalIntegral.integral_congr
  intro z _
  unfold interiorTerm scaleDerivative fullLoss factor d g rawPrimitive scalePrimitive
  ring

private theorem parts_limit {f H : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 1)
    (h₀ : Tendsto H (𝓝[>] 0) (𝓝 0)) (h₁ : Tendsto H (𝓝[<] 1) (𝓝 0))
    (he : ∀ {u v : ℝ}, 0 < u → v < 1 → u ≤ v → (∫ z in u..v, f z) = H v - H u) :
    (∫ z in (0:ℝ)..1, f z) = 0 := by
  let P (x : ℝ) := ∫ z in (0:ℝ)..x, f z
  have hc (x : ℝ) : ContinuousWithinAt P (Icc 0 1) x :=
    intervalIntegral.continuousWithinAt_primitive (measure_singleton x)
      (by rw [min_self,max_eq_right zero_le_one]; exact hi)
  have hl (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : IntervalIntegrable f volume 0 x := by
    apply hi.mono_set
    rw [uIcc_of_le hx.1,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hx.2
  have hh (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : P v = H v := by
    have ht := (hc 0).tendsto.mono_left (nhdsWithin_le_of_mem
      (Icc_mem_nhdsGT zero_lt_one))
    have heq : Tendsto (fun u => P v - P u) (𝓝[>] 0) (𝓝 (H v - 0)) := by
      refine (tendsto_const_nhds.sub h₀).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hv.1] with u hu
      have h1 := hl _ (Ioo_subset_Icc_self hv)
      have h2 := hl u ⟨hu.1.le,hu.2.le.trans hv.2.le⟩
      rw [← he hu.1 hv.2 hu.2.le]
      exact eq_sub_iff_add_eq'.mpr (intervalIntegral.integral_add_adjacent_intervals h2
        (h2.symm.trans h1))
    simpa [P] using tendsto_nhds_unique (tendsto_const_nhds.sub ht) heq
  have ht := (hc 1).tendsto.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
  exact tendsto_nhds_unique ht (h₁.congr' (by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv using (hh _ hv).symm))

theorem negAverage_parts (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hi : IntegrableOn (fun z => negNSlope q z r) (Ioo 0 1)) :
    scaleMean q r = L q r - 2*q*(∫ z in Ioo (0:ℝ) 1, fullLoss q r z) := by
  have hj := (weight_integrable hq.2 (by norm_num : (-1:ℝ) < 0)).integrable.const_mul (L q r)
  have hk := (fullLoss_integrable hq hr).integrable.const_mul (2*q)
  have h := hi.integrable.congr (negNSlope_scale hq hr.1)
  have hij : Integrable (fun z => scaleDerivative q z r - L q r * weight q 0 z)
      (volume.restrict (Ioo (0:ℝ) 1)) := h.sub hj
  have hI : IntervalIntegrable (interiorTerm q r) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hij.add hk)
  obtain ⟨h₀,h₁⟩ := boundary_zero hq hr
  have he := parts_limit hI h₀ h₁ (fun hu hv h => raw_parts hq hr.1 hu hv h)
  unfold interiorTerm at he
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    integral_add hij hk,integral_sub h hj,integral_const_mul,integral_const_mul,
    ← betaMean,beta_mass hq] at he
  unfold scaleMean
  linarith only [he]

def regularSlope (q r : ℝ) := L q r - 2*q*(∫ z in Ioo (0:ℝ) 1, fullLoss q r z)

theorem regularSlope_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (regularSlope q) r := by
  unfold regularSlope
  have hc := L_cont hq.1 (by linarith [hq.2])
  apply ((branches_absolute hq).2.continuousAt hr.1).sub
  apply continuousAt_const.mul
  obtain ⟨d,h₁,h₂⟩ := exists_between hr.2
  have hi := (weight_integrable hq.2 (by norm_num : (-1:ℝ)<0)).integrable
  refine continuousAt_of_dominated (μ := volume.restrict (Ioo (0:ℝ) 1)) (F := fullLoss q)
    (Eventually.of_forall fun v => (fullLoss_meas hq v).aestronglyMeasurable) ?_
      (hi.mul_const (1/(1-d))) ?_
  · filter_upwards [Ioo_mem_nhds hr.1 h₁] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact fullLoss_bound hq ⟨hu.1,hu.2.trans h₂⟩ hz hu.2.le h₂
  exact Eventually.of_forall fun z => continuousAt_const.mul
    ((hc.continuousAt.comp (continuousAt_id.div_const _)).sub hc.continuousAt)

theorem slope_ae (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    scaleMean q =ᵐ[volume.restrict (Ioc 0 1)] regularSlope q := by
  have hi := negNSlope_integrable hq zero_le_one
  have h' := ((integrable_prod_iff' hi.aestronglyMeasurable).mp hi).1
  have hn : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by simp [ae_iff,measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,h',ae_restrict_of_ae hn] with t ht hj he
  exact negAverage_parts hq ⟨ht.1,lt_of_le_of_ne ht.2 he⟩ hj

theorem slope_repr {f g G : ℝ → ℝ} (hr : r ∈ Ioo (0:ℝ) 1)
    (ha : f =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] g)
    (ht : ∀ {s : ℝ}, 0 ≤ s → IntervalIntegrable f volume 0 s ∧
      G 0 - G s = ∫ y in (0:ℝ)..s, f y)
    : G =ᶠ[𝓝 r] fun s => G 0 - ∫ y in (0:ℝ)..s, g y := by
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
  calc
    G s = G 0 - ∫ y in (0:ℝ)..s, f y := by
      rw [← (ht hs.1.le).2,sub_sub_cancel]
    _ = _ := by
      rw [intervalIntegral.integral_of_le hs.1.le,intervalIntegral.integral_of_le hs.1.le]
      apply congrArg (fun x => G 0 - x)
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioc_right hs.2.le) ha)

theorem slope_integ {f g : ℝ → ℝ}
    (ha : f =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] g)
    (hf : IntervalIntegrable f volume 0 1) :
    IntegrableOn g (Ioc 0 1) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf).integrable.congr ha

theorem slope_at {g : ℝ → ℝ} (hr : r ∈ Ioo (0:ℝ) 1)
    (hi : IntegrableOn g (Ioc 0 1)) (hc : ContinuousAt g r) :
    HasDerivAt (fun x => ∫ y in (0:ℝ)..x, g y) (g r) r := by
  have hj : IntervalIntegrable g volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le]
    exact hi.mono_set (Ioc_subset_Ioc_right hr.2.le)
  have hm : StronglyMeasurableAtFilter g (𝓝 r) volume :=
    ⟨Ioc 0 1,Ioc_mem_nhds hr.1 hr.2,hi.integrable.aestronglyMeasurable⟩
  exact intervalIntegral.integral_hasDerivAt_right hj hm hc

theorem slope_to_deriv {f g G : ℝ → ℝ} (hr : r ∈ Ioo (0:ℝ) 1)
    (ha : f =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] g)
    (ht : ∀ {s : ℝ}, 0 ≤ s → IntervalIntegrable f volume 0 s ∧
      G 0 - G s = ∫ y in (0:ℝ)..s, f y)
    (hc : ContinuousAt g r) : HasDerivAt G (-g r) r := by
  have hd := slope_at hr (slope_integ ha (ht zero_le_one).1) hc
  exact (hd.const_sub (G 0)).congr_of_eventuallyEq (slope_repr hr ha ht)

theorem U_deriv_ae_Ioc (hq : q ∈ Ioo (0:ℝ) (1/2)) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) R), -deriv (U q) r = negAverage q r := by
  have hv := (U_tonelli hq hR).1.ae_hasDerivAt_integral
  rw [uIcc_of_le hR] at hv
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hv] with x hx hd
  have he : U q =ᶠ[𝓝 x] fun t => U q 0 - ∫ s in (0:ℝ)..t, negAverage q s := by
    filter_upwards [Ioi_mem_nhds hx.1] with t ht
    rw [← (U_tonelli hq (le_of_lt ht)).2, sub_sub_cancel]
  have h := ((hd (Ioc_subset_Icc_self hx) 0 ⟨le_rfl,hR⟩).const_sub (U q 0)).congr_of_eventuallyEq he
  rw [h.deriv,neg_neg]

/-- Both expectations in lines 1377–1380 on the whole positive half-line.
The exceptional sets for the bounded intervals have a countable union. -/
theorem U_expectations_ae (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), -deriv (U q) r = negAverage q r ∧
      negAverage q r = scaleMean q r := by
  have hall (n : ℕ) : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioc 0 (n:ℝ) →
      -deriv (U q) r = negAverage q r :=
    (ae_restrict_iff' measurableSet_Ioc).mp (U_deriv_ae_Ioc hq (Nat.cast_nonneg n))
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (ae_all_iff.mpr hall)]
    with r hr hd
  obtain ⟨n,hn⟩ := exists_nat_gt r
  exact ⟨hd n ⟨hr,hn.le⟩,integral_congr_ae (negNSlope_scale hq hr)⟩
theorem U_deriv_ae (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∀ᵐ r ∂volume.restrict (Ioo (0:ℝ) 1), -deriv (U q) r = negAverage q r :=
  ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self (U_deriv_ae_Ioc hq zero_le_one)

/-- On each interval the absolutely continuous function U is recovered by
integrating its own a.e. derivative. This uses only Tonelli and differentiation
of indefinite integrals, before the identification with a continuous slope. -/
theorem U_recovers (hq : q ∈ Ioo (0:ℝ) (1/2)) {s : ℝ} (hs : 0 ≤ s) :
    IntervalAC (U q) s ∧ IntervalIntegrable (fun y => -deriv (U q) y) volume 0 s ∧
      U q 0 - U q s = ∫ y in (0:ℝ)..s, -deriv (U q) y := by
  obtain ⟨hi,he⟩ := U_tonelli hq hs
  have ha : negAverage q =ᵐ[volume.restrict (Ioc (0:ℝ) s)] fun y => -deriv (U q) y :=
    Filter.EventuallyEq.symm (U_deriv_ae_Ioc hq hs)
  refine ⟨U_absolute hq hs,?_,?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs] at hi ⊢
    exact hi.integrable.congr ha
  · rw [he,intervalIntegral.integral_of_le hs,intervalIntegral.integral_of_le hs]
    exact integral_congr_ae ha

/-- The cutoff gives a single modulus of absolute continuity on the half-axis. -/
theorem U_global (hq : q ∈ Ioo (0:ℝ) (1/2)) : HalfLineAC (U q) := by
  have hb := zero_le_one.trans (b_gt (show q < 1 by linarith [hq.2])).le
  exact (U_absolute hq hb).constant_tail hb (fun _ hr => U_vanish hq.1 hq.2 hr)

/-- Continuity of U on the full positive axis follows from absolute
continuity on the half-axis. This is used to identify the open
positive set of U−V. The integral representation in U_recovers yields
the pointwise derivative below. -/
theorem U_cont_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : 0 < r) :
    ContinuousAt (U q) r :=
  (U_global hq).continuousAt hr
theorem U_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (U q) (-L q r + 2*q*(∫ z in Ioo (0:ℝ) 1, fullLoss q r z)) r := by
  have ha : (fun y => -deriv (U q) y) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] regularSlope q :=
    by
      have he : Ioc (0:ℝ) 1 ⊆ Ioi 0 := fun _ ht => ht.1
      filter_upwards [ae_restrict_of_ae_restrict_of_subset he (U_expectations_ae hq),
        slope_ae hq] with y hy hs
      exact hy.1.trans (hy.2.trans hs)
  have hd := slope_to_deriv (G := U q) hr ha (fun hs => (U_recovers hq hs).2)
    (regularSlope_cont hq hr)
  apply hd.congr_deriv
  unfold regularSlope
  ring

end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.U_deriv_ae
