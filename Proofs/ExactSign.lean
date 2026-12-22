import OverlapIntegrals
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # The nonempty bounded open interval on which U exceeds V -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Lp.Arc
variable {U V : ℝ → ℝ} {b p : ℝ}

/-- The nonempty positive set follows from the zero moment and the
strictly negative tail, before any interval hypothesis. -/
theorem positive_witness (cutoff : 1 < b) (pos : ∀ r : ℝ, 0 < r → 0 < V r)
    (vanish : ∀ r, b ≤ r → U r = 0)
    (hi : IntegrableOn (density p U V) (Ioi 0))
    (hz : (∫ r in Ioi (0:ℝ), density p U V r) = 0) :
    ∃ r : ℝ, 0 < r ∧ V r < U r := by
  by_contra! he
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun r => -density p U V r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 0 ≤ -density p U V r
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (Overlap.kernelWeight_pos p hr).le (sub_nonpos.mpr (he r hr)))
  have h : 0 < ∫ r in Ioi (0:ℝ), -density p U V r := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi.neg).mpr
    have hb : 0 < volume (Ioi b) := by simp [Real.volume_Ioi]
    apply hb.trans_le
    apply measure_mono
    intro r hr
    have hr' := (zero_lt_one.trans cutoff).trans (mem_Ioi.mp hr)
    refine ⟨?_,hr'⟩
    change -density p U V r ≠ 0
    have hl : U r < V r := (vanish r (le_of_lt hr)).trans_lt (pos r hr')
    exact (neg_pos.mpr (mul_neg_of_pos_of_neg (Overlap.kernelWeight_pos p hr')
      (sub_neg.mpr hl))).ne'
  rw [integral_neg,hz,neg_zero] at h
  exact lt_irrefl _ h

theorem positive_nonempty_bounded (cutoff : 1 < b)
    (pos : ∀ r : ℝ, 0 < r → 0 < V r) (vanish : ∀ r, b ≤ r → U r = 0)
    (hi : IntegrableOn (density p U V) (Ioi 0))
    (hz : (∫ r in Ioi (0:ℝ), density p U V r) = 0) :
    {r : ℝ | 0 < r ∧ V r < U r}.Nonempty ∧
    0 ∈ lowerBounds {r : ℝ | 0 < r ∧ V r < U r} ∧
    b ∈ upperBounds {r : ℝ | 0 < r ∧ V r < U r} := by
  obtain ⟨r,hr,he⟩ := positive_witness cutoff pos vanish hi hz
  refine ⟨⟨r,hr,he⟩,fun _ hx => hx.1.le,?_⟩
  intro x hx
  by_contra! h
  exact (pos x hx.1).not_ge ((le_of_lt hx.2).trans_eq (vanish _ h.le))

/-- Interval means order convexity here. Neither the existence nor the
location of its two endpoints is included in this hypothesis. -/
theorem positive_interval_exact (cutoff : 1 < b)
    (pos : ∀ r : ℝ, 0 < r → 0 < V r) (vanish : ∀ r, b ≤ r → U r = 0)
    (cont : ContinuousOn (fun r => U r - V r) (Ioi 0))
    (hi : IntegrableOn (density p U V) (Ioi 0))
    (hz : (∫ r in Ioi (0:ℝ), density p U V r) = 0)
    (hint : OrdConnected {r : ℝ | 0 < r ∧ V r < U r}) :
    ∃ c d : ℝ, 0 ≤ c ∧ c < d ∧ d < b ∧
      {r : ℝ | 0 < r ∧ V r < U r} = Ioo c d := by
  let E := {r : ℝ | 0 < r ∧ V r < U r}
  obtain ⟨hne,hl,hu⟩ := positive_nonempty_bounded cutoff pos vanish hi hz
  let c := sInf E
  let d := sSup E
  have hc : 0 ≤ c := le_csInf hne hl
  have hd : d ≤ b := csSup_le hne hu
  have h₁ (r : ℝ) (hr : 0 < r) (he : V r < U r) : r ∈ Icc c d :=
    ⟨csInf_le ⟨0,hl⟩ (show r ∈ E from ⟨hr,he⟩),le_csSup ⟨b,hu⟩ (show r ∈ E from ⟨hr,he⟩)⟩
  have h₂ (r : ℝ) (hr : r ∈ Ioo c d) : V r < U r := by
    obtain ⟨x,hx,hxr⟩ := exists_lt_of_csInf_lt hne hr.1
    obtain ⟨y,hy,hry⟩ := exists_lt_of_lt_csSup hne hr.2
    exact (hint.out hx hy (show r ∈ Icc x y from ⟨hxr.le,hry.le⟩)).2
  have h₃ (r : ℝ) (hr : 0 < r) (he : V r < U r) : r ∈ Ioo c d := by
    have hs := (cont.continuousAt (Ioi_mem_nhds hr)).tendsto
    have hnear : ∀ᶠ y in 𝓝 r, 0 < y ∧ V y < U y := by
      filter_upwards [Ioi_mem_nhds hr,hs.eventually (Ioi_mem_nhds (sub_pos.mpr he))] with y hy hy'
      exact ⟨hy,sub_pos.mp hy'⟩
    obtain ⟨u,hu,hu'⟩ := ((show ∀ᶠ u in 𝓝[<] r, 0 < u ∧ V u < U u from
      nhdsWithin_le_nhds hnear).and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    obtain ⟨v,hv,hv'⟩ := ((show ∀ᶠ v in 𝓝[>] r, 0 < v ∧ V v < U v from
      nhdsWithin_le_nhds hnear).and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    exact ⟨(h₁ u hu.1 hu.2).1.trans_lt hu',lt_of_lt_of_le hv' (h₁ v hv.1 hv.2).2⟩
  obtain ⟨r,hr,he⟩ := hne
  have hr' := h₃ r hr he
  have hcd' := hr'.1.trans hr'.2
  refine ⟨c,d,hc,hcd',?_,?_⟩
  · refine lt_of_le_of_ne hd ?_
    intro h
    rw [h] at hcd'
    have hb := zero_lt_one.trans cutoff
    have hb' : U b - V b < 0 := sub_neg.mpr ((vanish b le_rfl).trans_lt (pos b hb))
    have hg := (cont.continuousAt (Ioi_mem_nhds hb)).tendsto
    have ht : ∀ᶠ x in 𝓝[<] b, U x - V x < 0 :=
      nhdsWithin_le_nhds (hg.eventually (Iio_mem_nhds hb'))
    obtain ⟨z,hz,hz'⟩ := (ht.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT hcd'))).exists
    exact hz.not_ge (sub_pos.mpr (h₂ z (by rwa [h]))).le
  ext x
  exact ⟨fun hx => h₃ _ hx.1 hx.2,fun hx => ⟨hc.trans_lt hx.1,h₂ x hx⟩⟩


theorem fourth_open {c d t : ℝ} (hc : 0 ≤ c) (hcd : c < d)
    (hi : {r : ℝ | 0 < r ∧ V r < U r} = Ioo c d)
    (hp : 0 < p) (ht : t ∈ Ioo (0 : ℝ) 1)
    (i₀ : IntegrableOn (density p U V) (Ioi 0))
    (i₃ : IntegrableOn (moment p t U V 3) (Ioi 0))
    (i₄ : IntegrableOn (moment p t U V 4) (Ioi 0))
    (h₀ : ∫ r in Ioi (0 : ℝ), density p U V r = 0)
    (h₃ : ∫ r in Ioi (0 : ℝ), moment p t U V 3 r = 0) :
    (∫ r in Ioi (0 : ℝ), moment p t U V 4 r) < 0 := by
  let u := kernel p t c
  let v := kernel p t d
  have hu : 0 < u := kernel_pos ht.1 hc
  have hv : 0 < v := kernel_pos ht.1 (hc.trans hcd.le)
  have hD : 0 < secantD u v := by unfold secantD; positivity
  have hstrict (r : ℝ) (hr : r ∈ Ioo c d) :
      remainder u v (kernel p t r) * density p U V r < 0 := by
    have hy := hr
    rw [← hi] at hy
    have hr' : 0 < r := hy.1
    have h := (fourth_sign hp ht hc hcd hr').1 hr
    rw [fourth_residual hu hv (kernel_pos ht.1 hr'.le)] at h
    have hlt : remainder u v (kernel p t r) < 0 := by simpa only [zero_mul] using (div_lt_iff₀ hD).mp h
    exact mul_neg_of_neg_of_pos hlt (mul_pos (Overlap.kernelWeight_pos p hr') (sub_pos.mpr hy.2))
  have hn (r : ℝ) (hr : 0 < r) :
      remainder u v (kernel p t r) * density p U V r ≤ 0 := by
    by_cases hy : r ∈ Ioo c d
    · exact (hstrict r hy).le
    have hvu : U r ≤ V r := le_of_not_gt fun hz => hy (by rw [← hi]; exact ⟨hr,hz⟩)
    have h : 0 ≤ (kernel p t r ^ 3)^((4:ℝ)/3) - fourthLine u v (kernel p t r ^ 3) := by
      rcases eq_or_ne r c with h | _
      · subst r; exact sub_nonneg.mpr (fourth_interpolates hu hv).1.le
      rcases eq_or_ne r d with h | _
      · subst r; exact sub_nonneg.mpr (fourth_interpolates hu hv).2.le
      exact (fourth_sign hp ht hc hcd hr).2 hy
    rw [fourth_residual hu hv (kernel_pos ht.1 hr.le)] at h
    have hle : 0 ≤ remainder u v (kernel p t r) := by simpa only [zero_mul] using (le_div_iff₀ hD).mp h
    exact mul_nonpos_of_nonneg_of_nonpos hle (mul_nonpos_of_nonneg_of_nonpos
      (Overlap.kernelWeight_pos p hr).le (sub_nonpos.mpr hvu))
  let K := fun r => secantL u v * moment p t U V 3 r - secantD u v * moment p t U V 4 r -
    secantB u v * density p U V r
  have he (r : ℝ) : K r = -(remainder u v (kernel p t r) * density p U V r) := by
    unfold K moment remainder
    ring
  have ik : IntegrableOn K (Ioi (0 : ℝ)) :=
    ((i₃.const_mul (secantL u v)).sub (i₄.const_mul (secantD u v))).sub (i₀.const_mul (secantB u v))
  have hkn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] K := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    change 0 ≤ K r
    rw [he]
    exact neg_nonneg.mpr (hn r hr)
  have hk : 0 < ∫ r in Ioi (0 : ℝ), K r := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hkn ik).mpr
    have hb : 0 < volume (Ioo c d) := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)
    refine hb.trans_le (measure_mono ?_)
    intro r hr
    refine ⟨?_, hc.trans_lt hr.1⟩
    change K r ≠ 0
    rw [he]
    exact (neg_pos.mpr (hstrict r hr)).ne'
  have imid : IntegrableOn (fun r => secantL u v * moment p t U V 3 r -
      secantD u v * moment p t U V 4 r) (Ioi 0) :=
    (i₃.const_mul (secantL u v)).sub (i₄.const_mul (secantD u v))
  unfold K at hk
  rw [integral_sub imid (i₀.const_mul (secantB u v)),
    integral_sub (i₃.const_mul (secantL u v)) (i₄.const_mul (secantD u v)),
    integral_const_mul, integral_const_mul, integral_const_mul, h₃, h₀] at hk
  have hd : 0 < secantD u v := by unfold secantD; positivity
  by_contra! hge
  linarith [mul_nonneg hd.le hge]

set_option maxHeartbeats 650000 in
theorem critical_with_open_interval {A C : ℝ → ℝ} {c d t : ℝ}
    (hc : 0 ≤ c) (hcd : c < d)
    (hi : {r : ℝ | 0 < r ∧ V r < U r} = Ioo c d)
    (e : IntegralData A p U V C)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hz : deriv (normalized A) t = 0) :
    0 < deriv (deriv (normalized A)) t := by
  have hp : 0 < p := by linarith [e.exponent]
  have hct := e.prefactor t ⟨ht.1, ht.2.le⟩
  have h₃ := (mul_eq_zero.mp ((e.repr t ⟨ht.1, ht.2.le⟩).symm.trans hz)).resolve_left hct.ne'
  have i₃ := fun x (hx : x ∈ Ioo (0 : ℝ) 1) => moment_integrable hp hx e.integrable 3
  have i₄ := fun x (hx : x ∈ Ioo (0 : ℝ) 1) => moment_integrable hp hx e.integrable 4
  have h₄ : weighted p U V 4 t < 0 := fourth_open hc hcd hi hp ht e.integrable
    (i₃ t ht) (i₄ t ht) (zero_moment e) h₃
  have hpos : 0 < 3 * p * t ^ (p - 1) / (1 - t ^ p) := by
    have hd := sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 hp)
    have he := Real.rpow_pos_of_pos ht.1 (p - 1)
    positivity
  have heq : deriv (normalized A) =ᶠ[𝓝 t] fun x => C x * weighted p U V 3 x := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact e.repr x ⟨hx.1, hx.2.le⟩
  have hd := (e.smooth t ht).hasDerivAt.fun_mul (differentiate_weighted e.exponent ht e.integrable i₃ i₄)
  rw [heq.deriv_eq, hd.deriv, h₃, mul_zero, zero_add, sub_zero]
  exact mul_pos hct (mul_pos_of_neg_of_neg (neg_neg_of_pos hpos) h₄)

/-- §5, Lemma signcondition. The only sign-pattern assumption is
that the positive set is an interval. The other data are the previously
established regularity, cutoff, positivity and integral representation. -/
theorem critical_of_positive_interval {A C : ℝ → ℝ} {t : ℝ}
    (cutoff : 1 < b) (pos : ∀ r : ℝ, 0 < r → 0 < V r)
    (vanish : ∀ r, b ≤ r → U r = 0)
    (cont : ContinuousOn (fun r => U r - V r) (Ioi 0))
    (e : IntegralData A p U V C)
    (hint : OrdConnected {r : ℝ | 0 < r ∧ V r < U r})
    (ht : t ∈ Ioo (0 : ℝ) 1) (hz : deriv (normalized A) t = 0) :
    0 < deriv (deriv (normalized A)) t := by
  obtain ⟨c,d,hc,hcd,_,hi⟩ :=
    positive_interval_exact cutoff pos vanish cont e.integrable (zero_moment e) hint
  exact critical_with_open_interval hc hcd hi e ht hz

theorem positive_ordConnected (h : OverlapData U V b) :
    OrdConnected {r : ℝ | 0 < r ∧ V r < U r} := by
  constructor
  intro x hx z hz y hy
  rcases hy.1.eq_or_lt with he|hxy
  · rwa [← he]
  rcases hy.2.eq_or_lt with he|hyz
  · rwa [he]
  exact ⟨hx.1.trans hxy,positive_interval h hx.1 hxy hyz hx.2 hz.2⟩

theorem critical_from_sign {A C : ℝ → ℝ} {t : ℝ}
    (h : OverlapData U V b) (e : IntegralData A p U V C)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hz : deriv (normalized A) t = 0) :
    0 < deriv (deriv (normalized A)) t :=
  critical_of_positive_interval h.cutoff h.pos h.vanish h.cont e
    (positive_ordConnected h) ht hz

variable {f : ℝ → ℝ} {x : ℝ}

/-- Positive second derivative gives a strict minimum locally, before
any argument about the endpoints. Another nearby point with the same value
would be a local minimum too, contrary to the isolation of the critical point. -/
theorem strict_minimum_of_second (hc : ContinuousAt f x)
    (hz : deriv f x = 0) (h₂ : 0 < deriv (deriv f) x) :
    ∀ᶠ y in 𝓝[≠] x, f x < f y := by
  have hm : ∀ᶠ y in 𝓝 x, f x ≤ f y := isLocalMin_of_deriv_deriv_pos h₂ hz hc
  have hn : ∀ᶠ y in 𝓝[≠] x, deriv f y ≠ 0 :=
    (differentiableAt_of_deriv_ne_zero h₂.ne').hasDerivAt.eventually_ne h₂.ne'
  filter_upwards [hn,mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr hm)]
    with y hne hy
  refine hy.self_of_nhds.lt_of_ne ?_
  intro he
  have hy' : IsLocalMin f y := hy.mono fun _ hu => he.symm.trans_le hu
  exact hne hy'.deriv_eq_zero

private theorem strict_minimum_excludes_max
    (hs : ∀ᶠ y in 𝓝[≠] x, f x < f y) (hm : IsLocalMax f x) : False := by
  have hle : ∀ᶠ y in 𝓝 x, f y ≤ f x := hm
  obtain ⟨y,hy,hm'⟩ := (hs.and (nhdsWithin_le_nhds hle)).exists
  exact hy.not_ge hm'
private theorem interior_below
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, deriv f x = 0 → 0 < deriv (deriv f) x)
    {a b z : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hz : z ∈ Ioo a b) :
    f z < max (f a) (f b) := by
  have hsub := Icc_subset_Icc ha hb
  obtain ⟨w,hw,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (hz.1.trans hz.2).le) (hc.mono hsub)
  have no (u : ℝ) (hu : u ∈ Ioo a b) : ¬ IsMaxOn f (Icc a b) u := by
    have hv : u ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_lt hu.1,hu.2.trans_le hb⟩
    intro hu'
    have hmax := hu'.isLocalMax (Icc_mem_nhds hu.1 hu.2)
    have hz := hmax.deriv_eq_zero
    exact strict_minimum_excludes_max (strict_minimum_of_second
      (hc.continuousAt (Icc_mem_nhds hv.1 hv.2)) hz (hd u hv hz)) hmax
  have hlt : f z < f w := by
    refine lt_of_le_of_ne (isMaxOn_iff.mp hm z (Ioo_subset_Icc_self hz)) ?_
    intro he
    exact no z hz (isMaxOn_iff.mpr fun u hu => (isMaxOn_iff.mp hm u hu).trans_eq he.symm)
  rcases hw.1.eq_or_lt with h|h
  · rw [← h] at hlt
    exact hlt.trans_le (le_max_left _ _)
  rcases hw.2.eq_or_lt with h'|h'
  · rw [h'] at hlt
    exact hlt.trans_le (le_max_right _ _)
  exact (no w ⟨h,h'⟩ hm).elim

private theorem least_of_critical
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, deriv f x = 0 → 0 < deriv (deriv f) x)
    (hx : x ∈ Ioo (0:ℝ) 1) (hz : deriv f x = 0) :
    ∀ y ∈ Icc (0:ℝ) 1, y ≠ x → f x < f y := by
  have hm : ∀ᶠ y in 𝓝 x, f x ≤ f y := isLocalMin_of_deriv_deriv_pos
    (hd x hx hz) hz (hc.continuousAt (Icc_mem_nhds hx.1 hx.2))
  intro y hy hne
  rcases hne.lt_or_gt with he|he
  · have hn : ∀ᶠ z in 𝓝[<] x, z ∈ Ioo y x ∧ f x ≤ f z :=
      (eventually_mem_set.mpr (Ioo_mem_nhdsLT he)).and (nhdsWithin_le_nhds hm)
    obtain ⟨z,hz,hl⟩ := hn.exists
    exact (lt_max_iff.mp (hl.trans_lt (interior_below hc hd hy.1 hx.2.le hz))).resolve_right
      (lt_irrefl _)
  have hn : ∀ᶠ z in 𝓝[>] x, z ∈ Ioo x y ∧ f x ≤ f z :=
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT he)).and (nhdsWithin_le_nhds hm)
  obtain ⟨z,hz,hl⟩ := hn.exists
  exact (lt_max_iff.mp (hl.trans_lt (interior_below hc hd hx.1.le hy.2 hz))).resolve_left
    (lt_irrefl _)

structure CriticalMinimum (f : ℝ → ℝ) (x : ℝ) : Prop where
  second : 0 < deriv (deriv f) x
  nearby : ∀ᶠ y in 𝓝[≠] x, f x < f y
  least : ∀ y ∈ Icc (0:ℝ) 1, y ≠ x → f x < f y
  only : ∀ y ∈ Ioo (0:ℝ) 1, deriv f y = 0 → y = x
  decreasing : StrictAntiOn f (Icc 0 x)
  increasing : StrictMonoOn f (Icc x 1)

theorem criticalMinimum
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, deriv f x = 0 → 0 < deriv (deriv f) x)
    (hx : x ∈ Ioo (0:ℝ) 1) (hz : deriv f x = 0) :
    CriticalMinimum f x := by
  have h₂ := hd x hx hz
  have hnear := strict_minimum_of_second (hc.continuousAt (Icc_mem_nhds hx.1 hx.2)) hz h₂
  have hl := least_of_critical hc hd hx hz
  refine ⟨h₂,hnear,hl,?_,?_,?_⟩
  · intro y hy hy'
    by_contra he
    exact (hl y (Ioo_subset_Icc_self hy) he).not_ge
      (least_of_critical hc hd hy hy' x (Ioo_subset_Icc_self hx) (Ne.symm he)).le
  · intro a ha b hb hab
    have h := hl a ⟨ha.1,ha.2.trans hx.2.le⟩ (hab.trans_le hb.2).ne
    rcases hb.2.eq_or_lt with rfl|hb'
    · exact h
    have ht := interior_below hc hd ha.1 hx.2.le (show b ∈ Ioo a x from ⟨hab,hb'⟩)
    rwa [max_eq_left h.le] at ht
  intro a ha b hb hab
  have h := hl b ⟨hx.1.le.trans hb.1,hb.2⟩ (ha.1.trans_lt hab).ne'
  rcases ha.1.eq_or_lt with rfl|ha'
  · exact h
  have ht := interior_below hc hd hx.1.le hb.2 (show a ∈ Ioo x b from ⟨ha',hab⟩)
  rwa [max_eq_right h.le] at ht

theorem endpoint_after_minima {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, deriv f x = 0 → CriticalMinimum f x)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : f s < max (f 0) (f 1) := by
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  have hle : f s ≤ f x := isMaxOn_iff.mp hm s ⟨hs.1.le, hs.2.le⟩
  have hn : ∀ y ∈ Ioo (0 : ℝ) 1, ¬ IsMaxOn f (Icc 0 1) y := by
    intro y hy h
    have hm := h.isLocalMax (Icc_mem_nhds hy.1 hy.2)
    exact strict_minimum_excludes_max (hd y hy hm.deriv_eq_zero).nearby hm
  have hlt : f s < f x := by
    refine lt_of_le_of_ne hle ?_
    intro he
    exact hn s hs (isMaxOn_iff.mpr fun z hz => (isMaxOn_iff.mp hm z hz).trans_eq he.symm)
  rcases hx.1.eq_or_lt with h₀ | h₀
  · exact hlt.trans_le (by rw [← h₀]; exact le_max_left _ _)
  rcases hx.2.eq_or_lt with h₁ | h₁
  · exact hlt.trans_le (by rw [h₁]; exact le_max_right _ _)
  exact (hn x ⟨h₀, h₁⟩ hm).elim

theorem dim_three_strict {A U V C : ℝ → ℝ} {b p s : ℝ}
    (h : OverlapData U V b) (e : IntegralData A p U V C)
    (hs : s ∈ Ioo (0 : ℝ) 1) : A s < max (A 0) (A 1) := by
  have ht : Real.sqrt s ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hs.1, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hs.2)⟩
  have hmin : ∀ x ∈ Ioo (0:ℝ) 1, deriv (normalized A) x = 0 →
      CriticalMinimum (normalized A) x :=
    fun _ hx hz => criticalMinimum e.cont (fun _ ht' => critical_from_sign h e ht') hx hz
  have hlt := endpoint_after_minima e.cont hmin ht
  simp only [normalized, Real.sq_sqrt hs.1.le, zero_pow (by decide : 2 ≠ 0), one_pow] at hlt
  rcases lt_max_iff.mp hlt with h₀ | h₁
  · exact ((div_lt_div_iff_of_pos_right e.norm_pos).mp h₀).trans_le (le_max_left _ _)
  · exact ((div_lt_div_iff_of_pos_right e.norm_pos).mp h₁).trans_le (le_max_right _ _)

end Lp.Arc

namespace Lp
theorem arc_bound_exact {n : ℕ} {p : ℝ} {A : ℝ → ℝ} (hn : 3 ≤ n) (h : ArcInputs n p A)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : A s < max (A 0) (A 1) := by
  unfold ArcInputs at h
  split at h
  · obtain ⟨U,V,C,h,e⟩ := h
    exact Arc.dim_three_strict h e hs
  · obtain ⟨m,θ,C,P,R,B,J,h⟩ := h
    exact Arc.high_dim (by omega) h hs

end Lp
end

#print axioms Lp.arc_bound_exact
