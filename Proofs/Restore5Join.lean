import OverlapPrimitive

/-! Initial copy, lines 1242–1269. Both slopes at the junction,
strict concavity of the upper inverse and the logarithmic derivative proof. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap.Manuscript

variable {q r s t x y z : ℝ}

theorem plus_diff (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : z ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (plus q) z ∧ deriv (plus q) z < 0 := by
  have h₁ : 0 < 1-z := sub_pos.mpr hz.2
  have h₂ : 1-z < 1+z := by linarith [hz.1]
  have h := ((((hasDerivAt_id' z).const_add 1).rpow_const (p := q)
    (Or.inl (h₁.trans h₂).ne')).add
    (((hasDerivAt_id' z).const_sub 1).rpow_const (p := q) (Or.inl h₁.ne'))).const_mul
      ((2:ℝ)^(-q))
  refine ⟨h.differentiableAt,?_⟩
  rw [show deriv (plus q) z = _ from h.deriv]
  have hlt := Real.rpow_lt_rpow_of_neg h₁ h₂ (show q-1 < 0 by linarith [hq.2])
  exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith [mul_lt_mul_of_pos_left hlt hq.1])

theorem right_slope (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo 1 (b q)) :
    DifferentiableAt ℝ (L q) r ∧ deriv (L q) r < 0 := by
  have hq' : q < 1 := by linarith [hq.2]
  have hpos := L_pos hq.1 hq' ⟨zero_lt_one.trans hr.1,hr.2⟩
  have hlt := L_decr hq.1 hq' (left_mem_Icc.mpr (b_gt hq').le) (Ioo_subset_Icc_self hr) hr.1
  rw [L_one hq] at hlt
  obtain ⟨hd,hn⟩ := plus_diff hq ⟨hpos,hlt⟩
  have he : HasDerivAt (L q) (deriv (plus q) (L q r))⁻¹ r := by
    apply HasDerivAt.of_local_left_inverse (L_cont hq.1 hq').continuousAt hd.hasDerivAt hn.ne
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with u hu
    exact (upper hq.1 hq' (Ioo_subset_Icc_self hu)).2.1
  rw [he.deriv]
  exact ⟨he.differentiableAt,inv_lt_zero.mpr hn⟩

/-- Both derivatives diverge in absolute value at the common endpoint. -/
theorem endpoint_slopes (hq : q ∈ Ioo (0:ℝ) (1/2)) (M : ℝ) :
    ∃ a ∈ Ico (0:ℝ) 1, ∀ z ∈ Ioo a 1, M < Dminus q z ∧ M < -Dplus q z := by
  have hq' : q < 1 := by linarith [hq.2]
  have hc : 0 < (2:ℝ)^(-q)*q := mul_pos (by positivity) hq.1
  have ht : Tendsto (fun z : ℝ => (1-z)^(1-q)) (𝓝[<] 1) (𝓝[>] 0) := by
    have hh := (Real.continuous_rpow_const (sub_nonneg.mpr hq'.le)).comp
      (continuous_const.sub continuous_id : Continuous (fun z : ℝ => 1-z))
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [Function.comp_apply,sub_self,Real.zero_rpow (sub_pos.mpr hq').ne'] using
        (hh.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact Real.rpow_pos_of_pos (sub_pos.mpr (show z < 1 from hz)) _
  have he := (tendsto_inv_nhdsGT_zero.comp ht).eventually
    (eventually_gt_atTop (M/((2:ℝ)^(-q)*q)+1))
  obtain ⟨a,ha,h⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset zero_lt_one).mp he
  refine ⟨a,ha,?_⟩
  intro z hz
  have hp := ha.1.trans_lt hz.1
  have h₁ : 0 < 1+z := by linarith
  have h₂ : M/((2:ℝ)^(-q)*q)+1 < ((1-z)^(1-q))⁻¹ := h hz
  rw [← Real.rpow_neg (sub_nonneg.mpr hz.2.le),neg_sub] at h₂
  have h₃ : (1+z)^(q-1) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+z) (sub_nonpos.mpr hq'.le)
  have h₄ := Real.rpow_pos_of_pos h₁ (q-1)
  rw [Dminus,Dplus,← mul_neg]
  constructor
  · rw [mul_comm ((2:ℝ)^(-q)*q),← div_lt_iff₀ hc]
    linarith
  rw [mul_comm ((2:ℝ)^(-q)*q),← div_lt_iff₀ hc]
  linarith

theorem L_hasDerivAt_one (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (L q) 0 1 := by
  have hq' : q < 1 := by linarith [hq.2]
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a,ha,h⟩ := endpoint_slopes hq (1/ε)
  have ht : Tendsto (L q) (𝓝 1) (𝓝 1) := by
    simpa only [L_one hq] using (L_cont hq.1 hq').tendsto 1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds zero_lt_one (b_gt hq')),mem_nhdsWithin_of_mem_nhds
    (ht.eventually (lt_mem_nhds ha.2))] with t hn hx hz
  have hn' : t ≠ 1 := hn
  have hz' : a < L q t := hz
  have hp := ha.1.trans_lt hz'
  have hu : L q t < 1 := by
    rcases hn'.lt_or_gt with h|h
    · exact (L_inside hq ⟨hx.1,h⟩).2
    have hlt := L_decr hq.1 hq' (left_mem_Icc.mpr (b_gt hq').le) ⟨h.le,hx.2.le⟩ h
    rwa [L_one hq] at hlt
  have hi (z : ℝ) (hz : z ∈ Ioo (L q t) 1) : z ∈ Ioo (-1:ℝ) 1 :=
    ⟨neg_one_lt_zero.trans (hp.trans hz.1),hz.2⟩
  have he : 1/ε < |(1-t)/(1-L q t)| := by
    rcases hn'.lt_or_gt with h'|h'
    · obtain ⟨z,hz,hd⟩ := exists_hasDerivAt_eq_slope (minus q) (Dminus q) hu
        (minus_cont hq.1).continuousOn (fun z hz => Dminus_deriv q (hi z hz))
      rw [minus_one hq.1,(lower hq.1 ⟨hx.1.le,h'.le⟩).2.1] at hd
      rw [← hd]
      exact (h z ⟨hz'.trans hz.1,hz.2⟩).1.trans_le (le_abs_self _)
    obtain ⟨z,hz,hd⟩ := exists_hasDerivAt_eq_slope (plus q) (Dplus q) hu
      (plus_cont hq.1).continuousOn (fun z hz => Dplus_deriv q (hi z hz))
    rw [plus_one hq.1,(upper hq.1 hq' ⟨h'.le,hx.2.le⟩).2.1] at hd
    rw [← hd]
    exact (h z ⟨hz'.trans hz.1,hz.2⟩).2.trans_le (neg_le_abs _)
  rw [abs_div,abs_sub_comm 1 t,abs_sub_comm 1 (L q t),
    div_lt_div_iff₀ hε (abs_pos.mpr (sub_ne_zero.mpr hu.ne))] at he
  rw [Real.dist_eq,sub_zero,slope_def_field,L_one hq,abs_div,
    div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn'))]
  linarith only [he]

theorem plus_strict (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictConcaveOn ℝ (Icc 0 1) (plus q) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro u hu v hv huv a c ha hc hac
  have hp := Real.strictConcaveOn_rpow hq.1 (by linarith [hq.2])
  have h₁ := hp.2 (show 1+u ∈ Ici (0:ℝ) from by rw [mem_Ici]; linarith [hu.1])
    (show 1+v ∈ Ici (0:ℝ) from by rw [mem_Ici]; linarith [hv.1]) (by simpa using huv) ha hc hac
  have h₂ := hp.2 (show 1-u ∈ Ici (0:ℝ) from sub_nonneg.mpr hu.2)
    (show 1-v ∈ Ici (0:ℝ) from sub_nonneg.mpr hv.2) (by simpa using huv) ha hc hac
  simp only [smul_eq_mul] at h₁ h₂ ⊢
  rw [show a*(1+u)+c*(1+v) = 1+(a*u+c*v) by linarith] at h₁
  rw [show a*(1-u)+c*(1-v) = 1-(a*u+c*v) by linarith] at h₂
  unfold plus
  linarith only [mul_lt_mul_of_pos_left (add_lt_add h₁ h₂)
    (by positivity : 0 < (2:ℝ)^(-q))]

theorem right_strict (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictConcaveOn ℝ (Icc 1 (b q)) (L q) := by
  have hq' : q < 1 := by linarith [hq.2]
  refine ⟨convex_Icc _ _, ?_⟩
  intro u hu v hv huv a c ha hc hac
  have ht := convex_Icc (𝕜 := ℝ) _ _ hu hv ha.le hc.le hac
  have hw := convex_Icc (𝕜 := ℝ) _ _ (L_bounds hq.1 hq' u) (L_bounds hq.1 hq' v) ha.le hc.le hac
  rw [← (plus_decr hq.1 hq').lt_iff_gt (upper hq.1 hq' ht).1 hw,(upper hq.1 hq' ht).2.1]
  have hne : L q u ≠ L q v := fun he => huv ((L_decr hq.1 hq').injOn hu hv he)
  have hh := (plus_strict hq).2 (L_bounds hq.1 hq' u) (L_bounds hq.1 hq' v) hne ha hc hac
  rwa [(upper hq.1 hq' hu).2.1,(upper hq.1 hq' hv).2.1] at hh

theorem L_diff (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo 0 (b q)) :
    DifferentiableAt ℝ (L q) r := by
  rcases lt_trichotomy r 1 with h|h|h
  · exact (inverse_slope hq ⟨hr.1,h⟩).1
  · subst r; exact (L_hasDerivAt_one hq).differentiableAt
  · exact (right_slope hq ⟨h,hr.2⟩).1

theorem w_positive (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo 0 1) :
    0 < w q r := div_pos (mul_pos hr.1 (inverse_slope hq hr).2.1) (L_pos_unit hq hr)

theorem w_one (hq : q ∈ Ioo (0:ℝ) (1/2)) : w q 1 = 0 := by
  simp only [w,(L_hasDerivAt_one hq).deriv,mul_zero,zero_div]

theorem w_decreasing (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictAntiOn (w q) (Ico 1 (b q)) := by
  have hq' : q < 1 := by linarith [hq.2]
  have hd := (right_strict hq).concaveOn.subset Ico_subset_Icc_self (convex_Ico _ _)
  have ha := hd.antitoneOn_deriv fun x hx => L_diff hq ⟨zero_lt_one.trans_le hx.1,hx.2⟩
  intro u hu v hv huv
  have hdn := (right_slope hq ⟨hu.1.trans_lt huv,hv.2⟩).2
  have hp := zero_lt_one.trans_le hu.1
  have h₁ := L_pos hq.1 hq' ⟨hp,hu.2⟩
  have h₂ := L_pos hq.1 hq' ⟨hp.trans huv,hv.2⟩
  have hl := L_decr hq.1 hq' (Ico_subset_Icc_self hu) (Ico_subset_Icc_self hv) huv
  unfold w
  rw [mul_div_right_comm, mul_div_right_comm u]
  exact (mul_lt_mul_of_neg_right (div_lt_div₀ huv hl.le (hp.trans huv).le h₂) hdn).trans_le
    (mul_le_mul_of_nonneg_left (ha hu hv huv.le) (div_pos hp h₁).le)

theorem logM (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo 0 (b q)) :
    HasDerivAt (fun t => log (M q t)) ((w q r-1)/r) r := by
  have hp := L_pos hq.1 (by linarith [hq.2]) hr
  have h := ((L_diff hq hr).hasDerivAt.log hp.ne').sub ((hasDerivAt_id' r).log hr.1.ne')
  have he : (fun t => log (M q t)) =ᶠ[𝓝 r] fun t => log (L q t)-log t := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    rw [M,if_neg ht.1.ne',Real.log_div (L_pos hq.1 (by linarith [hq.2]) ht).ne' ht.1.ne']
  apply (h.congr_of_eventuallyEq he).congr_deriv
  have hr' := hr.1
  unfold w
  field_simp

theorem log_dilation (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo 0 (b q))
    (hs : r*s ∈ Ioo 0 (b q)) :
    HasDerivAt (fun t => log (M q (t*s)/M q t)) ((w q (r*s)-w q r)/r) r := by
  have h := ((logM hq hs).comp r ((hasDerivAt_id' r).mul_const s)).sub (logM hq hr)
  have hm {x : ℝ} (hx : x ∈ Ioo 0 (b q)) := M_pos hq.1 (by linarith [hq.2]) hx
  have he : (fun t => log (M q (t*s)/M q t)) =ᶠ[𝓝 r] fun t => log (M q (t*s))-log (M q t) := by
    have ht : Tendsto (fun t => t*s) (𝓝 r) (𝓝 (r*s)) := (continuous_id.mul continuous_const).continuousAt
    filter_upwards [Ioo_mem_nhds hr.1 hr.2,ht.eventually (Ioo_mem_nhds hs.1 hs.2)] with t hu hv
    exact Real.log_div (hm hv).ne' (hm hu).ne'
  apply (h.congr_of_eventuallyEq he).congr_deriv
  have hr' := hr.1
  have hs' := pos_of_mul_pos_right hs.1 hr'.le
  field_simp
  ring

/-- The positive derivative formula holds on the entire half-closed
interval. At its left endpoint the comparison uses w(1)=0. -/
theorem log_dilation_sign (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : s ∈ Ioo (0:ℝ) 1)
    {u : ℝ} (hu' : u ∈ Ico 1 (b q)) :
    HasDerivAt (fun t => log (M q (t*s)/M q t)) ((w q (u*s)-w q u)/u) u ∧
      0 < (w q (u*s)-w q u)/u := by
  have ha (u) (hu : u ∈ Ico 1 (b q)) : u ∈ Ioo 0 (b q) :=
    ⟨zero_lt_one.trans_le hu.1,hu.2⟩
  have hb (u) (hu : u ∈ Ico 1 (b q)) : u*s ∈ Ioo 0 (b q) :=
    ⟨mul_pos (ha u hu).1 hs.1,(mul_lt_of_lt_one_right (ha u hu).1 hs.2).trans hu.2⟩
  refine ⟨log_dilation hq (ha u hu') (hb u hu'),?_⟩
  apply div_pos _ (ha u hu').1
  rw [sub_pos]
  rcases lt_or_ge (u*s) 1 with h|h
  · have h1 : 1 ∈ Ico (1:ℝ) (b q) := ⟨le_rfl,b_gt (by linarith [hq.2])⟩
    have hn := (w_decreasing hq).antitoneOn h1 hu' hu'.1
    rw [w_one hq] at hn
    exact hn.trans_lt (w_positive hq ⟨(hb u hu').1,h⟩)
  · exact w_decreasing hq ⟨h,(hb u hu').2⟩ hu' (mul_lt_of_lt_one_right (ha u hu').1 hs.2)

theorem log_dilation_incr (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : s ∈ Ioo (0:ℝ) 1) :
    StrictMonoOn (fun t => log (M q (t*s)/M q t)) (Ico 1 (b q)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (fun _ hu => (log_dilation_sign hq hs hu).1.continuousAt.continuousWithinAt)
  intro u hu
  obtain ⟨hd,hpos⟩ := log_dilation_sign hq hs (interior_subset hu)
  rw [hd.deriv]
  exact hpos

theorem dilate_M (hq : 0 < q) (hq' : q < 1/2)
    (hx : 1 ≤ x) (hxy : x < y) (hy : y < b q) (hs : s ∈ Ioo (0:ℝ) 1) :
    M q (x*s) * M q y < M q (y*s) * M q x := by
  have hm (u) (hu : u ∈ Ico 1 (b q)) : 0 < M q u ∧ 0 < M q (u*s) := by
    have hp := zero_lt_one.trans_le hu.1
    exact ⟨M_pos hq (by linarith) ⟨hp,hu.2⟩,M_pos hq (by linarith)
      ⟨mul_pos hp hs.1,(mul_lt_of_lt_one_right hp hs.2).trans hu.2⟩⟩
  have hx' : x ∈ Ico 1 (b q) := ⟨hx,hxy.trans hy⟩
  have hy' : y ∈ Ico 1 (b q) := ⟨hx.trans hxy.le,hy⟩
  obtain ⟨ha,hb⟩ := hm x hx'
  obtain ⟨hc,hd⟩ := hm y hy'
  exact (div_lt_div_iff₀ ha hc).mp ((Real.log_lt_log_iff (div_pos hb ha) (div_pos hd hc)).mp
    (log_dilation_incr ⟨hq,hq'⟩ hs hx' hy' hxy))

/-- Replacing s by its reciprocal reverses the logarithmic derivative (1265). -/
theorem log_reciprocal_sign (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : s ∈ Ioo (0:ℝ) 1)
    (hr : r ∈ Ico 1 (b q*s)) :
    HasDerivAt (fun t => log (M q (t/s)/M q t)) ((w q (r/s)-w q r)/r) r ∧
    (w q (r/s)-w q r)/r < 0 := by
  have hpos := zero_lt_one.trans_le hr.1
  have hl : r < r/s := (lt_div_iff₀ hs.1).mpr (mul_lt_of_lt_one_right hpos hs.2)
  have hu := (div_lt_iff₀ hs.1).mpr hr.2
  have ha : r ∈ Ico 1 (b q) := ⟨hr.1,hl.trans hu⟩
  have hb : r/s ∈ Ico 1 (b q) := ⟨hr.1.trans hl.le,hu⟩
  refine ⟨?_,div_neg_of_neg_of_pos (sub_neg.mpr (w_decreasing hq ha hb hl)) hpos⟩
  simp only [div_eq_mul_inv _ s]
  exact log_dilation hq ⟨hpos,ha.2⟩ (by rw [← div_eq_mul_inv]; exact ⟨hpos.trans hl,hu⟩)

theorem log_reciprocal_decr (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : s ∈ Ioo (0:ℝ) 1) :
    StrictAntiOn (fun t => log (M q (t/s)/M q t)) (Ico 1 (b q*s)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
    (fun _ ht => (log_reciprocal_sign hq hs ht).1.continuousAt.continuousWithinAt)
  intro t ht
  obtain ⟨he,hn⟩ := log_reciprocal_sign hq hs (interior_subset ht)
  rw [he.deriv]
  exact hn

theorem dilate_N_before (hq : 0 < q) (hq' : q < 1/2)
    (hx : 1 ≤ x) (hxy : x < y) (ht : y/s < b q) (hs : s ∈ Ioo (0:ℝ) 1) :
    N q (y/s) * M q x < N q (x/s) * M q y := by
  have hq₁ : q < 1 := by linarith
  have hx₀ := zero_lt_one.trans_le hx
  have hy₀ := hx₀.trans hxy
  have hy := (le_div_self hy₀.le hs.1 hs.2.le).trans_lt ht
  have hxs := hx.trans (le_div_self hx₀.le hs.1 hs.2.le)
  have hst := div_lt_div_of_pos_right hxy hs.1
  have ht₁ : x/s ∈ Ico 1 (b q) := ⟨hxs,hst.trans ht⟩
  have ht₂ : y/s ∈ Ico 1 (b q) := ⟨hxs.trans hst.le, ht⟩
  have h₁ := M_pos hq hq₁ ⟨div_pos hx₀ hs.1,ht₁.2⟩
  have h₂ := M_pos hq hq₁ ⟨div_pos hy₀ hs.1,ht⟩
  have h₃ := M_pos hq hq₁ ⟨hx₀,hxy.trans hy⟩
  have h₄ := M_pos hq hq₁ ⟨hy₀,hy⟩
  have hvs := (div_lt_iff₀ hs.1).mp ht
  have hlog := log_reciprocal_decr ⟨hq,hq'⟩ hs ⟨hx,hxy.trans hvs⟩ ⟨hx.trans hxy.le,hvs⟩ hxy
  have hm := (Real.log_lt_log_iff (div_pos h₂ h₄) (div_pos h₁ h₃)).mp hlog
  apply (div_lt_div_iff₀ h₄ h₃).mp
  calc
    _ = N q (y/s) / M q (y/s) * (M q (y/s) / M q y) := by field_simp
    _ < N q (x/s) / M q (x/s) * (M q (x/s) / M q x) :=
      (mul_lt_mul_of_pos_right (NM_decr hq hq' ht₁ ht₂ hst) (div_pos h₂ h₄)).trans
        (mul_lt_mul_of_pos_left hm (div_pos (N_pos hq hq₁ ht₁) h₁))
    _ = _ := by field_simp
theorem dilate_N (hq : 0 < q) (hq' : q < 1/2)
    (hx : 1 ≤ x) (hxy : x < y) (hy : y < b q) (hs : s ∈ Ioo (0:ℝ) 1) :
    N q (y/s) * M q x ≤ N q (x/s) * M q y := by
  have hq₁ : q < 1 := by linarith
  have hx₀ := zero_lt_one.trans_le hx
  have hy₀ := hx₀.trans hxy
  have hmy := M_pos hq hq₁ ⟨hy₀,hy⟩
  rcases le_or_gt (b q) (y/s) with ht|ht
  · rw [(vanish hq hq₁ ht).2, zero_mul]
    exact mul_nonneg (N_bounds hq hq₁ _).1 hmy.le
  exact (dilate_N_before hq hq' hx hxy ht hs).le

theorem U_compare (hq : 0 < q) (hq' : q < 1/2)
    (hx : 1 ≤ x) (hxy : x < y) (hy : y < b q) :
    U q y * M q x ≤ U q x * M q y := by
  unfold U
  rw [← integral_mul_const, ← integral_mul_const]
  apply integral_mono_ae ((u_integrable hq hq' y).integrable.mul_const _)
    ((u_integrable hq hq' x).integrable.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  simp only [uTerm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (dilate_N hq hq' hx hxy hy (pow_unit hq hz))
    (weight_pos hq' q hz).le

theorem V_compare (hq : 0 < q) (hq' : q < 1/2)
    (hx : 1 ≤ x) (hxy : x < y) (hy : y < b q) :
    V q x * M q y < V q y * M q x := by
  have hx₀ := zero_lt_one.trans_le hx
  have hi := (v_integrable hq hq' hx₀).integrable.mul_const (M q y)
  have hj := (v_integrable hq hq' (hx₀.trans hxy)).integrable.mul_const (M q x)
  have hlt (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) :
      0 < vTerm q y z * M q x - vTerm q x z * M q y := by
    rw [sub_pos,vTerm,vTerm,mul_assoc (_ * weight _ _ _),mul_assoc (_ * weight _ _ _)]
    exact mul_lt_mul_of_pos_left (dilate_M hq hq' hx hxy hy (pow_unit hq hz))
      (mul_pos (by positivity) (weight_pos hq' _ hz))
  rw [← sub_pos,V,V, ← integral_mul_const, ← integral_mul_const, ← integral_sub hj hi]
  exact integral_positive (hj.sub hi) (fun z hz => (hlt z hz).le) zero_lt_one
    (Subset.refl _) hlt

/-- Lemma 5.3 for the actual Beta(1,1-2q) averages. -/
theorem ratio (hq : 0 < q) (hq' : q < 1/2) :
    StrictAntiOn (fun r => U q r / V q r) (Ico 1 (b q)) := by
  intro u hu v hv huv
  have hu₀ := zero_lt_one.trans_le hu.1
  have hv₀ := zero_lt_one.trans_le hv.1
  have hmx := M_pos hq (by linarith) ⟨hu₀,hu.2⟩
  have hU := U_compare hq hq' hu.1 huv hv.2
  have hV := V_compare hq hq' hu.1 huv hv.2
  apply (div_lt_div_iff₀ (V_pos hq hq' hv₀) (V_pos hq hq' hu₀)).mpr
  apply lt_of_mul_lt_mul_right _ hmx.le
  linarith only [mul_le_mul_of_nonneg_right hU (V_pos hq hq' hu₀).le,
    mul_lt_mul_of_pos_right hV (U_pos hq hq' hu)]
end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.ratio
#print axioms Lp.Overlap.Manuscript.L_hasDerivAt_one
#print axioms Lp.Overlap.Manuscript.right_strict
