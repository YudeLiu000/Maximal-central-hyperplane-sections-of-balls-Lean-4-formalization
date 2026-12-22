import R93OddInverse
import Restore5Join
import PhiAnalytic
import OverlapPrimitive

/-! Analytic extension of the scale M and the ordinary derivative
identities for the two zero-extended inverse branches, lines 1372–1378, 1419–1421. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace Lp.Overlap.Manuscript
open LocalPhi
variable {q r t : ℝ}

theorem M_extension (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ F : ℝ → ℝ, AnalyticOnNhd ℝ F (Ico 0 1) ∧ EqOn F (M q) (Ici 0) ∧
      ∀ᶠ v in 𝓝 (0:ℝ), F (-v) = F v := by
  obtain ⟨B,hB,h₀,hfact⟩ := L_odd_factor hq
  let f := fun v : ℝ => B (v^2)
  have hf : AnalyticAt ℝ f 0 := by
    let S := fun t : ℝ => t^2
    have h₂ : AnalyticAt ℝ B (S 0) := by simpa [S] using hB
    have hs : AnalyticAt ℝ S 0 := by unfold S; fun_prop
    exact h₂.comp hs
  let F := fun x => if 0 ≤ x then M q x else f x
  have heq : F =ᶠ[𝓝 0] f := by
    filter_upwards [hfact] with x hx
    unfold F
    split
    case isFalse => rfl
    case isTrue h =>
      rcases h.eq_or_lt with h|h
      · subst x; simp [M,f,h₀]
      rw [M,if_neg h.ne',hx h.le,mul_div_cancel_left₀ _ h.ne']
  have he' : EqOn F (M q) (Ici 0) := fun _ hx => if_pos hx
  refine ⟨F,?_,he',?_⟩
  · intro x hx
    rcases hx.1.eq_or_lt with h|h
    · subst x
      exact hf.congr heq.symm
    apply ((L_analytic hq ⟨h,hx.2⟩).div analyticAt_id h.ne').congr
    filter_upwards [lt_mem_nhds h] with y hy
    have hp : 0 < y := hy
    rw [he' hp.le,M,if_neg hp.ne']
    rfl
  · have hn : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.neg.tendsto (0:ℝ))
    filter_upwards [heq,hn.eventually heq] with v hv hw
    rw [show F (-v) = f (-v) from hw,hv]
    simp [f]

theorem L_extended_diff (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) (hne : t ≠ b q) :
    DifferentiableAt ℝ (L q) t := by
  rcases hne.lt_or_gt with h|h
  · exact L_diff hq ⟨ht,h⟩
  apply (differentiableAt_const (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds h] with x hx
  exact (vanish hq.1 (by linarith [hq.2]) (show b q < x from hx).le).1

private theorem N_on_branch {f g : ℝ → ℝ} {a c : ℝ}
    (hl : DifferentiableAt ℝ (L q) t)
    (hf : HasDerivAt f a (L q t)) (hg : HasDerivAt g c (L q t))
    (he : (fun s : ℝ => s) =ᶠ[𝓝 t] f ∘ L q)
    (hn : N q =ᶠ[𝓝 t] g ∘ L q)
    (hi : c = q*f (L q t)-L q t*a) :
    HasDerivAt (N q) (q*t*deriv (L q) t - L q t) t := by
  have hm := ((hf.comp t hl.hasDerivAt).congr_of_eventuallyEq he).unique (hasDerivAt_id' t)
  have he' : t = f (L q t) := he.self_of_nhds
  apply ((hg.comp t hl.hasDerivAt).congr_of_eventuallyEq hn).congr_deriv
  rw [hi,← he']
  linarith only [congrArg (fun x => L q t*x) hm]

/-- At the join the singular terms cancel in A₊+A₋. -/
theorem N_at_one (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (N q) (-1) 1 := by
  have hq' : q < 1 := by linarith [hq.2]
  have he : N q =ᶠ[𝓝 1] fun x => 2*(2:ℝ)^(-q)*(1+L q x)^q-x := by
    filter_upwards [Ioo_mem_nhds zero_lt_one (b_gt hq')] with x hx
    rw [eq_sub_iff_add_eq]
    rcases le_total x 1 with h|h
    · obtain ⟨_,hf,hg⟩ := lower hq.1 (show x ∈ Icc (0:ℝ) 1 from ⟨hx.1.le,h⟩)
      rw [hg]
      unfold minus diff at hf
      unfold plus
      linarith only [hf]
    obtain ⟨_,hf,hg⟩ := upper hq.1 hq' (show x ∈ Icc (1:ℝ) (b q) from ⟨h,hx.2.le⟩)
    rw [hg]
    unfold plus at hf
    unfold minus diff
    linarith only [hf]
  have hp : 1+L q 1 ≠ 0 := by rw [L_one hq]; norm_num
  have hd := ((L_hasDerivAt_one hq).const_add 1).rpow_const (p := q) (Or.inl hp)
  apply (((hd.const_mul (2*(2:ℝ)^(-q))).sub (hasDerivAt_id' 1)).congr_of_eventuallyEq he).congr_deriv
  ring

theorem N_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) (hne : t ≠ b q) :
    HasDerivAt (N q) (q*t*deriv (L q) t - L q t) t := by
  have hq' : q < 1 := by linarith [hq.2]
  have hd := L_extended_diff hq ht hne
  rcases hne.lt_or_gt with h|h
  · rcases lt_trichotomy t 1 with h'|rfl|h'
    · have hz := L_inside hq (show t ∈ Ioo (0:ℝ) 1 from ⟨ht,h'⟩)
      have hz' : L q t ∈ Ioo (-1:ℝ) 1 := ⟨neg_one_lt_zero.trans hz.1,hz.2⟩
      refine N_on_branch hd (Dminus_deriv q hz') (Dplus_deriv q hz') ?_ ?_
        (Dplus_identity q hz).1
      · filter_upwards [Ioo_mem_nhds ht h'] with x hx
        exact (lower hq.1 (Ioo_subset_Icc_self hx)).2.1.symm
      filter_upwards [Ioo_mem_nhds ht h'] with x hx
      exact (lower hq.1 (Ioo_subset_Icc_self hx)).2.2
    · rw [(L_hasDerivAt_one hq).deriv,L_one hq,mul_zero,zero_sub]
      exact N_at_one hq
    have h₁ := L_decr hq.1 hq' (left_mem_Icc.mpr (b_gt hq').le) ⟨h'.le,h.le⟩ h'
    rw [L_one hq] at h₁
    have hz : L q t ∈ Ioo (0:ℝ) 1 := ⟨L_pos hq.1 hq' ⟨ht,h⟩,h₁⟩
    have hz' : L q t ∈ Ioo (-1:ℝ) 1 := ⟨neg_one_lt_zero.trans hz.1,hz.2⟩
    refine N_on_branch hd (Dplus_deriv q hz') (Dminus_deriv q hz') ?_ ?_
      (Dplus_identity q hz).2
    · filter_upwards [Ioo_mem_nhds h' h] with x hx
      exact (upper hq.1 hq' (Ioo_subset_Icc_self hx)).2.1.symm
    filter_upwards [Ioo_mem_nhds h' h] with x hx
    exact (upper hq.1 hq' (Ioo_subset_Icc_self hx)).2.2
  have he : L q =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact (vanish hq.1 hq' (show b q < x from hx).le).1
  have hn : N q =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact (vanish hq.1 hq' (show b q < x from hx).le).2
  rw [he.deriv_eq,(hasDerivAt_const t (0:ℝ)).deriv,he.self_of_nhds,mul_zero,sub_zero]
  exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hn

/-- Off the finite exceptional set {0,1,b}, the two branches extended
by zero are continuously differentiable, including on the zero tail. -/
def regularSet (q : ℝ) : Set ℝ := Ioi 0 ∩ (({1} : Set ℝ)ᶜ ∩ ({b q} : Set ℝ)ᶜ)

theorem regular_open (q : ℝ) : IsOpen (regularSet q) :=
  isOpen_Ioi.inter (isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl)

private theorem right_Dplus (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : t ∈ Ioo 1 (b q)) :
    L q t ∈ Ioo (0:ℝ) 1 ∧ Dplus q (L q t) ≠ 0 ∧
      deriv (L q) t = (Dplus q (L q t))⁻¹ := by
  have hq' : q < 1 := by linarith [hq.2]
  have hlt := L_decr hq.1 hq' (left_mem_Icc.mpr (b_gt hq').le) (Ioo_subset_Icc_self ht) ht.1
  rw [L_one hq] at hlt
  have hz : L q t ∈ Ioo (0:ℝ) 1 :=
    ⟨L_pos hq.1 hq' ⟨zero_lt_one.trans ht.1,ht.2⟩,hlt⟩
  have hd := Dplus_deriv q (show L q t ∈ Ioo (-1:ℝ) 1 from ⟨neg_one_lt_zero.trans hz.1,hz.2⟩)
  have hn : Dplus q (L q t) ≠ 0 := hd.deriv ▸ (plus_diff hq hz).2.ne
  refine ⟨hz,hn,HasDerivAt.deriv ?_⟩
  apply HasDerivAt.of_local_left_inverse (L_cont hq.1 hq').continuousAt hd hn
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact (upper hq.1 hq' (Ioo_subset_Icc_self hu)).2.1

theorem L_deriv_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : t ∈ regularSet q) :
    ContinuousAt (deriv (L q)) t := by
  have hq' : q < 1 := by linarith [hq.2]
  obtain ⟨hp,hu,hb⟩ : 0 < t ∧ t ≠ 1 ∧ t ≠ b q := ht
  rcases hu.lt_or_gt with h|h
  · exact (inverse_deriv2 hq ⟨hp,h⟩).continuousAt
  rcases hb.lt_or_gt with h'|h'
  · obtain ⟨hz,hn,_⟩ := right_Dplus hq (show t ∈ Ioo 1 (b q) from ⟨h,h'⟩)
    have ha : 0 < 1+L q t := by linarith [hz.1]
    have hb' : 0 < 1-L q t := sub_pos.mpr hz.2
    have hd : ContinuousAt (Dplus q) (L q t) := by
      unfold Dplus
      fun_prop (disch := first | exact ha.ne' | exact hb'.ne')
    apply ((hd.comp (L_cont hq.1 hq').continuousAt).inv₀ hn).congr
    filter_upwards [Ioo_mem_nhds h h'] with u hu'
    exact (right_Dplus hq hu').2.2.symm
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [Ioi_mem_nhds h'] with u hu'
  have he : L q =ᶠ[𝓝 u] fun _ => (0:ℝ) := by
    filter_upwards [Ioi_mem_nhds (show b q < u from hu')] with x hx
    exact (vanish hq.1 hq' (show b q < x from hx).le).1
  rw [he.deriv_eq,(hasDerivAt_const u (0:ℝ)).deriv]

theorem branches_C1 (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ContDiffOn ℝ 1 (N q) (regularSet q) ∧ ContDiffOn ℝ 1 (L q) (regularSet q) := by
  have hc := L_cont hq.1 (show q < 1 by linarith [hq.2])
  have c1 {f : ℝ → ℝ} (hd : ∀ t ∈ regularSet q, DifferentiableAt ℝ f t)
      (h : ∀ t ∈ regularSet q, ContinuousAt (deriv f) t) :
      ContDiffOn ℝ 1 f (regularSet q) := by
    rw [show (1 : WithTop ENat) = 0+1 by simp,
      contDiffOn_succ_iff_deriv_of_isOpen (regular_open q),contDiffOn_zero]
    exact ⟨fun _ ht => (hd _ ht).differentiableWithinAt,by simp,
      fun _ ht => (h _ ht).continuousWithinAt⟩
  refine ⟨c1 (fun _ ht => (N_deriv hq ht.1 ht.2.2).differentiableAt) ?_,
    c1 (fun _ ht => L_extended_diff hq ht.1 ht.2.2) (fun _ ht => L_deriv_cont hq ht)⟩
  intro t ht
  have hh : ContinuousAt (fun u => q*u*deriv (L q) u - L q u) t :=
    ((continuousAt_const.mul continuousAt_id).mul (L_deriv_cont hq ht)).sub hc.continuousAt
  apply hh.congr
  filter_upwards [(regular_open q).mem_nhds ht] with x hx
  exact (N_deriv hq hx.1 hx.2.2).deriv.symm
theorem N_deriv_ae (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      -deriv (N q) t = L q t-q*t*deriv (L q) t := by
  have h₀ : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ b q := by
    change {b q}ᶜ ∈ ae (volume : Measure ℝ)
    exact compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae h₀] with t ht hn
  rw [(N_deriv hq ht hn).deriv,neg_sub]

theorem N_deriv_neg (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : t ∈ Ioo 0 (b q)) :
    deriv (N q) t < 0 := by
  rw [(N_deriv hq ht.1 ht.2.ne).deriv,sub_neg,mul_assoc]
  have hp := L_pos hq.1 (by linarith [hq.2]) ht
  have hq' : q < 1 := by linarith [hq.2]
  rcases lt_trichotomy t 1 with h|h|h
  · exact (mul_lt_mul_of_pos_left (inverse_slope hq ⟨ht.1,h⟩).2.2 hq.1).trans
      (mul_lt_of_lt_one_left hp hq')
  · subst t
    rwa [(L_hasDerivAt_one hq).deriv,mul_zero,mul_zero]
  · exact (mul_neg_of_pos_of_neg hq.1 (mul_neg_of_pos_of_neg ht.1
      (right_slope hq ⟨h,ht.2⟩).2)).trans hp

theorem N_decr (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictAntiOn (N q) (Icc 0 (b q)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (N_cont hq.1 (by linarith [hq.2])).continuousOn
  rw [interior_Icc]
  exact fun _ ht => N_deriv_neg hq ht

end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.M_extension
#print axioms Lp.Overlap.Manuscript.N_deriv_ae
