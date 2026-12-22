import LocalShape
import ExactArea
import Exact3Physical
import ArcEstimates
import Dimension
noncomputable section
open Set Real Filter Topology MeasureTheory
namespace Lp.TwoClasses
variable {n k : ℕ} {p s : ℝ} {S : Finset (Fin n)} {i j : Fin n}

theorem average_right (hp : 2 < p) (hin : RadialInput n p) {x : E n}
    (hx : ‖x‖ = 1) (hx' : ∀ k, 0 ≤ x k) (hij : i ≠ j)
    (hlt : x j < x i) (hs : Split p x (x j) (rest i j)) (hj : 0 < x j) :
    0 < derivWithin (fun t => A p (balance x i j t)) (Ici 0) 0 := by
  obtain ⟨K,μ,C,h⟩ := hin x hx hx' i j hij hlt hs
  have h₀ : (0:ℝ) ∈ Ico 0 (halfGap x i j) := ⟨le_rfl,halfGap_pos hj.le hlt⟩
  have hβ : 0 < (x j)^2 + 0 := by positivity
  have hd := h.derivative 0 h₀ hβ
  have hpos := (coordinate_balancing hin hp hx hx' hij hlt hs).2 hj
  rw [hd.deriv] at hpos
  unfold A
  rw [(hd.div_const (volume (ballP (n-1) p)).toReal).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ici 0)]
  exact div_pos hpos (ballVolume_pos _ (by linarith))

end Lp.TwoClasses

namespace Lp
variable {n : ℕ} {p M : ℝ} {a b : E n} {i j : Fin n}

theorem average_normalized (hp : 2 < p) {x : E n} (hx : ‖x‖ = 1)
    (hx' : ∀ k, 0 ≤ x k) {i j : Fin n} (hij : i ≠ j) (hlt : x j < x i)
    (hs : Split p x (x j) (rest i j)) :
    StrictMonoOn (fun t => TwoClasses.A p (balance x i j t)) (Icc 0 (halfGap x i j)) ∧
    (0 < x j → 0 < derivWithin (fun t => TwoClasses.A p (balance x i j t)) (Ici 0) 0) := by
  have hd := Space.exact_radial (n := n) hp
  refine ⟨?_,TwoClasses.average_right hp hd hx hx' hij hlt hs⟩
  intro s hs' t ht hst
  exact div_lt_div_of_pos_right ((coordinate_balancing hd hp hx hx' hij hlt hs).1 hs' ht hst)
    (ballVolume_pos _ (by linarith : 0 < p))

theorem local_equal (hp : 2 < p)
    (ha : a ∈ level n M)
    (hm : IsLocalMaxOn (TwoClasses.A p) (level n M) a)
    (ho : Orbit a b) (hb : ∀ k, 0 ≤ b k) (hd : Antitone fun k => b k)
    (he : Eligible b i j) : b i = b j := by
  have hij := he.1
  refine le_antisymm (le_of_not_gt ?_) (hd (by omega))
  intro hlt
  have hlev := ho.level ha
  have hg := halfGap_pos (hb j) hlt
  have hmono := (average_normalized hp hlev.1 hb (i := i) (j := j) (by omega)
    hlt (he.split hp hb hd hlt)).1
  obtain ⟨f,hf,heq,horb⟩ := ho.restore
  have ht : Tendsto (fun t => f (balance b i j t)) (𝓝[>] 0) (𝓝 a) := by
    have hct := (hf.comp (balance_continuous b i j)).continuousWithinAt
      (x := 0) (s := Ioi (0:ℝ))
    simpa only [Function.comp_apply,balance_zero b i j hb,heq] using hct.tendsto
  have hm' : ∀ᶠ x in 𝓝 a, x ∈ level n M → TwoClasses.A p x ≤ TwoClasses.A p a :=
    eventually_nhdsWithin_iff.mp hm
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), t < halfGap b i j :=
    (gt_mem_nhds hg : ∀ᶠ t in 𝓝 (0:ℝ), t < halfGap b i j).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,hmax,ht',ht₀⟩ := ((ht.eventually hm').and
    (hu.and eventually_mem_nhdsWithin)).exists
  have ht₀' : 0 < t := ht₀
  have hint : t ∈ Icc 0 (halfGap b i j) := ⟨ht₀'.le, ht'.le⟩
  have hi := hmono (left_mem_Icc.mpr hg.le) hint ht₀'
  simp only [balance_zero b i j hb] at hi
  have hs := hmax ((horb _).level (balance_level hlev hb hd he hint))
  unfold TwoClasses.A at hs
  rw [← (horb _).volume_eq p, ho.volume_eq p] at hs
  exact hi.not_ge hs

theorem levels_from_equal (hn : 3 ≤ n) (hpos : ∀ i, 0 ≤ a i)
    (hdec : Antitone (fun i => a i)) (hno : ∀ {i j}, Eligible a i j → a i = a j) :
    ∃ u v : ℝ, 0 ≤ v ∧ v ≤ u ∧ ∀ k : Fin n, a k = if k.val < 2 then u else v := by
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  let z : Fin n := ⟨2, by omega⟩
  have hx : x.val = 0 := rfl
  have hy : y.val = 1 := rfl
  have hz : z.val = 2 := rfl
  have ht : a x = a y := hno ⟨rfl, Or.inl rfl⟩
  have ht' (k : Fin n) (hk : k.val < 2) : a k = a x := by
    rcases (show k = x ∨ k = y by omega) with rfl|rfl
    · rfl
    · exact ht.symm
  let last : Fin n := ⟨n-1,by omega⟩
  have hend : last.val = n-1 := rfl
  have htail : a z = a last := by
    refine le_antisymm (le_of_not_gt ?_) (hdec (show z ≤ last by omega))
    intro hgap
    -- The first index below a₃ is the successor of the first strict drop.
    let S := Finset.univ.filter (fun k : Fin n => 2 ≤ k.val ∧ a k < a z)
    have hs : S.Nonempty :=
      ⟨last,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,hgap⟩⟩
    let j := S.min' hs
    have hj := (Finset.mem_filter.mp (S.min'_mem hs)).2
    change 2 ≤ j.val ∧ a j < a z at hj
    have hjz : z < j := lt_of_not_ge (fun e => hj.2.not_ge (hdec e))
    let i : Fin n := ⟨j.val-1,by omega⟩
    have hi : i.val = j.val-1 := rfl
    have hi₂ : 2 ≤ i.val := by omega
    have hplateau (k : Fin n) (hk : 2 ≤ k.val) (hki : k.val ≤ i.val) : a k = a z := by
      refine le_antisymm (hdec (show z ≤ k by omega)) (le_of_not_gt ?_)
      intro hlt
      have hmin : j ≤ k := S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,hlt⟩)
      omega
    have hit := hplateau i hi₂ le_rfl
    have hel : Eligible a i j :=
      ⟨by omega, Or.inr ⟨hi₂,fun b c hb hc => (ht' b hb).trans (ht' c hc).symm,
        fun b hb hc => (hplateau b hb hc).trans hit.symm⟩⟩
    exact hj.2.ne ((hno hel).symm.trans hit)
  refine ⟨a x, a z, hpos z, hdec (show x ≤ z by omega), ?_⟩
  intro k
  split
  · exact ht' k (by assumption)
  · exact le_antisymm (hdec (show z ≤ k by omega))
      (htail.trans_le (hdec (show k ≤ last by omega)))


theorem local_on_arc (hn : 3 ≤ n) (hp : 2 < p)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ha : a ∈ level n (arcM n s))
    (hm : IsLocalMaxOn (TwoClasses.A p) (level n (arcM n s)) a) :
    Orbit a (arc n s) := by
  obtain ⟨b,ho,hb,hd⟩ := sorted_copy a
  obtain ⟨u,v,hv,hvu,hc⟩ := levels_from_equal hn hb hd
    (fun he => local_equal hp ha hm ho hb hd he)
  have hlev := ho.level ha
  obtain ⟨t,ht,rfl⟩ := vector_on_arc hn hlev.1 hv hvu hc
  have heq := arcM_inj hn hs.1 ht.1 (level_unique hlev (arc_level hn ht))
  rw [heq]
  exact ho

/-- The global, local and signed permutation descriptions on a level
all coincide. Membership in the constrained set is explicit. -/
theorem shape_on_level_normalized (hn : 3 ≤ n) (hp : 2 < p)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ha : a ∈ level n (arcM n s)) :
    (IsLocalMaxOn (TwoClasses.A p) (level n (arcM n s)) a ↔ Orbit a (arc n s)) ∧
    (IsMaxOn (TwoClasses.A p) (level n (arcM n s)) a ↔ Orbit a (arc n s)) := by
  have toLocal (x : E n) (hx : IsMaxOn (TwoClasses.A p) (level n (arcM n s)) x) :
      IsLocalMaxOn (TwoClasses.A p) (level n (arcM n s)) x := by
    exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun y hy => hx hy)
  have hg (h0 : Orbit a (arc n s)) :
      IsMaxOn (TwoClasses.A p) (level n (arcM n s)) a := by
    obtain ⟨b,hb,hb'⟩ := (level_compact n (arcM n s)).exists_isMaxOn ⟨a,ha⟩
      (show ContinuousOn (TwoClasses.A p) (level n (arcM n s)) from
        ((Layers.LocalArea.sphere_continuous n hp).mono level_sphere).div_const _)
    have h1 := local_on_arc hn hp hs hb (toLocal b hb')
    intro x hx
    have heq : TwoClasses.A p b = TwoClasses.A p a := by
      unfold TwoClasses.A
      rw [h1.volume_eq p,h0.volume_eq p]
    exact (show TwoClasses.A p x ≤ TwoClasses.A p b from hb' hx).trans_eq heq
  exact ⟨⟨local_on_arc hn hp hs ha, fun h0 => toLocal a (hg h0)⟩,
    ⟨fun h0 => local_on_arc hn hp hs ha (toLocal a h0), hg⟩⟩


theorem local_area_iff (hp : 2 < p) (S : Set (E n)) (x : E n) :
    IsLocalMaxOn (fun a => sectionVol p a) S x ↔ IsLocalMaxOn (TwoClasses.A p) S x := by
  have h := ballVolume_pos (n-1) (show 0 < p by linarith)
  constructor
  · intro hm
    exact eventually_nhdsWithin_iff.mpr
      ((eventually_nhdsWithin_iff.mp hm).mono fun y hy hy' =>
        (div_le_div_iff_of_pos_right h).mpr (hy hy'))
  intro hm
  exact eventually_nhdsWithin_iff.mpr
    ((eventually_nhdsWithin_iff.mp hm).mono fun y hy hy' =>
      (div_le_div_iff_of_pos_right h).mp (hy hy'))

theorem shape_on_level (hn : 3 ≤ n) (hp : 2 < p)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ha : a ∈ level n (arcM n s)) :
    (IsLocalMaxOn (fun x => sectionVol p x) (level n (arcM n s)) a ↔ Orbit a (arc n s)) ∧
    (IsMaxOn (fun x => sectionVol p x) (level n (arcM n s)) a ↔ Orbit a (arc n s)) := by
  obtain ⟨hl,hg⟩ := shape_on_level_normalized hn hp hs ha
  have hdiv := ballVolume_pos (n-1) (show 0 < p by linarith)
  refine ⟨(local_area_iff hp _ _).trans hl, Iff.trans ?_ hg⟩
  exact ⟨fun hm _ hx => (div_le_div_iff_of_pos_right hdiv).mpr (hm hx),
    fun hm _ hx => (div_le_div_iff_of_pos_right hdiv).mp (hm hx)⟩

end Lp

namespace Lp.TwoClasses
variable {n k : ℕ} {p s : ℝ} {S : Finset (Fin n)} {i j : Fin n}

theorem speed_positive (hp : 2 < p) (hi : i ∈ S) (hj : j ∈ Sᶜ) (hs : s ∈ Ioo (0:ℝ) 1)
    (hsplit : Split p (normal S s) (normal S s j) (rest i j)) :
    0 < deriv (fun t => A p (normal S t)) s := by
  have hp₀ (k) : 0 < normal S s k := sqrt_pos.mpr (squares_pos hi hs.1 k)
  have hij : i ≠ j := fun e => Finset.mem_compl.mp hj (e ▸ hi)
  have hlt : normal S s j < normal S s i := by
    rw [normal_at hs.1, normal_at hs.1, if_neg (Finset.mem_compl.mp hj),if_pos hi]
    exact div_lt_div_of_pos_right (by simpa using Real.sqrt_lt_sqrt hs.1.le hs.2 : √s < 1) (Real.sqrt_pos.mpr (denom_pos hi hs.1))
  have h₁ : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr ⟨_,hi⟩
  have h₂ : (0:ℝ) < Sᶜ.card := by exact_mod_cast Finset.card_pos.mpr ⟨_,hj⟩
  apply pos_of_mul_pos_right _ (sq_nonneg (denom S s))
  rw [speed_right hp hi hj hs.1]
  exact mul_pos (mul_pos h₁ h₂) ((average_normalized hp (normal_unit hi hs.1.le)
    (fun k => (hp₀ k).le) hij hlt hsplit).2 (hp₀ j))

theorem prefix_card (hkn : k ≤ n) : (indexPrefix n k).card = k :=
  Density.initial_card hkn

theorem positive_many (hp : 2 < p) (hk : 3 ≤ k) (hkn : k < n)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    0 < deriv (fun t => A p (normal (indexPrefix n k) t)) s := by
  let i : Fin n := ⟨k-1,by omega⟩
  let j : Fin n := ⟨k,hkn⟩
  have hi' : i.val = k-1 := rfl
  have hj' : j.val = k := rfl
  let S := indexPrefix n k
  have hi : i ∈ S := by simp [S,indexPrefix,hi']; omega
  have hj : j ∈ Sᶜ := by simp [S,indexPrefix,hj']
  let x := normal S s
  have htop (a : Fin n) (ha : a.val < k) : x a = 1/√(denom S s) := by
    rw [show x = normal S s from rfl,normal_at hs.1,if_pos (by simp [S,indexPrefix,ha])]
  have hbot (a : Fin n) (ha : k ≤ a.val) : x a = √s/√(denom S s) := by
    rw [show x = normal S s from rfl,normal_at hs.1,if_neg (by simp [S,indexPrefix,ha])]
  have hel : Eligible x i j := by
    refine ⟨by omega,.inr ⟨by omega,?_,?_⟩⟩
    · exact fun a b ha hb => (htop a (by omega)).trans (htop b (by omega)).symm
    exact fun a _ ha => (htop a (by omega)).trans (htop i (by omega)).symm
  have hlt : √s/√(denom S s) < 1/√(denom S s) :=
    div_lt_div_of_pos_right (by simpa using Real.sqrt_lt_sqrt hs.1.le hs.2 : √s < 1) (Real.sqrt_pos.mpr (denom_pos hi hs.1))
  have hd : Antitone (fun l => x l) := by
    intro a b hab
    change x b ≤ x a
    rcases lt_or_ge b.val k with hb|hb
    · rw [htop b hb,htop a (by omega)]
    rw [hbot b hb]
    rcases lt_or_ge a.val k with ha|ha
    · rw [htop a ha]; exact hlt.le
    rw [hbot a ha]
  have hlt' : x j < x i := by rw [htop i (by omega),hbot j (by omega)]; exact hlt
  exact speed_positive hp hi hj hs (hel.split hp (fun _ => Real.sqrt_nonneg _) hd hlt')

theorem prefix_zero (hkn : k ≤ n) :
    normal (indexPrefix n k) 0 = diag n k := by
  ext i
  simp only [normal,roots,squares,denom,PiLp.toLp_apply,prefix_card hkn,
    mul_zero,add_zero,diag]
  by_cases hi : i.val < k
  · rw [if_pos (by simp [indexPrefix,hi]),if_pos hi,Real.sqrt_div zero_le_one,Real.sqrt_one]
  rw [if_neg (by simp [indexPrefix,hi]),if_neg hi,zero_div,Real.sqrt_zero]

theorem prefix_one (S : Finset (Fin n)) : normal S 1 = diag n n := by
  have hd : denom S 1 = n := by
    rw [denom,mul_one,← Nat.cast_add,Finset.card_add_card_compl,Fintype.card_fin]
  ext i
  rw [normal_at zero_lt_one,hd]
  simp [diag]

theorem increasing_many (hp : 2 < p) (hk : 3 ≤ k) (hkn : k < n) :
    StrictMonoOn (fun t => A p (normal (indexPrefix n k) t)) (Icc 0 1) := by
  let S := indexPrefix n k
  let i : Fin n := ⟨0,by omega⟩
  have hi : i ∈ S := by simp [S,indexPrefix,i];omega
  have hc : ContinuousOn (normal S) (Icc 0 1) := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    have hcard : 0 < S.card := Finset.card_pos.mpr ⟨_,hi⟩
    have hd : 0 < denom S s := by have := hs.1;unfold denom;positivity
    have hden : Continuous (denom S) := by unfold denom; fun_prop
    unfold normal roots
    apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).continuousAt.comp
    apply continuousAt_pi.mpr
    intro j
    apply ContinuousAt.sqrt
    unfold squares
    by_cases hj : j ∈ S
    · simp only [if_pos hj];exact continuousAt_const.div hden.continuousAt hd.ne'
    simp only [if_neg hj]
    exact continuousAt_id.div hden.continuousAt hd.ne'
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · apply ContinuousOn.div_const
    apply (Layers.LocalArea.sphere_continuous n hp).comp hc
    intro s hs
    rw [Metric.mem_sphere,dist_zero_right,normal_unit hi hs.1]
  intro s hs
  rw [interior_Icc] at hs
  exact positive_many hp hk hkn hs

theorem two_arc (hn : 5 ≤ n) (hs : 0 < s) :
    normal (indexPrefix n 2) s = arc n s := by
  ext i
  rw [normal_at hs]
  have hk : 2 ≤ n := by omega
  simp only [arc,PiLp.toLp_apply,denom,Finset.card_compl,Fintype.card_fin,
    prefix_card hk,Nat.cast_sub hk,Nat.cast_ofNat]
  simp [indexPrefix]

theorem arc_inc_normalized (hn : 5 ≤ n) (hp : 2 < p) :
    StrictMonoOn (fun s => A p (arc n s)) (Icc (Arc.onset p) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (show ContinuousOn (fun s => A p (arc n s)) (Icc (Arc.onset p) 1) from
      ((Arc.cont_by_density (by omega : 2 ≤ n) hp).mono
        (fun _ ht => (Arc.onset_pos p).le.trans ht.1)).div_const _)
  intro s hs
  rw [interior_Icc] at hs
  have hs₀ : 0 < s := (Arc.onset_pos p).trans hs.1
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨2,by omega⟩
  have hi : i ∈ indexPrefix n 2 := by simp [i,indexPrefix]
  have hj : j ∈ (indexPrefix n 2)ᶜ := by simp [j,indexPrefix]
  have h := Arc.arc_split hn hp hs.1.le
    (i := i) (j := j) (show 0 < 2 by decide) le_rfl
  rw [← two_arc hn hs₀] at h
  have hd := speed_positive hp hi hj ⟨hs₀,hs.2⟩ h
  have he : (fun t => A p (normal (indexPrefix n 2) t)) =ᶠ[𝓝 s]
      (fun t => A p (arc n t)) := by
    filter_upwards [lt_mem_nhds hs₀] with t ht
    rw [two_arc hn ht]
  rwa [he.deriv_eq] at hd

theorem arc_inc_onset (hn : 5 ≤ n) (hp : 2 < p) :
    StrictMonoOn (fun s => sectionVol p (arc n s)) (Icc (Arc.onset p) 1) := by
  intro s hs t ht hst
  exact (div_lt_div_iff_of_pos_right (ballVolume_pos (n-1) (by linarith : 0 < p))).mp
    (arc_inc_normalized hn hp hs ht hst)

end Lp.TwoClasses

namespace Lp

theorem normalized_diagonal_value {n k : ℕ} {p : ℝ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (hp : 2 < p) : TwoClasses.A p (diag n k) = W k (1/p) * G p := by
  rw [← AppendZero.diag_padding (by omega : 2 ≤ k) hkn hp,
    TwoClasses.A,scale,← div_div,div_mul_cancel₀ _ (G_pos hp).ne']

theorem diagonal_normalized {p : ℝ} (hp : 2 < p) :
    StrictMonoOn (fun n => TwoClasses.A p (diag n n)) (Ici 3) := by
  intro k hk n _ hkn
  have h := TwoClasses.increasing_many hp hk hkn (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one
  dsimp only at h ⊢
  rw [TwoClasses.prefix_zero hkn.le,TwoClasses.prefix_one,
    normalized_diagonal_value hk hkn.le hp] at h
  rw [normalized_diagonal_value hk le_rfl hp]
  exact h

theorem Space.exact_diagonal {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictMonoOn (fun n => W n q) (Ici 3) := by
  intro k hk n hn hkn
  have hp := q_domain hq
  have h := diagonal_normalized hp hk hn hkn
  dsimp only at h
  rw [normalized_diagonal_value hk le_rfl hp,normalized_diagonal_value hn le_rfl hp,
    one_div_one_div] at h
  exact (mul_lt_mul_iff_left₀ (G_pos hp)).mp h

end Lp

namespace Lp.Arc
theorem Estimates.physical {n : ℕ} {p : ℝ} (h : Estimates n p)
    (hn : 3 ≤ n) (hp : 2 < p) :
    ArcInputs n p (fun s => sectionVol p (arc n s)) := by
  unfold ArcInputs
  unfold Estimates at h
  dsimp only at h
  split
  · rename_i h₃
    rw [if_pos h₃] at h
    obtain ⟨U,V,C,h₁,h₂⟩ := h
    exact ⟨U,V,C,h₁,hp,norm_pos n hp,cont hn hp,stationary hn hp,
      h₂.prefactor,h₂.smooth,h₂.repr,h₂.integrable⟩
  · rename_i h₃
    rw [if_neg h₃] at h
    obtain ⟨m,θ,C,P,R,B,J,hF⟩ := h
    exact ⟨m,θ,C,P,R,B,J,hF.dim,hF.moment,hF.norm_pos,hF.split,hF.majorant,
      hF.left,hF.right,hF.convex,hF.tail_pos,hF.tail,fun hn' =>
        (TwoClasses.arc_inc_onset hn' hp).mono (fun _ ht => ⟨(onset_lt_half hp).le.trans ht.1,ht.2⟩)⟩
end Lp.Arc
end
