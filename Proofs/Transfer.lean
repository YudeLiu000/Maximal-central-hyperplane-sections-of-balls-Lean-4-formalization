import Fold
import QOrder
import Trapezoid

/-! Lemma 3.6. A concrete comparison for the trapezoid convolution and
the passage from the comparison to all the partial derivatives. -/
noncomputable section
open Set MeasureTheory
namespace Lp.Width
variable {v w z t : ℝ} {Q : ℝ → ℝ}

def signedTrap (w z x : ℝ) := clip w z x * trap w z x

theorem trapezoid_fold (hz : 0 < z) (hw : z < w) (hv : 0 < v) (ht : 0 ≤ t)
    (htv : t ≤ v) (hc : Continuous Q) (hq : QOrder Q t) :
    FoldData (trap w z) (signedTrap w z) Q v (w+z) t where
  left := ht
  center := htv
  width := by linarith
  tc := trap_continuous w z
  kc := (clip_continuous w z).mul (trap_continuous w z)
  qc := hc
  odd x := by simp only [signedTrap, clip_odd _ _ _ hw, trap_even, neg_mul]
  support x hx := by
    have he : trap w z x = 0 := by
      unfold trap
      rw [max_eq_right (by linarith : w + z - |x| ≤ 0), min_eq_right (by linarith : (0:ℝ) ≤ 2*z)]
    exact ⟨he, by simp [signedTrap,he]⟩
  mass u hu ha := mass_pos hz hw hv ⟨hu,ha⟩
  bound := by
    refine ⟨w-z,sub_nonneg.mpr hw.le,?_⟩
    intro u hu ha
    apply (div_le_iff₀ (mass_pos hz hw hv (u := u) ⟨hu,ha⟩)).mpr
    have h (x : ℝ) : signedTrap w z x ≤ (w-z)*trap w z x := by
      apply mul_le_mul_of_nonneg_right _ (trap_nonneg hz w x)
      exact max_le (by linarith) (min_le_right _ _)
    rw [mass,mul_add]
    exact add_le_add (h _) (h _)
  anti := bar_anti hz hw hv
  root := by
    rw [← add_assoc]
    exact bar_root hz hw hv
  pos := hq.1
  order := hq.2

def folded (v L : ℝ) (f Q : ℝ → ℝ) := ∫ u in (0:ℝ)..v+L, (f (v-u)+f (v+u))*Q u

theorem barExt_anti (hz : 0 < z) (hw : z < w) (hv : 0 < v) :
    AntitoneOn (barExt w z v) (Ici 0) := by
  have bound (u : ℝ) (hu : 0 ≤ u) :
      z-w ≤ barExt w z v u ∧ barExt w z v u ≤ w-z := by
    have h₁ (a : ℝ) : z-w ≤ clip w z a := le_max_left _ _
    have h₂ (a : ℝ) : clip w z a ≤ w-z := max_le (by linarith) (min_le_right _ _)
    rw [barExt]
    split
    · exact ⟨h₁ _,h₂ _⟩
    rename_i h
    have hu' : u ∈ {u : ℝ | 0 ≤ u ∧ |v-u| < w+z} :=
      ⟨hu,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
    refine ⟨?_,bar_upper_bound hz hw hv hu'⟩
    rw [bar,le_div_iff₀ (mass_pos hz hw hv hu'),mass,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (h₁ _) (trap_nonneg hz _ _))
      (mul_le_mul_of_nonneg_right (h₁ _) (trap_nonneg hz _ _))
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  rcases lt_or_ge (v-x) (w+z) with h₁|h₁
  · rcases lt_or_ge (y-v) (w+z) with h₂|h₂
    · have hx' : x ∈ {u : ℝ | 0 ≤ u ∧ |v-u| < w+z} :=
        ⟨hx,abs_lt.mpr ⟨by linarith,h₁⟩⟩
      have hy' : y ∈ {u : ℝ | 0 ≤ u ∧ |v-u| < w+z} :=
        ⟨hy,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
      rw [barExt_eq hz hw hv hx',barExt_eq hz hw hv hy']
      exact bar_anti hz hw hv hx' hy' hxy
    rw [barExt,if_pos (by linarith : w+z ≤ v+y),clip,
      max_eq_left ((min_le_left _ _).trans (by linarith : v-y ≤ z-w))]
    exact (bound x hx).1
  have hl : w+z ≤ v := by linarith
  have hx' : x ≤ v-(w+z) := by linarith
  rw [barExt_left hz hw hl hx hx']
  rcases le_or_gt y (v-(w+z)) with hy'|hy'
  · exact (barExt_left hz hw hl hy hy').le
  rcases lt_or_ge y (v+w+z) with hy''|hy''
  · have hmem : y ∈ {u : ℝ | 0 ≤ u ∧ |v-u| < w+z} :=
      ⟨hy,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
    rw [barExt_eq hz hw hv hmem]
    apply ge_of_tendsto (bar_left_limit hz hw hv hl)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hy')] with u hu hu'
    have hu₀ : v-(w+z) < u := hu
    have hu₁ : u < y := hu'
    exact bar_anti hz hw hv
      ⟨by linarith,abs_lt.mpr ⟨by linarith,by linarith⟩⟩ hmem hu₁.le
  exact (bound y hy).2

theorem separation_choice {d : ℝ} (hd : t ≤ d) (hc : Continuous Q) (hq : QOrder Q t) :
    (0 ≤ Q d ∧ d ∈ Icc t d) ∨ (Q d < 0 ∧ ∃ c ∈ Ioo t d, Q c = 0) := by
  rcases le_or_gt 0 (Q d) with h|h
  · exact Or.inl ⟨h,hd,le_rfl⟩
  obtain ⟨c,hc',he⟩ := intermediate_value_Icc' hd hc.continuousOn
    (show (0:ℝ) ∈ Icc (Q d) (Q t) from ⟨h.le,hq.1.le⟩)
  exact Or.inr ⟨h,c,⟨hc'.1.lt_of_ne (fun e => hq.1.ne' (e ▸ he)),
    hc'.2.lt_of_ne (fun e => h.ne (e ▸ he))⟩,he⟩

theorem barExt_separation (hz : 0 < z) (hw : z < w) (hv : 0 < v)
    (ht : 0 ≤ t) (htv : t ≤ v) (hc : Continuous Q) (hq : QOrder Q t) :
    ∃ c ∈ Ici t, 0 ≤ barExt w z v c ∧ barExt w z v c * Q c = 0 ∧
      ∀ u ∈ Ici (0:ℝ), 0 ≤ (barExt w z v u - barExt w z v c)*(Q u - Q c) := by
  obtain ⟨d,hd,h₀⟩ := bar_root hz hw hv
  have hd' := htv.trans hd.1
  have hr : barExt w z v d = 0 := (barExt_eq hz hw hv
    ⟨ht.trans hd',abs_lt.mpr ⟨by linarith [hd.2],by linarith [hd.1]⟩⟩).trans h₀
  have h : ∃ c ∈ Icc t d, 0 ≤ Q c ∧ (c = d ∨ Q c = 0) := by
    rcases separation_choice hd' hc hq with ⟨h,hmem⟩ | ⟨_,c,hmem,he⟩
    · exact ⟨d,hmem,h,Or.inl rfl⟩
    exact ⟨c,Ioo_subset_Icc_self hmem,he.ge,Or.inr he⟩
  obtain ⟨c,hc,hc',he⟩ := h
  have ha := barExt_anti hz hw hv
  have hc₀ := ht.trans hc.1
  refine ⟨c,hc.1,hr.ge.trans (ha hc₀ (ht.trans hd') hc.2),?_,?_⟩
  · rcases he with rfl|he
    · rw [hr,zero_mul]
    rw [he,mul_zero]
  intro u hu
  rcases le_or_gt u c with huc|hcu
  · exact mul_nonneg (sub_nonneg.mpr (ha hu hc₀ huc))
      (sub_nonneg.mpr (hq.2 hu huc hc.1 hc'))
  have hq' : Q u ≤ Q c := by
    rcases lt_or_ge (Q u) 0 with h|h
    · exact h.le.trans hc'
    exact hq.2 hc₀ hcu.le (hc.1.trans hcu.le) h
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha hc₀ hu hcu.le)) (sub_nonpos.mpr hq')

/-- Multiplying by the folded mass recovers the signed kernel on the
whole half-line, including the two regions of zero mass. -/
theorem barExt_mass (hz : 0 < z) (hw : z < w) (hv : 0 < v) {u : ℝ} (hu : 0 ≤ u) :
    mass w z v u * barExt w z v u = signedTrap w z (v-u) + signedTrap w z (v+u) := by
  by_cases hs : |v-u| < w+z
  · rw [barExt_eq hz hw hv ⟨hu,hs⟩]
    exact mul_div_cancel₀ _ (mass_pos hz hw hv (u := u) ⟨hu,hs⟩).ne'
  have hl := le_of_not_gt hs
  have hr : w+z ≤ |v+u| := by
    rw [abs_of_nonneg (add_nonneg hv.le hu)]
    exact hl.trans (abs_le.mpr ⟨by linarith,by linarith⟩)
  simp [mass,signedTrap,trap_outside hz hl,trap_outside hz hr]

/-- The convolution can be integrated on the half-line. Its compact
support also gives the finite integral used for the convolution identities. -/
theorem folded_halfline {f g : ℝ → ℝ} {L : ℝ} (hv : 0 < v) (hL : 0 < L)
    (hf : Continuous f) (hg : Continuous g) (hs : ∀ x, L ≤ |x| → f x = 0) :
    IntegrableOn (fun u => (f (v-u)+f (v+u))*g u) (Ioi (0:ℝ)) ∧
    (∫ u in Ioi (0:ℝ), (f (v-u)+f (v+u))*g u) = folded v L f g := by
  let G := fun u : ℝ => (f (v-u)+f (v+u))*g u
  have hc : Continuous G := ((hf.comp (continuous_const.sub continuous_id)).add
    (hf.comp (continuous_const.add continuous_id))).mul hg
  have he : (Iic (v+L)).indicator G = G := by
    funext u
    by_cases hu : u ≤ v+L
    · exact indicator_of_mem (show u ∈ Iic (v+L) from hu) G
    rw [indicator_of_notMem (show u ∉ Iic (v+L) from hu)]
    have h₁ := hs (v-u) (by linarith [neg_le_abs (v-u)])
    have h₂ := hs (v+u) (by linarith [le_abs_self (v+u)])
    simp [G,h₁,h₂]
  have hi : Iic (v+L) ∩ Ioi (0:ℝ) = Ioc 0 (v+L) := by
    ext u
    exact and_comm
  change Integrable G (volume.restrict (Ioi 0)) ∧ (∫ u in Ioi (0:ℝ), G u) = _
  constructor
  · rw [← he,integrable_indicator_iff measurableSet_Iic,IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic,hi]
    exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← he, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    hi,folded,intervalIntegral.integral_of_le (add_pos hv hL).le]

/-- Use the extended average itself, the pointwise product on all of
[0,∞), and the zero integral of the folded odd kernel. -/
theorem trapezoid_weighted (hz : 0 < z) (hw : z < w) (hv : 0 < v)
    (ht : 0 ≤ t) (htv : t ≤ v) (hc : Continuous Q) (hq : QOrder Q t) :
    ∃ c ∈ Ici t, 0 ≤ barExt w z v c ∧ barExt w z v c * Q c = 0 ∧
      barExt w z v c * folded v (w+z) (trap w z) Q ≤ folded v (w+z) (signedTrap w z) Q := by
  obtain ⟨c,hct,hpos,hzero,hprod⟩ := barExt_separation hz hw hv ht htv hc hq
  refine ⟨c,hct,hpos,hzero,?_⟩
  have h := trapezoid_fold hz hw hv ht htv hc hq
  let J := fun u => signedTrap w z (v-u) + signedTrap w z (v+u)
  have hs := fun x hx => (h.support x hx).2
  obtain ⟨h₁,e₁⟩ := folded_halfline hv h.width h.tc hc (fun x hx => (h.support x hx).1)
  obtain ⟨h₂,e₂⟩ := folded_halfline hv h.width h.kc hc hs
  obtain ⟨h₃,e₃⟩ := folded_halfline hv h.width h.kc (continuous_const (y := (1:ℝ))) hs
  have hJ : IntegrableOn J (Ioi (0:ℝ)) := by simpa only [mul_one] using h₃
  have eJ : (∫ u in Ioi (0:ℝ), J u) = 0 := by
    simp only [folded,mul_one] at e₃
    exact e₃.trans (fold_zero hv.le h.kc h.odd (fun x hx => hs x (hx.trans (le_abs_self _))))
  have hi := integral_mono_ae ((h₁.integrable.const_mul (barExt w z v c)).add
    (hJ.integrable.const_mul (Q c))) h₂.integrable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : 0 ≤ u := (show 0 < u from hu).le
      have hm : 0 ≤ mass w z v u := add_nonneg (trap_nonneg hz _ _) (trap_nonneg hz _ _)
      have he : mass w z v u * barExt w z v u = J u := barExt_mass hz hw hv hu'
      change barExt w z v c * (mass w z v u * Q u) + Q c * J u ≤ J u * Q u
      linarith only [mul_nonneg hm (hprod u hu'),
        congrArg (fun x => x * Q u) he,congrArg (fun x => x * Q c) he,
        congrArg (fun x => mass w z v u * x) hzero])
  simp only [Pi.add_apply] at hi
  rw [integral_add (h₁.integrable.const_mul _) (hJ.integrable.const_mul _),
    integral_const_mul,integral_const_mul,eJ,mul_zero,add_zero,e₁,e₂] at hi
  exact hi

theorem trapezoid_transfer (hz : 0 < z) (hw : z < w) (hv : 0 < v)
    (ht : 0 ≤ t) (htv : t ≤ v) (hc : Continuous Q) (hq : QOrder Q t)
    (hm : 0 ≤ folded v (w+z) (trap w z) Q) :
    0 ≤ folded v (w+z) (signedTrap w z) Q := by
  obtain ⟨c,_,hpos,_,hb⟩ := trapezoid_weighted hz hw hv ht htv hc hq
  exact (mul_nonneg hpos hm).trans hb

/-- Transfer to the largest remaining width. The identities in Step 1
use Q = λ F - F'' and λ = max (-Hv) 0 / Tv. -/
theorem transfer_largest (hz : 0 < z) (hw : z < w) (hv : 0 < v)
    (ht : 0 ≤ t) (htv : t ≤ v) (hc : Continuous Q) (hq : QOrder Q t)
    {Hw Hz Hv Mw Mz : ℝ} (hMz : 0 ≤ Mz)
    (hm : folded v (w+z) (trap w z) Q = Hv + max (-Hv) 0)
    (hs : folded v (w+z) (signedTrap w z) Q =
      z*Hz-w*Hw + max (-Hv) 0 * (Mw-Mz)) :
    -(Mw * max (-Hv) 0) ≤ z*Hz-w*Hw := by
  have hpos : 0 ≤ folded v (w+z) (trap w z) Q := by
    rw [hm]; linarith [le_max_left (-Hv) 0]
  have hn := trapezoid_transfer hz hw hv ht htv hc hq hpos
  rw [hs] at hn
  nlinarith [mul_nonneg (le_max_right (-Hv) 0) hMz]

end Lp.Width
end
