import Exact5AC

/-! Integration by parts with an absolutely continuous primitive on an
interior interval.  We use its integral representation throughout the
interval, even at points where the classical derivative does not exist. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Lp.Overlap.Manuscript

theorem ac_parts_interval {w d F g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (d x) x)
    (hd : IntervalIntegrable d volume a b)
    (hc : ContinuousOn F (Icc a b))
    (hg : IntervalIntegrable g volume a b)
    (hF : ∀ x ∈ Icc a b, (∫ z in a..x, g z) = F x - F a) :
    (∫ x in a..b, (w x * g x + d x * F x)) = w b * F b - w a * F a := by
  have hwc : ContinuousOn w (Icc a b) := fun x hx => (hw x hx).continuousAt.continuousWithinAt
  have hdi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hd
  have hgi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg
  have hwd (y : ℝ) (hy : y ∈ Icc a b) :
      (∫ x in Ioc y b, d x) = w b - w y := by
    have hs : uIcc y b ⊆ Icc a b := by
      rw [uIcc_of_le hy.2]
      exact Icc_subset_Icc hy.1 le_rfl
    rw [← intervalIntegral.integral_of_le hy.2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ hx => hw _ (hs hx))
      (hd.mono_set (by rw [uIcc_of_le hab]; exact hs))
  let S := {p : ℝ × ℝ | p.2 ≤ p.1}
  let K (x y : ℝ) := S.indicator (fun z => d z.1 * g z.2) (x,y)
  have hi : Integrable (Function.uncurry K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
    (hdi.integrable.mul_prod hgi.integrable).indicator
      (measurableSet_le measurable_snd measurable_fst)
  have he : (∫ x in Ioc a b, d x * (F x - F a)) =
      ∫ y in Ioc a b, (w b - w y) * g y := by
    refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
    · apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      have hk : K x = (Iic x).indicator (fun y => d x * g y) := by
        ext y
        by_cases h : y ≤ x <;> simp [K,S,Set.indicator,h]
      change d x * (F x - F a) = ∫ y in Ioc a b, K x y
      rw [hk,setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic,inf_eq_right.mpr hx.2,
        integral_const_mul,← intervalIntegral.integral_of_le hx.1.le,hF x ⟨hx.1.le,hx.2⟩]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    have hk : (fun x => K x y) = (Ici y).indicator (fun x => d x * g y) := by
      ext x
      by_cases h : y ≤ x <;> simp [K,S,Set.indicator,h]
    have hs : Ioc a b ∩ Ici y = Icc y b := by
      ext x
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hy.1.trans_le h.1,h.2⟩,h.1⟩⟩
    change (∫ x in Ioc a b, K x y) = (w b - w y) * g y
    rw [hk,setIntegral_indicator measurableSet_Ici,hs,integral_Icc_eq_integral_Ioc,
      integral_mul_const,hwd y ⟨hy.1.le,hy.2⟩]
  rw [← uIcc_of_le hab] at hc hwc
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hd.mul_continuousOn hc)
  have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hg.continuousOn_mul hwc)
  simp only [mul_sub,sub_mul] at he
  rw [integral_sub h1.integrable (hdi.integrable.mul_const _),
    integral_sub (hgi.integrable.const_mul _) h2.integrable,
    integral_mul_const,integral_const_mul,hwd a (left_mem_Icc.mpr hab),
    ← intervalIntegral.integral_of_le hab (f := g),hF b (right_mem_Icc.mpr hab)] at he
  rw [intervalIntegral.integral_of_le hab,integral_add h2.integrable h1.integrable]
  linarith only [he]

end Lp.Overlap.Manuscript
