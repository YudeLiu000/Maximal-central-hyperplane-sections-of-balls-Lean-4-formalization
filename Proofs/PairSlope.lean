import OverlapRatio

noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap

variable {q x y : ℝ}

theorem L_strict_left (hq : 0 < q) (hq' : q < 1) :
    StrictConcaveOn ℝ (Icc 0 1) (L q) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro u hu v hv huv a c ha hc hac
  have ht := convex_Icc (𝕜 := ℝ) _ _ hu hv ha.le hc.le hac
  have hw := convex_Icc (𝕜 := ℝ) _ _ (lower hq hu).1 (lower hq hv).1 ha.le hc.le hac
  rw [← (minus_incr hq).lt_iff_lt hw (lower hq ht).1,(lower hq ht).2.1]
  have hne : L q u ≠ L q v := fun h => huv ((L_incr hq).injOn hu hv h)
  have hh := (diff_convex hq hq').2 (lower hq hu).1 (lower hq hv).1 hne ha hc hac
  have hh' := mul_lt_mul_of_pos_left hh (by positivity : 0 < (2:ℝ)^(-q))
  simp only [smul_eq_mul] at hh' ⊢
  have eu := (lower hq hu).2.1
  have ev := (lower hq hv).2.1
  unfold minus at eu ev ⊢
  linarith only [hh',congrArg (fun x => a*x) eu,congrArg (fun x => c*x) ev]

theorem M_left_strict (hq : 0 < q) (hq' : q < 1) :
    StrictAntiOn (M q) (Ioc 0 1) := by
  intro x hx y hy hxy
  have hz : L q 0 = 0 :=
    (minus_incr hq).injOn (lower hq (left_mem_Icc.mpr zero_le_one)).1
      (left_mem_Icc.mpr zero_le_one) (by
        rw [(lower hq (left_mem_Icc.mpr zero_le_one)).2.1,minus_zero])
  have hh := (L_strict_left hq hq').2 (Ioc_subset_Icc_self hy)
    (left_mem_Icc.mpr zero_le_one) hy.1.ne' (div_pos hx.1 hy.1)
    (sub_pos.mpr ((div_lt_one hy.1).mpr hxy)) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,div_mul_cancel₀ _ hy.1.ne',hz] at hh
  rw [div_mul_eq_mul_div,div_lt_iff₀ hy.1] at hh
  rw [M,M,if_neg hx.1.ne',if_neg hy.1.ne',div_lt_div_iff₀ hy.1 hx.1]
  linarith only [hh]

theorem M_right_strict (hq : 0 < q) (hq' : q < 1) :
    StrictAntiOn (M q) (Icc 1 (b q)) := by
  intro x hx y hy hxy
  have hx' := zero_lt_one.trans_le hx.1
  have hy' := hx'.trans hxy
  have hlt := L_decr hq hq' hx hy hxy
  rw [M,M,if_neg hx'.ne',if_neg hy'.ne',div_lt_div_iff₀ hy' hx']
  exact (mul_lt_mul_of_pos_right hlt hx').trans_le
    (mul_le_mul_of_nonneg_left hxy.le (L_bounds hq hq' x).1)

theorem M_strict (hq : 0 < q) (hq' : q < 1) :
    StrictAntiOn (M q) (Ioo 0 (b q)) := by
  intro x hx y hy hxy
  by_cases h : y ≤ 1
  · exact M_left_strict hq hq' ⟨hx.1,hxy.le.trans h⟩ ⟨hy.1,h⟩ hxy
  have hy' := lt_of_not_ge h
  by_cases h' : 1 ≤ x
  · exact M_right_strict hq hq' ⟨h',hx.2.le⟩ ⟨hy'.le,hy.2.le⟩ hxy
  exact (M_right_strict hq hq' (left_mem_Icc.mpr (b_gt hq').le) ⟨hy'.le,hy.2.le⟩ hy').trans
    (M_left_strict hq hq' ⟨hx.1,(lt_of_not_ge h').le⟩ ⟨zero_lt_one,le_rfl⟩ (lt_of_not_ge h'))

theorem M_anti (hq : 0 < q) (hq' : q < 1) : AntitoneOn (M q) (Ioi 0) := by
  intro x hx y hy hxy
  rcases lt_or_ge y (b q) with hy'|hy'
  · exact (M_strict hq hq').antitoneOn ⟨hx,hxy.trans_lt hy'⟩ ⟨hy,hy'⟩ hxy
  rw [M,M,if_neg (ne_of_gt (show 0 < x from hx)),if_neg (ne_of_gt (show 0 < y from hy)),(vanish hq hq' hy').1,zero_div]
  exact div_nonneg (L_bounds hq hq' x).1 (le_of_lt hx)

end Lp.Overlap
end
