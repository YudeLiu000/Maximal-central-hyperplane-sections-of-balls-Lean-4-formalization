import Exact5Series

/-! Initial copy, lines 1459–1478. The strict secant comparison for the two
Beta laws, using the manuscript's integral representation of ψ. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap.Manuscript

variable {q r s t x y z : ℝ}

theorem shape_sign (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1) :
    (0 < signedDensity q x ↔ shape x < level q) ∧
    (signedDensity q x < 0 ↔ level q < shape x) := by
  have hp := sub_pos.mpr hx.2
  have hm := mass_pos hq
  have h₁ : 0 < reference q x := mul_pos (mul_pos two_pos hm) hp
  have h₂ : 0 < shape x := mul_pos hx.1 (sq_pos_of_pos hp)
  have h₃ := Real.rpow_pos_of_pos h₂ q
  have he := shape_identity hq hx
  constructor
  · rw [← mul_lt_mul_iff_left₀ h₃,zero_mul,he,← mul_zero (reference q x),
      mul_lt_mul_iff_right₀ h₁,sub_pos,Real.rpow_lt_rpow_iff h₂.le (level_pos hq).le hq.1]
  rw [← mul_lt_mul_iff_left₀ h₃,zero_mul,he,← mul_zero (reference q x),
      mul_lt_mul_iff_right₀ h₁,sub_neg,Real.rpow_lt_rpow_iff (level_pos hq).le h₂.le hq.1]

theorem level_lt_peak (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    level q < shape (1/3) := by
  by_contra! hn
  have hc : 0 < (1:ℝ)/3 := by norm_num
  have hu : (1:ℝ)/3 < 1 := by norm_num
  have hi : (1:ℝ)/3 ∈ Icc (0:ℝ) (1/3) := right_mem_Icc.mpr hc.le
  have hj : (1:ℝ)/3 ∈ Icc (1/3:ℝ) 1 := left_mem_Icc.mpr hu.le
  obtain ⟨he,hf,_⟩ := signed_moments hq
  have hp : 0 < ∫ x in Ioo (0:ℝ) 1, signedDensity q x := by
    refine integral_positive he ?_ hc (Ioo_subset_Ioo le_rfl hu.le) ?_
    · intro x hx
      apply le_of_not_gt
      rw [(shape_sign hq hx).2]
      apply not_lt.mpr
      apply le_trans _ hn
      rcases le_total x (1/3) with h|h
      · exact shape_incr.monotoneOn ⟨hx.1.le,h⟩ hi h
      exact shape_decr.antitoneOn hj ⟨h,hx.2.le⟩ h
    intro x hx
    exact (shape_sign hq ⟨hx.1,hx.2.trans hu⟩).1.mpr
      ((shape_incr (Ioo_subset_Icc_self hx) hi hx.2).trans_le hn)
  exact hp.ne' hf

theorem crossings (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ a b : ℝ, a ∈ Ioo (0:ℝ) 1 ∧ b ∈ Ioo (0:ℝ) 1 ∧ a < b ∧
      ∀ x ∈ Ioo (0:ℝ) 1, (x < a → 0 < signedDensity q x) ∧
      (a < x → x < b → signedDensity q x < 0) ∧ (b < x → 0 < signedDensity q x) := by
  have hc : 0 < (1:ℝ)/3 := by norm_num
  have hu : (1:ℝ)/3 < 1 := by norm_num
  have hi := level_lt_peak hq
  have href (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < reference q x :=
    mul_pos (mul_pos two_pos (mass_pos hq)) (sub_pos.mpr hx.2)
  have hpos (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      0 < signedDensity q x ↔ 1 < density q x / reference q x := by
    rw [signedDensity,sub_pos,lt_div_iff₀ (href x hx),one_mul]
  have hneg (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      signedDensity q x < 0 ↔ density q x / reference q x < 1 := by
    rw [signedDensity,sub_neg,div_lt_iff₀ (href x hx),one_mul]
  have hunit (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (he : shape x = level q) :
      density q x / reference q x = 1 := by
    rw [density_ratio hq hx,he,div_self (Real.rpow_pos_of_pos (level_pos hq) q).ne']
  obtain ⟨h₀,h₁⟩ := ratio_ends hq
  obtain ⟨hde,hinc⟩ := ratio_monotone hq
  obtain ⟨l,hl,hl'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hc)).and
    (h₀.eventually (eventually_gt_atTop 1))).exists
  obtain ⟨r,hr,hr'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hu)).and
    (h₁.eventually (eventually_gt_atTop 1))).exists
  have hl₀ : l ∈ Ioo (0:ℝ) 1 := ⟨hl.1,hl.2.trans hu⟩
  have hr₀ : r ∈ Ioo (0:ℝ) 1 := ⟨hc.trans hr.1,hr.2⟩
  have hm := (shape_sign hq hl₀).1.mp ((hpos l hl₀).mpr hl')
  have hn := (shape_sign hq hr₀).1.mp ((hpos r hr₀).mpr hr')
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hl.2.le shape_cont.continuousOn
    (show level q ∈ Icc (shape l) (shape (1/3)) from ⟨hm.le,hi.le⟩)
  obtain ⟨b,hb,hf⟩ := intermediate_value_Icc' hr.1.le shape_cont.continuousOn
    (show level q ∈ Icc (shape r) (shape (1/3)) from ⟨hn.le,hi.le⟩)
  have ha₁ := hl.1.trans_le ha.1
  have ha₂ := lt_of_le_of_ne ha.2 (by intro h; exact hi.ne (he.symm.trans (congrArg shape h)))
  have hb₁ := lt_of_le_of_ne hb.1 (by intro h; exact hi.ne' ((congrArg shape h).trans hf))
  have hb₂ := hb.2.trans_lt hr.2
  have ha' : a ∈ Ioo (0:ℝ) 1 := ⟨ha₁,ha₂.trans hu⟩
  have hb' : b ∈ Ioo (0:ℝ) 1 := ⟨hc.trans hb₁,hb₂⟩
  have ea := hunit a ha' he
  have eb := hunit b hb' hf
  refine ⟨a,b,ha',hb',ha₂.trans hb₁,?_⟩
  intro x hx
  rw [hpos _ hx,hneg _ hx]
  refine ⟨fun h => ea.symm.trans_lt (hde ⟨hx.1,(h.trans ha₂).le⟩ ⟨ha₁,ha₂.le⟩ h),?_,
    fun h => eb.symm.trans_lt (hinc ⟨hb₁.le,hb₂⟩ ⟨(hb₁.trans h).le,hx.2⟩ h)⟩
  intro h₁ h₂
  rcases le_total x (1/3) with h|h
  · exact (hde ⟨ha₁,ha₂.le⟩ ⟨hx.1,h⟩ h₁).trans_eq ea
  exact (hinc ⟨h,hx.2⟩ ⟨hb₁.le,hb₂⟩ h₂).trans_eq eb

end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.crossings
