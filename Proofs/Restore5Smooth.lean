import OverlapComplete

/-! The correction integral in (5.4) is smooth and strictly increasing. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace Lp.Overlap.Manuscript
variable {q a s z : ℝ}

def kernelK (q : ℝ) (n : ℕ) (s a z : ℝ) :=
  z^n * (1-L q (1/z^q))*(1-a*z)^s

def jetK (q : ℝ) (n : ℕ) (s a : ℝ) :=
  ∫ z in Ioo (0:ℝ) 1, kernelK q n s a z

theorem kernelK_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) (hs : s < 0)
    (ha : a ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioo (0:ℝ) 1) :
    0 < kernelK q n s a z ∧ kernelK q n s a z ≤ (1-a)^s := by
  have h := kCorrection_pos hq ha hz
  rw [kCorrection] at h
  have hl := L_bounds hq.1 (by linarith [hq.2]) (1/z^q)
  have he : 0 < 1-L q (1/z^q) :=
    pos_of_mul_pos_right (pos_of_mul_pos_left h (Real.rpow_nonneg
      (sub_nonneg.mpr (scaled_unit ha hz).2.le) _)) hz.1.le
  have hp := sub_pos.mpr (scaled_unit ha hz).2
  have ht := sub_le_sub_left (mul_le_of_le_one_right ha.1.le hz.2.le) (1:ℝ)
  have hz₀ := hz.1
  unfold kernelK
  refine ⟨by positivity,?_⟩
  exact (mul_le_of_le_one_left (Real.rpow_nonneg hp.le _)
    ((mul_le_of_le_one_right (pow_nonneg hz.1.le n) (sub_le_self _ hl.1)).trans
      (pow_le_one₀ hz.1.le hz.2.le))).trans
      (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ha.2) ht hs.le)

theorem kernelK_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) (hs : s < 0)
    (ha : a ∈ Ioo (0:ℝ) 1) : IntegrableOn (kernelK q n s a) (Ioo 0 1) := by
  have hm := (L_cont hq.1 (by linarith [hq.2])).measurable
  have hh : Measurable (kernelK q n s a) := by unfold kernelK; fun_prop
  have hi : IntegrableOn (fun _ : ℝ => (1-a)^s) (Ioo (0:ℝ) 1) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  apply hi.integrable.mono' hh.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  rw [Real.norm_eq_abs,abs_of_pos (kernelK_bound hq n hs ha hz).1]
  exact (kernelK_bound hq n hs ha hz).2

theorem jetK_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) (hs : s < 0)
    (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (jetK q n s) ((-s)*jetK q (n+1) (s-1) a) a := by
  obtain ⟨d,had,hd⟩ := exists_between ha.2
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds ha.1 had)
  have hs' : s-1 < 0 := by linarith
  have hi : IntegrableOn (fun _ : ℝ => (-s)*(1-d)^(s-1)) (Ioo (0:ℝ) 1) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hm := (kernelK_int hq (n+1) hs' ha).integrable.const_mul (-s)
  rw [jetK,← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := kernelK q n s)
    (F' := fun t z => (-s)*kernelK q (n+1) (s-1) t z) hε ?_
    (kernelK_int hq n hs ha).integrable hm.aestronglyMeasurable ?_ hi.integrable ?_).2
  · filter_upwards [Ioo_mem_nhds ha.1 ha.2] with t ht
    exact (kernelK_int hq n hs ht).integrable.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    intro t ht
    have hb := kernelK_bound hq (n+1) hs'
      (show t ∈ Ioo (0:ℝ) 1 from ⟨(he ht).1,(he ht).2.trans hd⟩) hz
    have hn := neg_pos.mpr hs
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos hn hb.1)]
    exact mul_le_mul_of_nonneg_left (hb.2.trans (Real.rpow_le_rpow_of_nonpos
      (sub_pos.mpr hd) (sub_le_sub_left (he ht).2.le _) hs'.le)) hn.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    intro t ht
    have hp := sub_pos.mpr (scaled_unit
      (show t ∈ Ioo (0:ℝ) 1 from ⟨(he ht).1,(he ht).2.trans hd⟩) hz).2
    have hx := (((hasDerivAt_id' t).mul_const z).const_sub 1).rpow_const
      (p := s) (Or.inl hp.ne')
    apply (hx.const_mul (z^n*(1-L q (1/z^q)))).congr_deriv
    rw [kernelK,pow_succ]
    ring

theorem jetK_smooth (hq : q ∈ Ioo (0:ℝ) (1/2)) (m n : ℕ) (hs : s < 0) :
    ContDiffOn ℝ m (jetK q n s) (Ioo 0 1) := by
  induction m generalizing n s with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ ha => (jetK_deriv hq n hs ha).continuousAt.continuousWithinAt
  | succ m ih =>
    have hs' : s-1 < 0 := by linarith
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun _ ha => (jetK_deriv hq n hs ha).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    apply ((ih (n+1) hs').const_smul (-s)).congr
    exact fun _ ha => (jetK_deriv hq n hs ha).deriv

theorem integralK_smooth (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    (∀ m : ℕ, ContDiffOn ℝ m (integralK q) (Ioo 0 1)) ∧
      StrictMonoOn (integralK q) (Ioo 0 1) := by
  have he : integralK q = jetK q 1 (-1-2*q) := by
    funext a
    simp only [integralK,jetK,kernelK,kCorrection,pow_one]
  have hs : -1-2*q < 0 := by linarith [hq.1]
  rw [he]
  refine ⟨fun m => jetK_smooth hq m 1 hs,?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ ha => (jetK_deriv hq 1 hs ha).continuousAt.continuousWithinAt)
  rw [interior_Ioo]
  intro a ha
  rw [(jetK_deriv hq 1 hs ha).deriv]
  have hs' : -1-2*q-1 < 0 := by linarith
  refine mul_pos (neg_pos.mpr hs) ?_
  exact integral_positive (kernelK_int hq 2 hs' ha)
      (fun _ hz => (kernelK_bound hq 2 hs' ha hz).1.le) zero_lt_one (Subset.refl _)
      (fun _ hz => (kernelK_bound hq 2 hs' ha hz).1)

end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.integralK_smooth
