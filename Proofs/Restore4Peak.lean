import Restore4Core
import Restore4Sturm
import S4Products

/-! §4.2. Negativity through one unit beyond the first critical point, and the
upper oscillation estimate from the density and Lipschitz bounds. -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open LobeFamily Lp.FourierTail

variable {q x y t b : ℝ}

private theorem H_diff (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 < x) :
    HasDerivAt (H q) (-D q x) x := by
  rw [D_expectation hq]
  exact (H_deriv hq hx.le).hasDerivAt (Ici_mem_nhds hx)

private theorem H_strict_anti (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hp : ∀ z ∈ Ico 0 b, 0 < D q z) :
    StrictAntiOn (H q) (Icc 0 b) := by
  have hc := (jet_cont_bound hq 0).1
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(H_diff hq ht.1).deriv]
  exact neg_neg_of_pos (hp t ⟨ht.1.le,ht.2⟩)

private theorem D_ge_min (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hm : ∀ v ∈ Icc 0 x, H q y ≤ H q v) (ht : t ∈ Icc 0 x) :
    H q y ≤ D q t := by
  letI := probability hq
  have hi : Integrable (fun v => H q (v^2*t)) (law q) := by
    simpa [familyJet] using jet_int hq 0 t
  have h : (∫ _ : ℝ, H q y ∂law q) ≤ ∫ v, H q (v^2*t) ∂law q := by
    apply integral_mono_ae (integrable_const _) hi
    filter_upwards [law_range hq] with v hv
    exact hm _ ⟨mul_nonneg (sq_nonneg _) ht.1,
      (mul_le_of_le_one_left ht.1 (pow_le_one₀ hv.1.le hv.2.le)).trans ht.2⟩
  rw [D_expectation hq]
  simpa using h

/-- H'(v) ≤ M on the whole interval whenever -M is its minimum. -/
private theorem after_min (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : y ∈ Icc 0 x)
    (hm : ∀ v ∈ Icc 0 x, H q y ≤ H q v) :
    H q x ≤ (-H q y)*(x-y-1) := by
  let g := fun t => H q t + H q y * t
  have hc : Continuous (H q) := (jet_cont_bound hq 0).1
  have hg : AntitoneOn g (Icc 0 x) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (show ContinuousOn g (Icc 0 x) by unfold g; fun_prop)
      (f' := fun t => -D q t + H q y) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      apply HasDerivAt.hasDerivWithinAt
      simpa only [mul_one] using (H_diff hq ht.1).add ((hasDerivAt_id' t).const_mul (H q y))
    intro t ht
    rw [interior_Icc] at ht
    linarith [D_ge_min hq hm (Ioo_subset_Icc_self ht)]
  have hh := hg hy (right_mem_Icc.mpr (hy.1.trans hy.2)) hy.2
  unfold g at hh
  linarith

theorem H_through_min (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hb : rho q^2/2 < b) (hp : ∀ z ∈ Ico 0 b, 0 < D q z)
    (hx : x ∈ Icc (rho q^2/2) (b+1)) : H q x ≤ 0 := by
  have h₀ : 0 ≤ rho q^2/2 := by positivity
  have hstrict := H_strict_anti hq hp
  have ha := hstrict.antitoneOn
  have hz : H q (rho q^2/2) = 0 := by
    rw [H,mul_div_cancel₀ _ two_ne_zero,profile_end hq]
  rcases le_total x b with h|h
  · exact (ha ⟨h₀,hb.le⟩ ⟨h₀.trans hx.1,h⟩ hx.1).trans hz.le
  have hc : Continuous (H q) := (jet_cont_bound hq 0).1
  have hb₀ : 0 ≤ b := h₀.trans hb.le
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (hb₀.trans h)) hc.continuousOn
  have hmin : ∀ v ∈ Icc 0 x, H q y ≤ H q v := fun _ hv => hm hv
  have hy₀ : 0 < - H q y := by
    have hneg := hstrict ⟨h₀,hb.le⟩ (right_mem_Icc.mpr hb₀) hb
    rw [hz] at hneg
    exact neg_pos.mpr ((hmin b ⟨hb₀,h⟩).trans_lt hneg)
  have hypos : 0 < y := by
    rcases hy.1.eq_or_lt with he|he
    · rw [← he,H,mul_zero,profile_zero hq.1] at hy₀
      linarith
    exact he
  -- A minimum strictly before b would give a positive local minimum of χ
  -- strictly before the first one, via the continuous map t ↦ t²/2.
  have hby : b ≤ y := by
    by_contra! he
    obtain ⟨yD,hr,hd,_,_,_,_,hfirst⟩ := first_minimum hq
    have hD : b ≤ yD := by
      by_contra! ht
      exact (hp _ ⟨h₀.trans hr.le,ht⟩).ne' hd
    have heq : (√(2*y))^2/2 = y := by rw [sq_sqrt (by positivity)]; ring
    apply hfirst (√(2*y)) ⟨by positivity, sqrt_lt_sqrt (by positivity) (by linarith)⟩
    have ht : ContinuousAt (fun t : ℝ => t^2/2) (√(2*y)) := by fun_prop
    have hs : Icc (0:ℝ) x ∈ 𝓝 ((√(2*y))^2/2) := by
      rw [heq]
      exact Icc_mem_nhds hypos (he.trans_le h)
    filter_upwards [ht.preimage_mem_nhds hs] with t hmem
    change chi q (√(2*y)) ≤ chi q t
    rw [chi_from_H,chi_from_H q t,heq]
    exact hmin _ hmem
  exact (after_min hq hy hmin).trans
    (mul_nonpos_of_nonneg_of_nonpos hy₀.le (by linarith [hx.2]))

private theorem cap {T C : ℝ} (ht : 0 < t) (hT : √(17/2) < T)
    (hC : 0 ≤ C) (hC' : C < 4/5) :
    min (t-T) C / t ≤ C/(T+C) ∧ C/(T+C) < lam := by
  have h₀ : 2.91 < T := lt_trans (by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 17/2 by norm_num),sqrt_nonneg ((17:ℝ)/2)]) hT
  have h₁ : 0 < T+C := by linarith
  constructor
  · rw [div_le_div_iff₀ ht h₁]
    rcases le_total (t-T) C with hh|hh
    · rw [min_eq_left hh]
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ T by linarith)]
    rw [min_eq_right hh]
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  rw [lam,div_lt_div_iff₀ h₁ (by positivity)]
  have hs : √21 < 4.59 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 21 by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hs.le hC]

theorem chi_cap (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : rho q ≤ t) : chi q t ≤ lam := by
  obtain ⟨R,hR,he,hf,-⟩ := slope_first hq
  have hr := slope_first_bound hq ((sq_nonneg _).trans_lt hR) he hf
  obtain ⟨hθ,hθ'⟩ := theta_range hq
  have h₀ : 0 < (1-theta q)*(2+5*theta q) := mul_pos (by linarith) (by positivity)
  have h₁ : 13/2 < 16 / ((1-theta q)*(2+5*theta q)) := by
    rw [lt_div_iff₀ h₀]
    nlinarith [sq_nonneg (theta q - 3/10)]
  let T := √(R+2)
  have hT : √(17/2) < T := sqrt_lt_sqrt (by norm_num) (by linarith)
  have hp : ∀ z ∈ Ico 0 (R/2), 0 < D q z :=
    fun z hz => mul_pos two_pos (hf _ ⟨mul_nonneg zero_le_two hz.1,by linarith [hz.2]⟩)
  have hr₀ := (first_zero hq).1
  have ht₀ := hr₀.trans_le ht
  have hT₀ : 0 < T := (sqrt_pos.mpr (by norm_num : (0:ℝ)<17/2)).trans hT
  have hT₂ : T^2 = R+2 := sq_sqrt (by linarith)
  have hh (v : ℝ) (hv : v ∈ Icc (rho q) T) : chi q v ≤ 0 := by
    have hv₀ := hr₀.trans_le hv.1
    have hsq := pow_le_pow_left₀ hr₀.le hv.1 2
    have hsq' := pow_le_pow_left₀ hv₀.le hv.2 2
    have hw := H_through_min hq (by linarith : rho q^2/2 < R/2) hp
      (x := v^2/2) ⟨by linarith,by linarith⟩
    rwa [H,mul_div_cancel₀ _ two_ne_zero,profile,sqrt_sq hv₀.le] at hw
  rcases le_total t T with hu|hu
  · exact (hh t ⟨ht,hu⟩).trans lam_pos.le
  have hd₀ := chi_mul_lipschitz hq t T
  rw [abs_of_nonneg (sub_nonneg.mpr hu)] at hd₀
  have hw := (le_abs_self _).trans hd₀
  have hz := mul_nonpos_of_nonneg_of_nonpos hT₀.le (hh T ⟨by nlinarith,le_rfl⟩)
  have hC := chi_mul_bound hq t
  have hl := cap ht₀ hT ((abs_nonneg _).trans hC) (standard_zero_bound hq)
  apply le_trans _ (hl.1.trans hl.2.le)
  rw [le_div_iff₀ ht₀,mul_comm]
  exact le_min (by linarith) ((le_abs_self _).trans hC)

end Lp.Arc.Fourier
end

#print axioms Lp.Arc.Fourier.H_through_min
#print axioms Lp.Arc.Fourier.chi_cap

