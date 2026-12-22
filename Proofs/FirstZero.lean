import LobeFoundation

/-! §4.1 Existence of the first zero via the first-contact argument and the reciprocal inequality. -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers
variable {q : ℝ}

namespace LobeFamily.FirstContact

private theorem nonpositive (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ t : ℝ, 0 ≤ t ∧ chi q t ≤ 0 := by
  letI := probability hq
  by_contra! hn
  have hp (x : ℝ) (_ : 0 ≤ x) : 0 < H q x := hn _ (sqrt_nonneg _)
  have hd (x : ℝ) (hx : 0 ≤ x) : 0 < D q x := by
    rw [D_expectation hq]
    have hi : Integrable (fun v => H q (v^2*x)) (law q) := by
      simpa only [familyJet,pow_zero,one_mul] using jet_int hq 0 x
    have hs : ∀ᵐ v ∂law q, 0 < H q (v^2*x) :=
      Eventually.of_forall fun v => hp _ (mul_nonneg (sq_nonneg _) hx)
    apply (integral_pos_iff_support_of_nonneg_ae (hs.mono fun _ e => e.le) hi).mpr
    exact (show 0 < (law q) Set.univ by simp).trans_le (measure_mono_ae (hs.mono fun _ e _ => e.ne'))
  have h₀ : H q 0 = 1 := by simp [H,profile_zero hq.1]
  have d₀ : D q 0 = 1 := by simp [D,profileSlope_zero hq]
  let μ := ∫ v, v^2 ∂law q
  have hvint : Integrable (fun v : ℝ => v^2) (law q) :=
    (integrable_const (1:ℝ)).mono' (by fun_prop) ((law_range hq).mono fun v hv => by
      rw [Real.norm_of_nonneg (sq_nonneg v)]
      exact pow_le_one₀ hv.1.le hv.2.le)
  have hm : 0 ≤ μ := integral_nonneg fun v => sq_nonneg v
  have hc : 0 < 1-μ := by
    have hs : ∀ᵐ v ∂law q, 0 < 1-v^2 := (law_range hq).mono fun _ hv =>
      sub_pos.mpr (pow_lt_one₀ hv.1.le hv.2 (by decide))
    have hi : Integrable (fun v => 1-v^2) (law q) := (integrable_const _).sub hvint
    have he : 0 < ∫ v, 1-v^2 ∂law q := by
      apply (integral_pos_iff_support_of_nonneg_ae (hs.mono fun _ e => e.le) hi).mpr
      exact (show 0 < (law q) Set.univ by simp).trans_le (measure_mono_ae (hs.mono fun _ e _ => e.ne'))
    simpa [integral_sub (integrable_const _) hvint,μ] using he
  have hmono : AntitoneOn (H q) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (jet_cont_bound hq 0).1.continuousOn
      (f' := fun x => -D q x)
    · intro t ht
      simpa only [familyJet,D_expectation hq] using (H_deriv hq (interior_subset ht : t ∈ Ici (0:ℝ))).mono interior_subset
    exact fun t ht => neg_nonpos.mpr (hd t (interior_subset ht)).le
  have hh (x : ℝ) (hx : 0 ≤ x) : 0 < h q 0 x := by
    rw [h_H hq]; exact div_pos (hd _ hx) (hp _ hx)
  have hb (x : ℝ) (hx : 0 ≤ x) : (1-μ)*(h q 0 x)^2 ≤ h₁ q 0 x := by
    have hmon := (on_first_lobe hq (m:=0) (R:=x+1) (fun t ht => hp t ht.1)).2.1.monotoneOn
    have hi : Integrable (fun v => H q (v^2*x)) (law q) := by
      simpa only [familyJet,pow_zero,one_mul] using jet_int hq 0 x
    have hi' : Integrable (fun v : ℝ => v^2*H q (v^2*x)) (law q) :=
      hi.norm.mono' (hvint.aestronglyMeasurable.mul hi.aestronglyMeasurable)
        ((law_range hq).mono fun v hv => by
          rw [norm_mul,Real.norm_of_nonneg (sq_nonneg v)]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hv.1.le hv.2.le))
    have hj : Integrable (fun v => v^2*D q (v^2*x)) (law q) := by
      simpa only [jet_one hq,pow_one] using jet_int hq 1 x
    have hc₁ : (∫ v, v^2*H q (v^2*x) ∂law q) ≤ μ * D q x := by
      have hu := integral_mono_ae (hi'.sub (hi.const_mul μ))
        ((hvint.sub (integrable_const μ)).mul_const (H q (μ*x))) (by
          filter_upwards with v
          simp only [Pi.sub_apply]
          rw [← sub_mul]
          rcases le_total (v^2) μ with hv|hv
          · exact mul_le_mul_of_nonpos_left (hmono (mul_nonneg (sq_nonneg v) hx)
              (mul_nonneg hm hx) (mul_le_mul_of_nonneg_right hv hx)) (sub_nonpos.mpr hv)
          exact mul_le_mul_of_nonneg_left (hmono (mul_nonneg hm hx)
            (mul_nonneg (sq_nonneg v) hx) (mul_le_mul_of_nonneg_right hv hx)) (sub_nonneg.mpr hv))
      simp only [Pi.sub_apply] at hu
      rw [integral_sub hi' (hi.const_mul μ),integral_const_mul,
        integral_mul_const,integral_sub hvint (integrable_const _),integral_const] at hu
      rw [D_expectation hq]
      simpa [μ,sub_nonpos] using hu
    have hc₂ : (∫ v, v^2*D q (v^2*x) ∂law q) ≤ h q 0 x * (μ * D q x) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hc₁ (hh _ hx).le)
      rw [← integral_const_mul]
      apply integral_mono_ae hj (hi'.const_mul _)
      filter_upwards [law_range hq] with v hv
      have hx' := mul_nonneg (sq_nonneg v) hx
      have hxv : v^2*x ≤ x := mul_le_of_le_one_left hx (pow_le_one₀ hv.1.le hv.2.le)
      have he := hmon ⟨hx',by linarith⟩ ⟨hx,by linarith⟩ hxv
      rw [h_H hq] at he
      rw [mul_left_comm (h q 0 x)]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hp _ hx')).mp he) (sq_nonneg _)
    have hf : familyJet q 2 x = (∫ v, v^2*D q (v^2*x) ∂law q) := by
      rw [familyJet]; simp_rw [jet_one hq,pow_one]
    rw [h₁,show 0+2=2 by rfl,hf]
    change _ ≤ _ - _ / H q x
    rw [le_sub_comm,div_le_iff₀ (hp _ hx)]
    refine hc₂.trans_eq ?_
    rw [h_H hq]
    have hp' := hp _ hx
    field_simp
    ring
  let R := (1-μ)⁻¹
  have hr : 0 < R := inv_pos.mpr hc
  let g := fun t => (h q 0 t)⁻¹ + (1-μ)*t
  have hg : AntitoneOn g (Icc 0 R) := by
    have hhc : ContinuousOn (h q 0) (Icc 0 R) :=
      (jet_cont_bound hq 1).1.continuousOn.div (jet_cont_bound hq 0).1.continuousOn
        (fun _ hx => (hp _ hx.1).ne')
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      ((hhc.inv₀ fun _ hx => (hh _ hx.1).ne').add (continuous_const.mul continuous_id').continuousOn)
      (f' := fun t => -(h₁ q 0 t)/(h q 0 t)^2 + (1-μ))
    · intro t ht
      rw [interior_Icc] at ht
      have hf := (first hq (m:=0) ht.1.le (hp _ ht.1.le)).hasDerivAt (Ici_mem_nhds ht.1)
      simpa only [Function.comp_def,mul_one] using
        ((hf.inv (hh _ ht.1.le).ne').add ((hasDerivAt_id' t).const_mul (1-μ))).hasDerivWithinAt
    intro t ht
    have ht' := (interior_subset ht : t ∈ Icc (0:ℝ) R).1
    rw [neg_div,add_comm,← sub_eq_add_neg,sub_nonpos,le_div_iff₀ (sq_pos_of_pos (hh _ ht'))]
    exact hb _ ht'
  have hf := hg (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  have he : (1-μ)*R=1 := mul_inv_cancel₀ hc.ne'
  have hzero : h q 0 0 = 1 := by rw [h_H hq,h₀,d₀,div_one]
  unfold g at hf
  rw [he,hzero,inv_one,mul_zero,add_zero] at hf
  linarith [inv_pos.mpr (hh _ hr.le)]

end LobeFamily.FirstContact

/-- The canonical first positive zero of the standardized characteristic function. -/
def rho (q : ℝ) := sInf {t : ℝ | 0 ≤ t ∧ chi q t ≤ 0}

theorem first_zero (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    0 < rho q ∧ chi q (rho q) = 0 ∧ ∀ t ∈ Ioo (0 : ℝ) (rho q), 0 < chi q t := by
  let S := {t : ℝ | 0 ≤ t ∧ chi q t ≤ 0}
  have hc : Continuous (chi q) := (standard_density hq.1).transform_cont
  have h0 : chi q 0 = 1 := (standard_density hq.1).transform_zero
  have hclosed : IsClosed S :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le hc continuous_const)

  obtain ⟨u,hu,hu'⟩ := LobeFamily.FirstContact.nonpositive hq
  have hleast : IsLeast S (rho q) :=
    hclosed.isLeast_csInf ⟨u,hu,hu'⟩ ⟨0,fun _ ht => ht.1⟩
  have hr : 0 < rho q := by
    refine lt_of_le_of_ne hleast.1.1 ?_
    intro he
    have h := hleast.1.2
    rw [← he, h0] at h
    norm_num at h
  have hp : ∀ t ∈ Ioo (0 : ℝ) (rho q), 0 < chi q t := by
    intro t ht
    exact lt_of_not_ge fun h => (hleast.2 (show t ∈ S from ⟨ht.1.le, h⟩)).not_gt ht.2
  refine ⟨hr, le_antisymm hleast.1.2 ?_, hp⟩
  by_contra! hn
  obtain ⟨t, ht, hz⟩ := intermediate_value_Ioo' hr.le hc.continuousOn
    (show (0 : ℝ) ∈ Ioo (chi q (rho q)) (chi q 0) from ⟨hn, by rw [h0]; norm_num⟩)
  exact (hp t ht).ne' hz

theorem first_zero_bound (hq : q ∈ Ioo (0 : ℝ) (1/2)) : 1 ≤ rho q ^ 2 / 2 :=
  cutoff_bound hq.1 (first_zero hq).2.1


theorem profile_pos (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hx : x ∈ Ico (0:ℝ) (rho q ^ 2)) :
    0 < profile q x := by
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, profile_zero hq.1]
    exact one_pos
  exact (first_zero hq).2.2 _ ⟨Real.sqrt_pos.mpr h, (Real.sqrt_lt h.le (first_zero hq).1.le).mpr hx.2⟩


namespace LobeFamily.FirstContact
theorem H_strict (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictMonoOn (h q 0) (Ico 0 (rho q^2/2)) ∧ StrictConvexOn ℝ (Ico 0 (rho q^2/2)) (h q 0) := by
  refine (on_first_lobe hq (m := 0) (R := rho q^2/2) ?_).2
  intro y hy
  exact profile_pos hq ⟨mul_nonneg zero_le_two hy.1,by linarith [hy.2]⟩


end LobeFamily.FirstContact
end Lp.Arc.Fourier
end

