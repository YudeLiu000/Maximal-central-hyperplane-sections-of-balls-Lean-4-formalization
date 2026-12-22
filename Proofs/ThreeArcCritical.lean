import ArcRegular
import ExactSign
import AreaDef
import Restore5Inputs
import ThreeFormula

/-! §1 and §5. Return from F(t) to Aₚ(νₛ) in the original variable
s=t². The integral data below are proved for the specific beta averages. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Arc

variable {f : ℝ → ℝ} {x p s : ℝ}

/-- Integral representation specialized to the actual three-dimensional arc. -/
theorem three_integral_data (hp : 2 < p) :
    IntegralData (fun s => sectionVol p (arc 3 s)) p
      (Overlap.U (1/p)) (Overlap.V (1/p)) (Overlap.prefactor p) :=
  ⟨hp,norm_pos 3 hp,cont le_rfl hp,stationary le_rfl hp,
    fun _ ht => Overlap.prefactor_pos hp ht.1,fun _ ht => Overlap.prefactor_diff hp ht.1,
    fun _ ht => Overlap.three_formula hp ht.1,Overlap.density_integrable hp⟩

/-- Lemma signcondition for the manuscript's functions. Only the interval
property is assumed in addition to the exponent and the critical point. -/
theorem three_signcondition (hp : 2 < p)
    (hint : OrdConnected {r : ℝ | 0 < r ∧ Overlap.V (1/p) r < Overlap.U (1/p) r})
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hz : deriv (normalized (fun s => sectionVol p (arc 3 s))) t = 0) :
    0 < deriv (deriv (normalized (fun s => sectionVol p (arc 3 s)))) t := by
  have hq := Overlap.reciprocal hp
  obtain ⟨hu,hv,_⟩ := Overlap.beta_averages hq
  exact critical_of_positive_interval (Overlap.b_gt (by linarith [hq.2] : 1/p < 1))
    (fun _ hr => Overlap.V_positive hq (le_of_lt hr))
    (fun _ hr => Overlap.U_vanish hq.1 hq.2 hr)
    ((hu.sub hv).mono Ioi_subset_Ici_self) (three_integral_data hp) hint ht hz

private theorem normalized_deriv_sqrt (hd : DifferentiableAt ℝ f x) (hx : 0 < x) :
    deriv (normalized f) (√x) = deriv f x * (2*√x) / f 0 := by
  have h := hd.hasDerivAt.comp_of_eq (√x) ((hasDerivAt_id' _).fun_pow 2)
    (sq_sqrt hx.le).symm
  apply ((h.div_const (f 0)).congr_deriv ?_).deriv
  norm_num

theorem critical_iff_sqrt (hp : 2 < p) (hs : 0 < s) :
    deriv (normalized (fun x => sectionVol p (arc 3 x))) (√s) = 0 ↔
      deriv (fun x => sectionVol p (arc 3 x)) s = 0 := by
  have hi := (norm_pos 3 hp).ne'
  have hd := (arc_derivative (by decide : 2 ≤ 3) hp hs).differentiableAt
  rw [normalized_deriv_sqrt hd hs]
  simp only [div_eq_zero_iff,mul_eq_zero,hi,(sqrt_pos.mpr hs).ne',two_ne_zero,or_false]

theorem original_positive (hp : 2 < p) (hs : s ∈ Ioo (0:ℝ) 1)
    (hz : deriv (fun x => sectionVol p (arc 3 x)) s = 0) :
    0 < deriv (deriv (fun x => sectionVol p (arc 3 x))) s := by
  let f := fun x => sectionVol p (arc 3 x)
  have hi : 0 < f 0 := norm_pos 3 hp
  have ht : √s ∈ Ioo (0:ℝ) 1 :=
    ⟨sqrt_pos.mpr hs.1,(Real.sqrt_lt' zero_lt_one).mpr (by simpa using hs.2)⟩
  have hz' : deriv (normalized f) (√s) = 0 := (critical_iff_sqrt hp hs.1).mpr hz
  have ho := Overlap.Manuscript.unconditionalOverlapData (Overlap.reciprocal hp)
  have hF : 0 < deriv (deriv (normalized f)) (√s) :=
    three_signcondition hp (positive_ordConnected ho) ht hz'
  have hh : deriv f =ᶠ[𝓝 s] fun x => deriv (normalized f) (√x) * f 0 / (2*√x) := by
    filter_upwards [Ioi_mem_nhds hs.1] with x hx
    have hd : DifferentiableAt ℝ f x :=
      (arc_derivative (by decide : 2 ≤ 3) hp hx).differentiableAt
    have ht' := sqrt_pos.mpr (mem_Ioi.mp hx)
    rw [normalized_deriv_sqrt hd hx,div_mul_cancel₀ _ hi.ne',mul_div_cancel_right₀ _ (by positivity)]
  have h₁ := Real.hasDerivAt_sqrt hs.1.ne'
  have h₂ := (differentiableAt_of_deriv_ne_zero hF.ne').hasDerivAt.comp s
    (h := fun x => √x) h₁
  have h₃ := (h₂.mul_const (f 0)).fun_div (h₁.const_mul 2)
    (mul_pos two_pos ht.1).ne'
  change 0 < deriv (deriv f) s
  rw [hh.deriv_eq]
  rw [show deriv (fun x => deriv (normalized f) (√x)*f 0/(2*√x)) s = _ from h₃.deriv]
  dsimp only [Function.comp_apply]
  rw [hz',zero_mul,zero_mul,sub_zero]
  have ht₀ := ht.1
  positivity

theorem original_minimum (hp : 2 < p) (hs : s ∈ Ioo (0:ℝ) 1)
    (hz : deriv (fun x => sectionVol p (arc 3 x)) s = 0) :
    CriticalMinimum (fun x => sectionVol p (arc 3 x)) s :=
  criticalMinimum ((cont_by_density (by decide : 2 ≤ 3) hp).mono
    Icc_subset_Ici_self) (fun _ hi => original_positive hp hi) hs hz

theorem area_minimum (hp : 2 < p) (hs : s ∈ Ioo (0:ℝ) 1)
    (hz : deriv (fun x => Introduction.A p (arc 3 x)) s = 0) :
    CriticalMinimum (fun x => Introduction.A p (arc 3 x)) s := by
  let f := fun x => sectionVol p (arc 3 x)
  let d := (volume (ballP (3-1) p)).toReal
  have hd : 0 < d := ballVolume_pos _ (by linarith)
  have h₁ : deriv (fun x => f x/d) = fun x => deriv f x/d := by
    funext x
    rw [deriv_div_const]
  refine criticalMinimum (((cont_by_density (by decide : 2 ≤ 3) hp).mono
    Icc_subset_Ici_self).div_const d) ?_ hs hz
  intro y hy
  change deriv (fun x => f x/d) y = 0 → 0 < deriv (deriv (fun x => f x/d)) y
  rw [h₁,deriv_div_const]
  intro hzero
  have h' : deriv f y = 0 := (div_eq_zero_iff.mp hzero).resolve_right hd.ne'
  exact div_pos (original_positive hp hy h') hd

theorem three_critical (hp : 2 < p) (hs : s ∈ Ioo (0:ℝ) 1)
    (hz : deriv (fun x => Introduction.A p (arc 3 x)) s = 0) :
    IsLocalMin (fun x => Introduction.A p (arc 3 x)) s ∧
    (∀ᶠ y in 𝓝[≠] s, Introduction.A p (arc 3 s) < Introduction.A p (arc 3 y)) ∧
    (∀ y ∈ Icc (0:ℝ) 1, y ≠ s → Introduction.A p (arc 3 s) < Introduction.A p (arc 3 y)) := by
  have h := area_minimum hp hs hz
  refine ⟨?_,h.nearby,h.least⟩
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with y hy
  rcases eq_or_ne y s with rfl|he
  · exact le_rfl
  exact (h.least y hy he).le


/-- An interior global maximum of the original section would be
critical for Aₚ(νₛ), hence strictly below its value at s=0. -/
theorem three_excludes_endpoint_max (hp : 2 < p) {s : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1)
    (hmax : ∀ y ∈ Icc (0:ℝ) 1, sectionVol p (arc 3 y) ≤ sectionVol p (arc 3 s)) : False := by
  have hd : 0 < (volume (ballP (3-1) p)).toReal := ballVolume_pos _ (by linarith)
  have hm : IsMaxOn (fun x => Introduction.A p (arc 3 x)) (Icc 0 1) s :=
    isMaxOn_iff.mpr (fun y hy => div_le_div_of_nonneg_right (hmax y hy) hd.le)
  have hz := (hm.isLocalMax (Icc_mem_nhds hs.1 hs.2)).deriv_eq_zero
  have hlo := (three_critical hp hs hz).2.2 0 (left_mem_Icc.mpr zero_le_one) hs.1.ne
  exact hlo.not_ge (isMaxOn_iff.mp hm 0 (left_mem_Icc.mpr zero_le_one))

theorem three_interior_original (hp : 2 < p) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    sectionVol p (arc 3 s) < max (sectionVol p (arc 3 0)) (sectionVol p (arc 3 1)) := by
  let f := fun x => sectionVol p (arc 3 x)
  have e := three_integral_data hp
  have h := Overlap.Manuscript.unconditionalOverlapData (Overlap.reciprocal hp)
  have hmin : ∀ x ∈ Ioo (0:ℝ) 1, deriv (normalized f) x = 0 →
      CriticalMinimum (normalized f) x :=
    fun _ hx hz => criticalMinimum e.cont
      (fun _ ht => three_signcondition hp (positive_ordConnected h) ht) hx hz
  have ht : Real.sqrt s ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hs.1, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hs.2)⟩
  have hlt := endpoint_after_minima e.cont hmin ht
  simp only [normalized, Real.sq_sqrt hs.1.le, zero_pow (by decide : 2 ≠ 0), one_pow] at hlt
  rcases lt_max_iff.mp hlt with h₀ | h₁
  · exact ((div_lt_div_iff_of_pos_right e.norm_pos).mp h₀).trans_le (le_max_left _ _)
  · exact ((div_lt_div_iff_of_pos_right e.norm_pos).mp h₁).trans_le (le_max_right _ _)

end Lp.Arc
end

#print axioms Lp.Arc.three_excludes_endpoint_max
