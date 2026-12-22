import R93OddInverse
import Restore5Auxiliary

/-! Initial copy, 1295–1333. Factor δ first. Its analytic coefficient in the
square of v gives Φ by inversion. Compute the slope from the y equation. -/
noncomputable section
open Real Set Filter Topology
namespace Lp.Overlap.Manuscript
open LocalPhi
variable {q v x : ℝ}

theorem delta_analytic_inside (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : v ∈ Ioo (0:ℝ) 1) :
    AnalyticAt ℝ (delta q) v := by
  have hl := L_analytic hq hv
  exact analyticAt_const.sub ((analyticAt_id.mul hl.deriv).div hl (L_pos_unit hq hv).ne')

/-- Use the odd inverse z=v B(v²) at zero.  Since u=t H(t) and
δ=u/(1+u), its coefficient after removing v² is analytic in v². -/
theorem delta_coefficient (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ B : ℝ → ℝ, AnalyticAt ℝ B 0 ∧ B 0 = Acoef q / (b q*q)^2 ∧
      ∀ᶠ v in 𝓝 (0:ℝ), 0 < v → delta q v = v^2 * B (v^2) := by
  obtain ⟨g,hg,he⟩ := minus_factor q
  have h₀ := (factor_origin hg he).1
  have hpos : 0 < g 0 := by rw [h₀]; unfold b; have := hq.1; positivity
  obtain ⟨H,hH,hA,hU⟩ := stretch_series hq
  obtain ⟨B,hB,_,hL⟩ := L_odd_factor hq
  let G := fun t : ℝ => t * B t ^ 2
  have hG : AnalyticAt ℝ G 0 := by unfold G; fun_prop
  have hG₀ : G 0 = 0 := by simp [G]
  let T := fun t : ℝ => H t / (1 + t*H t) / (g t)^2
  have hT : AnalyticAt ℝ T 0 :=
    (hH.div (analyticAt_const.add (analyticAt_id.mul hH)) (by simp)).div
      (hg.pow 2) (sq_pos_of_pos hpos).ne'
  have hT' : AnalyticAt ℝ T (G 0) := by rw [hG₀]; exact hT
  refine ⟨T ∘ G,hT'.comp hG,by simp [T,hG₀,h₀,hA],?_⟩
  have ht : Tendsto (L q) (𝓝 0) (𝓝 0) := by
    simpa only [zero_L hq] using (L_cont hq.1 (by linarith [hq.2])).tendsto 0
  have hu : Tendsto (fun v => L q v ^ 2) (𝓝 0) (𝓝 0) := by simpa using ht.pow 2
  filter_upwards [gt_mem_nhds zero_lt_one, ht.eventually he, ht.eventually hU,
    hL, hu.eventually (hg.continuousAt.eventually (lt_mem_nhds hpos))]
    with v hv he' hu' hL' hp
  intro hv₀
  have hr : v ∈ Ioo (0:ℝ) 1 := ⟨hv₀,hv⟩
  have hz := (L_inside hq hr).1
  have hp' : 0 < g (L q v ^ 2) := hp
  have hv' := ((lower hq.1 (Ioo_subset_Icc_self hr)).2.1.symm.trans he')
  have hh : coord g ((L q v)^2) = v^2 := by rw [coord,← mul_pow,← hv']
  have hi : G (v^2) = (L q v)^2 := by rw [hL' hv₀.le,mul_pow]
  have hw := w_pos hq hr
  have hd : delta q v = stretch q (L q v)/(1+stretch q (L q v)) := by
    rw [stretch_transform hq hr,
      show 1+delta q v/w q v = 1/w q v by field_simp; unfold delta; ring]
    field_simp
  rw [Function.comp_apply,hi,hd,hu' hz.ne',← hh,coord]
  unfold T
  rw [mul_assoc, mul_div_cancel₀ _ (sq_pos_of_pos hp').ne', mul_div_assoc]

/-- The extension is even. Its quadratic factor is analytic in v at
every 0 ≤ v < 1, and is B(v²) in a neighborhood of zero. -/
theorem delta_even_series (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ D H B : ℝ → ℝ, AnalyticAt ℝ D 0 ∧ D 0 = 0 ∧
      (∀ u, D (-u) = D u) ∧ EqOn D (delta q) (Ioo 0 1) ∧
      AnalyticOnNhd ℝ H (Ico 0 1) ∧ (∀ u, D u = u^2 * H u) ∧
      AnalyticAt ℝ B 0 ∧ B 0 = Acoef q / (b q*q)^2 ∧
      (∀ᶠ u in 𝓝 (0:ℝ), H u = B (u^2)) := by
  obtain ⟨B,hB,h₀,he⟩ := delta_coefficient hq
  let H := fun v : ℝ => if v = 0 then B 0 else delta q |v| / v^2
  have hh : ∀ᶠ u in 𝓝 (0:ℝ), H u = B (u^2) := by
    have ht : Tendsto (fun u : ℝ => |u|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0:ℝ))
    filter_upwards [ht.eventually he] with u hu
    by_cases h : u = 0
    · simp [H,h]
    rw [show H u = _ from if_neg h,hu (abs_pos.mpr h),sq_abs,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 h)]
  have ha : AnalyticOnNhd ℝ H (Ico 0 1) := by
    intro v hv
    rcases hv.1.eq_or_lt with h|h
    · subst v
      let S := fun u : ℝ => u^2
      have hs : AnalyticAt ℝ S 0 := by unfold S; fun_prop
      have hb : AnalyticAt ℝ B (S 0) := by simpa [S] using hB
      exact (hb.comp hs).congr (show H =ᶠ[𝓝 0] B ∘ S from hh).symm
    have hd := delta_analytic_inside hq ⟨h,hv.2⟩
    apply (hd.div (analyticAt_id.pow 2) (sq_pos_of_pos h).ne').congr
    filter_upwards [lt_mem_nhds h] with u hu
    have hu' : 0 < u := hu
    simp [H,hu'.ne',abs_of_pos hu']
  refine ⟨fun u => u^2 * H u,H,B,?_,by simp,?_,?_,ha,fun _ => rfl,hB,h₀,hh⟩
  · exact (show AnalyticAt ℝ (fun t : ℝ => t^2) 0 by fun_prop).mul
      (ha _ (left_mem_Ico.mpr zero_lt_one))
  · intro u; simp [H]
  intro u hu
  change u^2 * H u = delta q u
  rw [show H u = delta q |u| / u^2 from if_neg hu.1.ne',
    abs_of_pos hu.1,mul_div_cancel₀ _ (sq_pos_of_pos hu.1).ne']

theorem delta_even_extension (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ D H : ℝ → ℝ, AnalyticAt ℝ D 0 ∧ D 0 = 0 ∧
      (∀ u, D (-u) = D u) ∧ EqOn D (delta q) (Ioo 0 1) ∧
      AnalyticOnNhd ℝ H (Ico 0 1) ∧ (∀ u, D u = u^2 * H u) := by
  obtain ⟨D,H,_,h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := delta_even_series hq
  exact ⟨D,H,h₁,h₂,h₃,h₄,h₅,h₆⟩

theorem delta_limit_exact (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Tendsto (delta q) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D,_,ha,h₀,_,he,_⟩ := delta_even_extension hq
  have ht := ha.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [h₀] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds zero_lt_one)] with v hv h using he ⟨hv,h⟩

/-- Divide the even extension of δ by v² before taking its reciprocal.
No derivative of this quotient is needed to evaluate Φ'(0). -/
theorem phi_from_delta (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧ F 0 = phi0 q ∧ EqOn F (Phi q) (Ici 0) := by
  obtain ⟨D,H,B,_,_,_,he,_,hD,hB,h₀,hh⟩ := delta_even_series hq
  have hp : 0 < B 0 := by
    rw [h₀]
    exact div_pos (Acoef_pos hq) (sq_pos_of_pos (by unfold b; have := hq.1; positivity))
  have hi : phi0 q = 1 / B 0 := by
    have he' : Dminus q 0 = b q*q := by
      simp only [Dminus,add_zero,sub_zero,one_rpow]
      rw [b,sub_eq_add_neg,Real.rpow_add two_pos,Real.rpow_one]
      ring
    rw [phi0_id hq,he',h₀,one_div,inv_div]
  let F := fun x => if 0 ≤ x then Phi q x else 1/B x
  have ha : AnalyticAt ℝ (fun x => 1/B x) 0 := analyticAt_const.div hB hp.ne'
  refine ⟨F,ha.congr ?_,by simp [F,Phi],fun _ hx => if_pos hx⟩
  have ht : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by simpa using continuous_sqrt.tendsto 0
  filter_upwards [ht.eventually hh,gt_mem_nhds zero_lt_one] with x hx h
  rcases lt_trichotomy x 0 with h'|rfl|h'
  · simp [F,not_le.mpr h']
  · simp [F,Phi,hi]
  have hr := sqrt_inside (show x ∈ Ioo (0:ℝ) 1 from ⟨h',h⟩)
  change 1/B x = F x
  rw [show F x = Phi q x from if_pos h'.le,Phi,if_neg h'.ne',← he hr,hD,hx,
    Real.sq_sqrt h'.le,← div_div,div_self h'.ne']

/-- Pass to the origin in the y-formula for Φ'. The limiting value c
is fixed by the differential equation for y. -/
theorem phi_slope_from_Y (hq : q ∈ Ioo (0:ℝ) (1/2))
    {F : ℝ → ℝ} (ha : AnalyticAt ℝ F 0) (he : EqOn F (Phi q) (Ici 0)) :
    2*deriv F 0 = 2-3*(cCoef q+betaCoef q) := by
  have hv : Tendsto (fun v : ℝ => v^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuousAt_id (x := (0:ℝ))).pow 2).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  have hd := delta_limit_exact hq
  have hl : Tendsto (L q) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_L hq] using ((L_cont hq.1 (by linarith [hq.2])).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hy : Tendsto (fun v => Y q (L q v)) (𝓝[>] 0) (𝓝 (cCoef q)) := by
    simpa only [Y_zero] using (Y_analytic hq).continuousAt.tendsto.comp hl
  have hw : Tendsto (w q) (𝓝[>] 0) (𝓝 1) := by
    simpa only [delta,sub_sub_cancel,sub_zero] using hd.const_sub 1
  have ha' := (ha.deriv.continuousAt.tendsto.comp hv).const_mul 2
  have hb := (((((hd.const_mul (betaCoef q)).const_add 1).mul hy).add
    (hw.const_mul (betaCoef q))).const_mul 3).const_sub 2
  simp only [mul_zero,add_zero,one_mul,mul_one] at hb
  refine tendsto_nhds_unique (ha'.congr' ?_) hb
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds zero_lt_one)] with v hv hv'
  have hv₀ : 0 < v := hv
  have he' : F =ᶠ[𝓝 (v^2)] Phi q := by
    filter_upwards [lt_mem_nhds (sq_pos_of_pos hv₀)] with x hx using he (show 0 < x from hx).le
  change 2*deriv F (v^2) = _
  rw [he'.deriv_eq]
  exact phi_Y hq ⟨hv₀,hv'⟩

theorem phi_series_exact (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧ F 0 = phi0 q ∧ HasDerivAt F (slope0 q) 0 ∧
      EqOn F (Phi q) (Ici 0) := by
  obtain ⟨F,ha,hf,he⟩ := phi_from_delta hq
  have hs : deriv F 0 = slope0 q := by
    linarith only [phi_slope_from_Y hq ha he,slope0_id hq]
  exact ⟨F,ha,hf,hs ▸ ha.differentiableAt.hasDerivAt,he⟩

theorem phi_full_exact (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ F : ℝ → ℝ, AnalyticOnNhd ℝ F (Ico 0 1) ∧ F 0 = phi0 q ∧
      HasDerivAt F (slope0 q) 0 ∧ EqOn F (Phi q) (Ici 0) := by
  obtain ⟨F,hf,h₀,hd,he⟩ := phi_series_exact hq
  refine ⟨F,?_,h₀,hd,he⟩
  intro x hx
  rcases hx.1.eq_or_lt with h|h
  · exact h ▸ hf
  apply (phi_analytic_inside hq ⟨h,hx.2⟩).congr
  filter_upwards [lt_mem_nhds h] with y hy
  exact (he (show 0 < y from hy).le).symm

end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.delta_even_extension
#print axioms Lp.Overlap.Manuscript.phi_slope_from_Y
#print axioms Lp.Overlap.Manuscript.phi_full_exact

