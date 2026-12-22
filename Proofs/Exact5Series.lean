import Mathlib.Analysis.Analytic.IsolatedZeros
import PhiAnalytic
import Restore5Weights

/-! The explicit remainder estimates at 1298–1303 and the two endpoint
limits of the ratio of the Beta densities at 1461–1463. -/
noncomputable section
open Real Set Filter Topology
namespace Lp.Overlap.Manuscript
open LocalPhi
variable {q : ℝ}

private theorem analytic_slope {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) :
    AnalyticAt ℝ (dslope g 0) 0 := by
  obtain ⟨p,hp⟩ := hg
  exact ⟨_,hp.has_fpower_series_dslope_fslope⟩

private theorem factored_order {f H : ℝ → ℝ} {n : ℕ} (hH : AnalyticAt ℝ H 0)
    (he : ∀ᶠ z in 𝓝 (0:ℝ), f z = z^n * H (z^2)) :
    Asymptotics.IsBigO (𝓝 0) f (fun z => z^n) := by
  have ht : Tendsto (fun z : ℝ => z^2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0:ℝ))).pow 2).tendsto
  apply Asymptotics.IsBigO.of_bound (‖H 0‖+1)
  filter_upwards [he,ht.eventually (hH.continuousAt.norm.eventually
    (gt_mem_nhds (lt_add_one ‖H 0‖)))] with z hz hb
  rw [hz,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt hb) (norm_nonneg _)

theorem minus_series_order (q : ℝ) :
    Asymptotics.IsBigO (𝓝 0) (fun z => minus q z - b q*q*z*(1+Acoef q*z^2/2))
      (fun z => z^5) := by
  obtain ⟨g,hg,he⟩ := minus_factor q
  obtain ⟨h₀,h₁,_⟩ := factor_origin hg he
  apply factored_order (analytic_slope (analytic_slope hg))
  filter_upwards [he] with z hz
  have h := sub_smul_dslope g 0 (z^2)
  have k := sub_smul_dslope (dslope g 0) 0 (z^2)
  rw [sub_zero,smul_eq_mul] at h
  rw [sub_zero,smul_eq_mul,dslope_same,h₁] at k
  rw [hz,← h₀]
  linarith only [congrArg (fun t => z*t) h,congrArg (fun t => z^3*t) k]

/-- A remainder of order n+2 whose factor z^n has been removed has
zero constant term. Apply this with n=3 for v and n=2 for u and X−u. -/
theorem remainder_origin {f H : ℝ → ℝ} (n : ℕ) (hH : ContinuousAt H 0)
    (ho : Asymptotics.IsBigO (𝓝 0) f (fun z => z^(n+2)))
    (he : ∀ᶠ z in 𝓝 (0:ℝ), z ≠ 0 → f z = z^n * H (z^2)) :
    H 0 = 0 := by
  obtain ⟨C,hC⟩ := ho.bound
  have ht : Tendsto (fun z : ℝ => z^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuousAt_id (x := (0:ℝ))).pow 2).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  have hu : Tendsto (fun z : ℝ => H (z^2)) (𝓝[>] 0) (𝓝 (H 0)) :=
    hH.tendsto.comp ht
  have hv : Tendsto (fun z : ℝ => C * ‖z^2‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.norm.const_mul C
  have hh : ‖H 0‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto hu.norm hv ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hC,
      mem_nhdsWithin_of_mem_nhds he] with z hz h₁ h₂
    have hp : 0 < z := hz
    rw [h₂ hp.ne',norm_mul,pow_add,norm_mul,mul_left_comm C] at h₁
    exact le_of_mul_le_mul_left h₁ (norm_pos_iff.mpr (pow_pos hp n).ne')
  exact norm_le_zero_iff.mp hh

/-- Here t=z². Factoring u as t H(t) also factors X-u as t² times
the analytic slope of the difference A/(1-t)-H(t). -/
theorem stretch_series (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ H : ℝ → ℝ, AnalyticAt ℝ H 0 ∧ H 0 = Acoef q ∧
      ∀ᶠ z in 𝓝 (0:ℝ), z ≠ 0 → stretch q z = z^2*H (z^2) := by
  obtain ⟨g,hg,he⟩ := minus_factor q
  have h₀ := (factor_origin hg he).1
  let R := fun t => dslope g 0 t - Acoef q*g 0/2
  have hR : ContinuousAt R 0 :=
    (analytic_slope hg).continuousAt.sub continuousAt_const
  have h₁ : deriv g 0 = Acoef q*g 0/2 := by
    have hrem : R 0 = 0 := by
      refine remainder_origin 3 hR (minus_series_order q) ?_
      filter_upwards [he] with z hz
      intro _
      have h := sub_smul_dslope g 0 (z^2)
      rw [sub_zero,smul_eq_mul] at h
      dsimp only [R]
      rw [hz,← h₀]
      linarith only [congrArg (fun t => z*t) h]
    simpa [R,dslope_same,sub_eq_zero] using hrem
  have hp : 0 < g 0 := by rw [h₀]; unfold b; have := hq.1; positivity
  let H := fun t : ℝ => 2*deriv g t/g t
  have ha : AnalyticAt ℝ H 0 := (analyticAt_const.mul hg.deriv).div hg hp.ne'
  have hh : H 0 = Acoef q := by
    rw [show H 0 = 2*deriv g 0/g 0 from rfl,h₁]
    field_simp
  have ht : Tendsto (fun z : ℝ => z^2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0:ℝ))).pow 2).tendsto
  refine ⟨H,ha,hh,?_⟩
  filter_upwards [he,factor_first hg he,ht.eventually
    (hg.continuousAt.eventually (lt_mem_nhds hp))] with z hz hd h
  intro hn
  have hp' : 0 < g (z^2) := h
  dsimp only [H]
  rw [stretch,if_neg hn,hz,hd,tDeriv]
  field_simp
  ring

theorem stretch_series_order (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Asymptotics.IsBigO (𝓝 0) (fun z => stretch q z - Acoef q*z^2) (fun z => z^4) ∧
    Asymptotics.IsBigO (𝓝 0) (fun z => Xcoord q z - stretch q z) (fun z => z^4) := by
  obtain ⟨H,ha,hh,he⟩ := stretch_series hq
  let G := fun t : ℝ => Acoef q/(1-t)-H t
  have hg : AnalyticAt ℝ G 0 := by unfold G; fun_prop (disch := norm_num)
  have h₀ : G 0 = 0 := by simp [G,hh]
  constructor
  · apply factored_order (analytic_slope ha)
    filter_upwards [he] with z hz
    by_cases hn : z = 0
    · simp [hn,stretch]
    have h := sub_smul_dslope H 0 (z^2)
    rw [sub_zero,smul_eq_mul,hh] at h
    rw [hz hn]
    linarith only [congrArg (fun t => z^2*t) h]
  apply factored_order (analytic_slope hg)
  filter_upwards [he] with z hz
  by_cases hn : z = 0
  · simp [hn,Xcoord,stretch]
  have h := sub_smul_dslope G 0 (z^2)
  rw [sub_zero,smul_eq_mul,h₀,sub_zero] at h
  rw [Xcoord,hz hn,show z^4 = z^2*z^2 by ring,mul_assoc, h]
  dsimp only [G]
  ring

variable {x : ℝ}

def shape (x : ℝ) := x*(1-x)^2
def level (q : ℝ) := ((1-2*q)/(2*mass q))^(q⁻¹)

theorem shape_cont : Continuous shape := by unfold shape; fun_prop

theorem shape_slope (x : ℝ) : deriv shape x = (1-x)*(1-3*x) := by
  have hd := (hasDerivAt_id' x).mul (((hasDerivAt_id' x).const_sub 1).pow 2)
  rw [show deriv shape x = _ from hd.deriv]
  simp only [Pi.pow_apply]
  ring

theorem shape_incr : StrictMonoOn shape (Icc 0 (1/3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) shape_cont.continuousOn
  rw [interior_Icc]
  intro x hx
  rw [shape_slope]
  exact mul_pos (by linarith [hx.2]) (by linarith [hx.2])

theorem shape_decr : StrictAntiOn shape (Icc (1/3) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) shape_cont.continuousOn
  rw [interior_Icc]
  intro x hx
  rw [shape_slope]
  exact mul_neg_of_pos_of_neg (by linarith [hx.2]) (by linarith [hx.1])

theorem level_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) : 0 < level q :=
  Real.rpow_pos_of_pos (div_pos (by linarith [hq.2]) (mul_pos two_pos (mass_pos hq))) _

theorem shape_identity (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1) :
    signedDensity q x*(shape x)^q =
      reference q x*((level q)^q-(shape x)^q) := by
  have hp := sub_pos.mpr hx.2
  have hm := mass_pos hq
  have he : (level q)^q = (1-2*q)/(2*mass q) :=
    Real.rpow_inv_rpow (div_nonneg (by linarith [hq.2]) (by positivity)) hq.1.ne'
  rw [he,signedDensity,sub_mul,mul_sub]
  congr 1
  rw [density,weight,shape,Real.mul_rpow hx.1.le (sq_nonneg _),
    ← Real.rpow_natCast_mul hp.le 2,show (↑(2:ℕ):ℝ)*q = 2*q by norm_num,
    show -2*q = -(2*q) by ring,Real.rpow_neg hp.le,Real.rpow_neg hx.1.le,reference]
  have hu := Real.rpow_pos_of_pos hx.1 q
  have hv := Real.rpow_pos_of_pos hp (2*q)
  field_simp

theorem density_ratio (hq : q ∈ Ioo (0:ℝ) (1/2)) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    density q x / reference q x = (level q)^q / (shape x)^q := by
  have h₁ : 0 < reference q x := mul_pos (mul_pos two_pos (mass_pos hq)) (sub_pos.mpr hx.2)
  have h₂ := Real.rpow_pos_of_pos (show 0 < shape x from
    mul_pos hx.1 (sq_pos_of_pos (sub_pos.mpr hx.2))) q
  have he := shape_identity hq hx
  rw [signedDensity] at he
  rw [div_eq_div_iff h₁.ne' h₂.ne']
  linarith only [he]

theorem ratio_monotone (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictAntiOn (fun x => density q x / reference q x) (Ioc 0 (1/3)) ∧
    StrictMonoOn (fun x => density q x / reference q x) (Ico (1/3) 1) := by
  have hp (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < shape x :=
    mul_pos hx.1 (sq_pos_of_pos (sub_pos.mpr hx.2))
  have hm := Real.rpow_pos_of_pos (level_pos hq) q
  constructor
  · intro x hx y hy h
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
    have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1,by linarith [hy.2]⟩
    simp only [density_ratio hq hx',density_ratio hq hy']
    exact div_lt_div_of_pos_left hm (Real.rpow_pos_of_pos (hp x hx') q)
      (Real.rpow_lt_rpow (hp x hx').le
        (shape_incr (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hy) h) hq.1)
  intro x hx y hy h
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
  have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hy.1],hy.2⟩
  simp only [density_ratio hq hx',density_ratio hq hy']
  exact div_lt_div_of_pos_left hm (Real.rpow_pos_of_pos (hp y hy') q)
    (Real.rpow_lt_rpow (hp y hy').le
      (shape_decr (Ico_subset_Icc_self hx) (Ico_subset_Icc_self hy) h) hq.1)

theorem ratio_ends (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Tendsto (fun x => density q x / reference q x) (𝓝[>] 0) atTop ∧
    Tendsto (fun x => density q x / reference q x) (𝓝[<] 1) atTop := by
  have hh (a : ℝ) (F : Filter ℝ) (hf : F ≤ 𝓝 a)
      (hs : shape a = 0) (hi : ∀ᶠ x in F, x ∈ Ioo (0:ℝ) 1) :
      Tendsto (fun x => density q x / reference q x) F atTop := by
    refine tendsto_atTop.2 fun M => ?_
    have ht : Tendsto (fun x => M * (shape x)^q) F (𝓝 0) := by
      have hc : Continuous (fun x => M * (shape x)^q) :=
        continuous_const.mul ((Real.continuous_rpow_const hq.1.le).comp shape_cont)
      simpa only [hs,Real.zero_rpow hq.1.ne',mul_zero] using (hc.tendsto a).mono_left hf
    filter_upwards [hi,ht.eventually (gt_mem_nhds (Real.rpow_pos_of_pos (level_pos hq) q))]
      with x hx h
    have hp : 0 < shape x := mul_pos hx.1 (sq_pos_of_pos (sub_pos.mpr hx.2))
    rw [density_ratio hq hx,le_div_iff₀ (Real.rpow_pos_of_pos hp q)]
    exact le_of_lt h
  constructor
  · apply hh 0 _ nhdsWithin_le_nhds (by simp [shape])
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x hx hy
    exact ⟨hx,hy⟩
  apply hh 1 _ nhdsWithin_le_nhds (by simp [shape])
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x hx hy
  exact ⟨hy,hx⟩

end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.minus_series_order
#print axioms Lp.Overlap.Manuscript.stretch_series_order
#print axioms Lp.Overlap.Manuscript.ratio_monotone
#print axioms Lp.Overlap.Manuscript.ratio_ends
