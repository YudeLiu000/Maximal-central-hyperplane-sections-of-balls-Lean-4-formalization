import Exact5Series
import Mathlib.Tactic.LinearCombination

/-! Initial copy, pp. 5.4, lines 1295–1353.
Use the auxiliary even function in the manuscript and its differential equation. -/
noncomputable section
open Real Set Filter Topology
namespace Lp.Overlap.Manuscript

variable {q z r x : ℝ}

def Y (q z : ℝ) := if z = 0 then cCoef q else (Xcoord q z - stretch q z)/(stretch q z)^2

theorem Y_zero (q : ℝ) : Y q 0 = cCoef q := if_pos rfl

theorem Y_even (q z : ℝ) : Y q (-z) = Y q z := by
  have hd : Dminus q (-z) = Dminus q z := by
    simp only [Dminus,sub_neg_eq_add,← sub_eq_add_neg]
    ring
  have hm : minus q (-z) = - minus q z := by
    simp only [minus,diff,sub_neg_eq_add,← sub_eq_add_neg]
    ring
  simp only [Y,Xcoord,stretch,neg_eq_zero,neg_sq,hd,hm,neg_mul,neg_div_neg_eq]

theorem auxiliary_eq (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : z ∈ Ioo (0:ℝ) 1) :
    Xcoord q z = stretch q z + (stretch q z)^2 * Y q z := by
  have hu := stretch_pos hq hz
  rw [Y,if_neg hz.1.ne',mul_div_cancel₀ _ (sq_pos_of_pos hu).ne']
  ring

theorem star_Y (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    wStar q r = 3*(1+betaCoef q*delta q r)*(w q r+delta q r*Y q (L q r)) := by
  have hd := (delta_range hq hr).1
  have hw := w_pos hq hr
  apply mul_left_cancel₀ hd.ne'
  rw [wStar_formula hq hr,auxiliary_eq hq (L_inside hq hr),stretch_transform hq hr]
  field_simp

theorem phi_Y (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    2*deriv (Phi q) (r^2) = 2-3*((1+betaCoef q*delta q r)*Y q (L q r)+betaCoef q*w q r) := by
  apply mul_right_cancel₀ (delta_range hq hr).1.ne'
  have h := phi_delta_identity hq hr
  rw [star_Y hq hr] at h
  unfold delta at h ⊢
  linarith only [h]

theorem X_derivative (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : z ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (Xcoord q) z ∧
    z * deriv (Xcoord q) z = 2*Xcoord q z + (5*cCoef q+2+3*betaCoef q)*(Xcoord q z)^2 := by
  have hx : 0 < 1-z^2 := sub_pos.mpr (pow_lt_one₀ hz.1.le hz.2 (by decide))
  have ha := Acoef_pos hq
  have h := (hasDerivAt_id' z).fun_pow 2
  have hd := (h.const_mul (Acoef q)).fun_div (h.const_sub 1) hx.ne'
  refine ⟨hd.differentiableAt,?_⟩
  rw [show deriv (Xcoord q) z = _ from hd.deriv,Xcoord,cCoef]
  simp only [Nat.cast_ofNat, Nat.reduceSub,pow_one,mul_one]
  field_simp
  ring

def Yflow (b c u y : ℝ) :=
  (5+6*u*y)*(c-y)-u*y*((3+3*b-4*c)*(1+u*y)+(1-c)*u*y)

/-- Recover the forward variable v from the inverse variable z. -/
theorem forward_inside (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : z ∈ Ioo (0:ℝ) 1) :
    minus q z ∈ Ioo (0:ℝ) 1 ∧ L q (minus q z) = z := by
  have hlt := minus_incr hq.1 (Ioo_subset_Icc_self hz) (right_mem_Icc.mpr zero_le_one) hz.2
  rw [minus_one hq.1] at hlt
  have hv : minus q z ∈ Ioo (0:ℝ) 1 := ⟨minus_pos hq hz,hlt⟩
  have h := lower hq.1 (Ioo_subset_Icc_self hv)
  exact ⟨hv,(minus_incr hq.1).injOn h.1 (Ioo_subset_Icc_self hz) h.2.1⟩

/-- Dot denotes v d/dv. Here z=L(v) and u=δ/w. -/
theorem dot_coordinates (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    r * deriv (L q) r = w q r * L q r ∧
    r * deriv (fun t => stretch q (L q t)) r / stretch q (L q r) =
      wStar q r / w q r - 1 := by
  have hw := w_pos hq hr
  have hd := (delta_range hq hr).1
  have h₀ := hr.1
  refine ⟨(div_mul_cancel₀ _ (L_pos_unit hq hr).ne').symm,?_⟩
  have he : (fun t => stretch q (L q t)) =ᶠ[𝓝 r] fun t => delta q t / (1 - delta q t) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    rw [stretch_transform hq ht, delta, sub_sub_cancel]
  have hden : 1-delta q r = w q r := by rw [delta,sub_sub_cancel]
  have dh := delta_deriv hq hr
  have h := dh.fun_div (dh.const_sub 1) (ne_of_eq_of_ne hden hw.ne')
  rw [he.deriv_eq,h.deriv,stretch_transform hq hr,hden]
  field_simp
  unfold delta
  ring

/-- Logarithmic derivative of u in z coordinates, transported by ż=w z. -/
theorem dot_stretch (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1) :
    w q r * (L q r * deriv (stretch q) (L q r)) =
      stretch q (L q r) * (wStar q r / w q r - 1) := by
  obtain ⟨hz,hu⟩ := dot_coordinates hq hr
  have h := ((stretch_deriv hq (L_inside hq hr)).1.hasDerivAt.comp r
    (inverse_slope hq hr).1.hasDerivAt)
  rw [show deriv (fun t => stretch q (L q t)) r = _ from h.deriv,
    div_eq_iff (stretch_pos hq (L_inside hq hr)).ne'] at hu
  rw [← mul_assoc,← hz]
  linarith only [hu]

/-- The uncollected equation in lines 1318–1319, with ẏ = w z y′(z). -/
theorem dot_Y_raw (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hy : DifferentiableAt ℝ (Y q) (L q r)) :
    let z := L q r
    let u := stretch q z
    let y := Y q z
    u*(w q r*(z*deriv (Y q) z)) =
      2*w q r*(1+u*y)*(1+u*(1+u*y)/Acoef q) -
      (1+2*u*y)*(wStar q r/w q r-1) := by
  have hz := L_inside hq hr
  have hs := (stretch_deriv hq hz).1
  have hf := (X_derivative hq hz).2
  have ht : Xcoord q =ᶠ[𝓝 (L q r)] fun t => stretch q t + (stretch q t)^2 * Y q t := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with t hu' using auxiliary_eq hq hu'
  have hh := (hs.hasDerivAt.add ((hs.hasDerivAt.fun_pow 2).mul hy.hasDerivAt)).congr_of_eventuallyEq ht
  rw [hh.deriv,auxiliary_eq hq hz, show 5*cCoef q+2+3*betaCoef q = 2/Acoef q by
    unfold cCoef;ring] at hf
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at hf
  dsimp only
  apply mul_left_cancel₀ (stretch_pos hq hz).ne'
  linear_combination (w q r)*hf - (1+2*stretch q (L q r)*Y q (L q r))*(dot_stretch hq hr)

theorem Y_equation (hq : q ∈ Ioo (0:ℝ) (1/2)) (hz : z ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (Y q) z ∧
    z * deriv (Y q) z = Yflow (betaCoef q) (cCoef q) (stretch q z) (Y q z) := by
  have hu := stretch_pos hq hz
  have hs := (stretch_deriv hq hz).1
  have hx := (X_derivative hq hz).1
  have hy : DifferentiableAt ℝ (Y q) z := by
    have he' : Y q =ᶠ[𝓝 z] fun t => (Xcoord q t - stretch q t)/(stretch q t)^2 := by
      filter_upwards [Ioi_mem_nhds hz.1] with t ht using if_neg (show 0 < t from ht).ne'
    exact ((hx.sub hs).div (hs.pow 2) (sq_pos_of_pos hu).ne').congr_of_eventuallyEq he'
  obtain ⟨hr,hz'⟩ := forward_inside hq hz
  have raw := dot_Y_raw hq hr (by rwa [hz'])
  have hw := w_pos hq hr
  have hb := stretch_transform hq hr
  rw [hz',eq_div_iff hw.ne'] at hb
  have hw' : w q (minus q z) = 1/(1+stretch q z) := by
    rw [eq_div_iff (by positivity)]
    unfold delta at hb
    linarith only [hb]
  dsimp only at raw
  rw [star_Y hq hr,hz',← hb,hw'] at raw
  have ha := Acoef_pos hq
  refine ⟨hy,?_⟩
  apply mul_left_cancel₀ (show stretch q z * (1/(1+stretch q z)) ≠ 0 by positivity)
  rw [mul_assoc (stretch q z) _ (z * deriv (Y q) z),raw]
  unfold Yflow cCoef
  field_simp
  ring

open LocalPhi

theorem Y_series (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ F H : ℝ → ℝ, AnalyticAt ℝ F 0 ∧ AnalyticAt ℝ H 0 ∧
      (∀ᶠ z in 𝓝 (0:ℝ), z ≠ 0 → F z = Y q z ∧ stretch q z = z^2*H (z^2)) := by
  obtain ⟨H,ha,_,he⟩ := stretch_series hq
  obtain ⟨hu,hX⟩ := stretch_series_order hq
  have hh : H 0 = Acoef q := by
    have h : ContinuousAt (fun t => H t - Acoef q) 0 :=
      ha.continuousAt.sub continuousAt_const
    apply sub_eq_zero.mp
    refine remainder_origin 2 h hu ?_
    filter_upwards [he] with z hz
    intro hn
    rw [hz hn]
    ring
  let G := fun t : ℝ => Acoef q/(1-t)-H t
  let F := fun t : ℝ => dslope G 0 t/(H t)^2
  have hp : 0 < H 0 := by rw [hh]; exact Acoef_pos hq
  have hG : AnalyticAt ℝ G 0 := by unfold G; fun_prop (disch := norm_num)
  have h₀ : G 0 = 0 := by
    refine remainder_origin 2 hG.continuousAt hX ?_
    filter_upwards [he] with z hz
    intro hn
    rw [hz hn,Xcoord]
    dsimp only [G]
    ring
  have hd : AnalyticAt ℝ (dslope G 0) 0 := by
    obtain ⟨p,hp⟩ := hG
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  have hf : AnalyticAt ℝ F 0 := hd.div (ha.pow 2) (sq_pos_of_pos hp).ne'
  have hf' : AnalyticAt ℝ F ((0:ℝ)^2) := by simpa using hf
  have ht : Tendsto (fun z : ℝ => z^2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0:ℝ))).pow 2).tendsto
  let Z := fun z : ℝ => z^2
  have hz : AnalyticAt ℝ Z 0 := by unfold Z; fun_prop
  change AnalyticAt ℝ F (Z 0) at hf'
  refine ⟨(fun z => F (z^2)),H,hf'.comp hz,ha,?_⟩
  filter_upwards [he,ht.eventually (ha.continuousAt.eventually (lt_mem_nhds hp)),
    ht.eventually (gt_mem_nhds zero_lt_one)] with z hz hh' hi
  intro hn
  have hp' : 0 < H (z^2) := hh'
  have hc : 0 < 1-z^2 := sub_pos.mpr hi
  refine ⟨?_,hz hn⟩
  have hk := sub_smul_dslope G 0 (z^2)
  rw [sub_zero,smul_eq_mul,h₀,sub_zero] at hk
  rw [show G (z^2) = Acoef q/(1-z^2)-H (z^2) from rfl] at hk
  rw [Y,if_neg hn,hz hn,Xcoord]
  dsimp only [F]
  field_simp at hk ⊢
  linarith only [hk]

theorem Y_analytic (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    AnalyticAt ℝ (Y q) 0 := by
  obtain ⟨F,H,hf,ha,he⟩ := Y_series hq
  have ht : Tendsto (fun z : ℝ => z^2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0:ℝ))).pow 2).tendsto
  have hl : Tendsto (fun z : ℝ => z*deriv F z) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mul hf.deriv.continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  have hu : Tendsto (fun z : ℝ => z^2*H (z^2)) (𝓝 0) (𝓝 0) := by
    simpa using ht.mul (ha.continuousAt.tendsto.comp ht)
  have hu' : ContinuousAt (fun z : ℝ => z^2*H (z^2)) 0 := by
    simpa [ContinuousAt] using hu
  let G := fun z : ℝ => Yflow (betaCoef q) (cCoef q) (z^2*H (z^2)) (F z)
  have hg : ContinuousAt G 0 := by
    have hf' := hf.continuousAt
    unfold G Yflow
    fun_prop
  have hr : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) :=
    hg.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun z => z*deriv F z) =ᶠ[𝓝[>] (0:ℝ)] G := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds zero_lt_one),mem_nhdsWithin_of_mem_nhds
      (eventually_eventually_nhds.mpr he)] with z hz hz' hi
    have hz₀ : 0 < z := hz
    have h : F =ᶠ[𝓝 z] Y q := by
      filter_upwards [hi,lt_mem_nhds hz₀] with t ht hp using (ht (ne_of_gt hp)).1
    have hs := hi.self_of_nhds hz₀.ne'
    dsimp only [G]
    rw [h.deriv_eq,hs.1,← hs.2]
    exact (Y_equation hq ⟨hz₀,hz'⟩).2
  have h₀ := tendsto_nhds_unique (hl.congr' heq) hr
  simp only [G,Yflow,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero,sub_zero] at h₀
  apply hf.congr
  filter_upwards [he] with z hz
  rcases eq_or_ne z 0 with h|h
  · rw [h,Y_zero]; linarith only [h₀]
  exact (hz h).1

end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.Y_equation
#print axioms Lp.Overlap.Manuscript.Y_analytic
