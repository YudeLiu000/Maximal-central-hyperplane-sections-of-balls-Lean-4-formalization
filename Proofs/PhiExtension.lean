import PhiSeries

/-! # The analytic extension in the squared inverse coordinate -/
noncomputable section
open Real Set Filter Topology
namespace Lp.Overlap
namespace LocalPhi
variable {q : ℝ} {g : ℝ → ℝ}

def coord (g : ℝ → ℝ) (t : ℝ) := t*(g t)^2
def value (g : ℝ → ℝ) (t : ℝ) := (g t)^2*tDeriv g t/(2*deriv g t)

theorem coord_inverse (hg : AnalyticAt ℝ g 0) (h₀ : 0 < g 0) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G 0 ∧ HasDerivAt G ((g 0)^2)⁻¹ 0 ∧
      G 0 = 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), G (coord g t) = t := by
  have hc : AnalyticAt ℝ (coord g) 0 := by unfold coord; fun_prop
  have hd : HasDerivAt (coord g) ((g 0)^2) 0 := by
    convert (hasDerivAt_id' (0:ℝ)).mul (hg.differentiableAt.hasDerivAt.fun_pow 2) using 1
    simp
  obtain ⟨G,h₁,h₂,h₃,_⟩ := analytic_inverse_exists hc hd (by positivity)
  have he : coord g 0 = 0 := by simp [coord]
  rw [he] at h₁ h₂
  exact ⟨G,h₁,h₂,by simpa only [he] using h₃.self_of_nhds,h₃⟩

theorem value_analytic (hg : AnalyticAt ℝ g 0) (h₁ : 0 < deriv g 0) :
    AnalyticAt ℝ (value g) 0 := by
  have hd := hg.deriv
  unfold value tDeriv
  fun_prop (disch := positivity)

theorem slope_identity (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    slope0 q = 5/2-(3-q)*(4-q)/(10*Acoef q) := by
  have hd : 0 < 1-q := by linarith [hq.2]
  have he : 0 < 2-q := by linarith [hq.2]
  have ha := Acoef_pos hq
  have hj : 0 < 2+j q := by unfold j; have := hq.1; positivity
  unfold slope0
  field_simp
  unfold j Acoef
  field_simp
  ring

theorem value_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ z in 𝓝 (0:ℝ), minus q z = z*g (z^2)) (h₀ : 0 < g 0) :
    HasDerivAt (value g) (slope0 q*(g 0)^2) 0 := by
  obtain ⟨_,h₁,h₂⟩ := factor_origin hg he
  have ha := Acoef_pos hq
  have hp : 0 < deriv g 0 := h₁.symm ▸ (by positivity : 0 < Acoef q*g 0/2)
  have h := hasDerivAt_id' (0:ℝ)
  have hd := hg.differentiableAt.hasDerivAt
  have hdd := hg.deriv.differentiableAt.hasDerivAt
  have ht := hd.add ((h.const_mul 2).mul hdd)
  convert ((hd.fun_pow 2).mul ht).fun_div (hdd.const_mul 2)
    (by positivity : 2*deriv g 0 ≠ 0) using 1
  simp only [Pi.add_apply,Pi.mul_apply,zero_mul,mul_zero,add_zero,h₂,h₁,slope_identity hq]
  field_simp
  ring

theorem value_zero (hq : q ∈ Ioo (0:ℝ) (1/2)) (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ z in 𝓝 (0:ℝ), minus q z = z*g (z^2)) (h₀ : 0 < g 0) :
    value g 0 = phi0 q := by
  obtain ⟨_,h₁,_⟩ := factor_origin hg he
  have ha := Acoef_pos hq
  rw [value,tDeriv,mul_zero,zero_mul,add_zero,h₁,
    show (g 0)^2*g 0/(2*(Acoef q * g 0/2)) = (g 0)^2/Acoef q by field_simp]
  have h := (factor_first hg he).self_of_nhds
  simp only [tDeriv,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero] at h
  rw [phi0_id hq,h]

theorem local_value (hq : q ∈ Ioo (0:ℝ) (1/2)) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (he : minus q (L q (√x)) = L q (√x)*g (L q (√x)^2))
    (hd : Dminus q (L q (√x)) = tDeriv g (L q (√x)^2))
    (hp : 0 < deriv g (L q (√x)^2)) :
    coord g (L q (√x)^2) = x ∧ Phi q x = value g (L q (√x)^2) := by
  have hr := sqrt_inside hx
  have hz := L_inside hq hr
  have hm := (lower hq.1 (Ioo_subset_Icc_self hr)).2.1
  have he₁ := hm.symm.trans he
  have hs : 0 < tDeriv g (L q (√x)^2) :=
    (Dminus_pos hq (show L q (√x) ∈ Ioo (-1:ℝ) 1 from ⟨neg_one_lt_zero.trans hz.1,hz.2⟩)).trans_eq hd
  have hc : coord g (L q (√x)^2) = x := by
    rw [coord,← mul_pow,← he₁,Real.sq_sqrt hx.1.le]
  refine ⟨hc,?_⟩
  have hw : w q (√x) = g (L q (√x)^2) / tDeriv g (L q (√x)^2) := by
    have hv := hz.1
    rw [w,(inverse_deriv hq hr).deriv,hd]
    conv_lhs => enter [1,1]; rw [he₁]
    field_simp
  have hδ : delta q (√x) = 2*(L q (√x)^2)*deriv g (L q (√x)^2)/tDeriv g (L q (√x)^2) := by
    rw [delta,hw]
    field_simp
    unfold tDeriv
    ring
  rw [Phi,if_neg hx.1.ne',hδ]
  conv_lhs => enter [1]; rw [← hc,coord]
  have hv := hz.1
  unfold value
  field_simp

theorem local_series (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧ HasDerivAt F (slope0 q) 0 ∧
      F 0 = phi0 q ∧ ∀ᶠ x in 𝓝 (0:ℝ), 0 ≤ x → Phi q x = F x := by
  obtain ⟨g,hg,he⟩ := minus_factor q
  obtain ⟨ha,hb,_⟩ := factor_origin hg he
  have h₀ : 0 < g 0 := by rw [ha]; unfold b; have := hq.1; positivity
  have h₁ : 0 < deriv g 0 := by rw [hb]; have := Acoef_pos hq; positivity
  obtain ⟨G,hG,hd,hG₀,hG₁⟩ := coord_inverse hg h₀
  have hv := value_zero hq hg he h₀
  have hx : value g (G 0) = phi0 q := by rw [hG₀,hv]
  have hu : AnalyticAt ℝ (value g) (G 0) := by rw [hG₀]; exact value_analytic hg h₁
  refine ⟨value g ∘ G,hu.comp hG,?_,hx,?_⟩
  · have ht := (value_deriv hq hg he h₀).comp_of_eq 0 hd hG₀.symm
    simpa only [mul_assoc,mul_inv_cancel₀ (pow_pos h₀ 2).ne',mul_one] using ht
  have hL : L q 0 = 0 := by
    obtain ⟨h,t,_⟩ := lower hq.1 (left_mem_Icc.mpr zero_le_one)
    exact (minus_incr hq.1).injOn h (left_mem_Icc.mpr zero_le_one) (t.trans (minus_zero q).symm)
  have ht : Tendsto (fun x : ℝ => L q (√x)) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_apply,sqrt_zero,hL] using
      ((L_cont hq.1 (by linarith [hq.2])).comp Real.continuous_sqrt).tendsto (0:ℝ)
  have hs : Tendsto (fun x : ℝ => L q (√x)^2) (𝓝 0) (𝓝 0) := by simpa using ht.pow 2
  filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 1),ht.eventually he,
    ht.eventually (factor_first hg he),hs.eventually hG₁,
    hs.eventually (hg.deriv.continuousAt.eventually (lt_mem_nhds h₁))] with x hₓ h₂ h₃ h₄ h₅
  intro h
  rcases h.eq_or_lt with h|h
  · subst x; exact (show Phi q 0 = phi0 q by simp [Phi]).trans hx.symm
  obtain ⟨hcoord,hvalue⟩ := local_value hq ⟨h,hₓ⟩ h₂ h₃ h₅
  change G (coord g (L q (√x)^2)) = _ at h₄
  rw [hcoord] at h₄
  exact hvalue.trans (congrArg (value g) h₄.symm)

end LocalPhi

variable {q : ℝ}

theorem phi_extension (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧ F 0 = phi0 q ∧ HasDerivAt F (slope0 q) 0 ∧
      EqOn F (Phi q) (Ici 0) := by
  obtain ⟨G,hG,hd,_,he⟩ := LocalPhi.local_series hq
  let F := fun x => if 0 ≤ x then Phi q x else G x
  have ha : F =ᶠ[𝓝 0] G := by
    filter_upwards [he] with x hx
    unfold F
    split
    · exact hx ‹_›
    rfl
  exact ⟨F,hG.congr ha.symm,by simp [F,Phi],hd.congr_of_eventuallyEq ha,
    fun _ hx => if_pos hx⟩

end Lp.Overlap
end
#print axioms Lp.Overlap.phi_extension
