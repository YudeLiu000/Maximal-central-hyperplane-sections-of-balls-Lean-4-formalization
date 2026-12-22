import OffsetKernel

/-! Passing from the two ordinary partial derivatives to the derivative
along the balancing curve. -/
noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Lp.Layers
variable {p a b : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]

theorem offset_joint (hp : 2 < p) (a : ℝ) (hb : 0 < b) :
    ContinuousAt (fun z : ℝ × ℝ => offset ν (d p z.2) z.1) (a,b) := by
  let G := fun z : ℝ × ℝ => fun y => d p z.2 (z.1 + y)
  have hc := c_pos hp
  have hp₀ : 0 < p := by linarith
  have hnear : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), b/2 < z.2 :=
    continuousAt_snd.eventually (lt_mem_nhds (half_lt_self hb))
  refine continuousAt_of_dominated (μ := ν) (F := G) (Eventually.of_forall fun z =>
    ((d_cont hp z.2).comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    ?_ (integrable_const (c p / (b/2)^2 * p)) ?_
  · filter_upwards [hnear] with z hz
    refine Eventually.of_forall fun y => (d_norm hp _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc.le
      (sq_pos_of_pos (half_pos hb)) (pow_le_pow_left₀ (half_pos hb).le hz.le 2)) hp₀.le
  refine Eventually.of_forall fun y => ?_
  have hd : Continuous (Curv.D p) :=
    continuous_iff_continuousAt.mpr fun x => (Curv.D_deriv hp x).continuousAt
  have h₁ : ContinuousAt (fun z : ℝ × ℝ => (z.1+y)/z.2) (a,b) :=
    (continuousAt_fst.add continuousAt_const).div continuousAt_snd hb.ne'
  have h₂ := (Real.continuous_rpow_const hp₀.le).continuousAt.comp h₁.abs
  exact (((continuousAt_const.div (continuousAt_snd.pow 2) (pow_ne_zero 2 hb.ne')).mul
    (hd.continuousAt.comp h₁)).mul h₂.neg.rexp)

theorem partial_cont (hp : 2 < p) (a : ℝ) (hb : 0 < b) :
    ContinuousAt (fun z : ℝ × ℝ => partialF p ν z.1 z.2) (a,b) := by
  let G := fun z : ℝ × ℝ => fun x =>
    -(x * f p 1 x * offset ν (d p z.2) (z.1*x))
  have hc := c_pos hp
  have hp₀ : 0 < p := by linarith
  have hnear : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,b), b/2 < z.2 :=
    continuousAt_snd.eventually (lt_mem_nhds (half_lt_self hb))
  have hm (z : ℝ × ℝ) : AEStronglyMeasurable (G z) volume :=
    ((continuous_id.mul (f_cont hp 1)).mul
      ((offset_cont ν (d_cont hp _) (d_norm hp _)).comp
        (continuous_const.mul continuous_id))).neg.aestronglyMeasurable
  refine continuousAt_of_dominated (μ := volume) (F := G) (Eventually.of_forall hm)
    ?_ ((first_int hp one_pos).mul_const (c p / (b/2)^2 * p)) ?_
  · filter_upwards [hnear] with z hz
    refine Eventually.of_forall fun x => ?_
    unfold G
    rw [norm_neg, norm_mul, norm_mul, Real.norm_eq_abs x,
      Real.norm_of_nonneg (f_pos hp one_pos _).le]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (f_pos hp one_pos x).le)
    refine (offset_bound ν (d_norm hp z.2) _).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc.le
      (sq_pos_of_pos (half_pos hb)) (pow_le_pow_left₀ (half_pos hb).le hz.le 2)) hp₀.le
  refine Eventually.of_forall fun x => ?_
  have h₁ : ContinuousAt (fun z : ℝ × ℝ => (z.1*x,z.2)) (a,b) := by fun_prop
  have h₂ : ContinuousAt (fun z : ℝ × ℝ => offset ν (d p z.2) (z.1*x)) (a,b) :=
    (offset_joint ν hp (a*x) hb).tendsto.comp h₁.tendsto
  exact (continuousAt_const.mul h₂).neg

theorem chord (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) {u : ℝ} (hu : 0 < u) :
    ∃ z ∈ uIcc a u, F p ν u b - F p ν a b = partialF p ν z b * (u-a) := by
  have h (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
      ∃ z ∈ Icc x y, F p ν y b - F p ν x b = partialF p ν z b * (y-x) := by
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun r => F p ν r b)
      (fun r => partialF p ν r b) hxy
      (fun r hr => (partial_deriv ν hp (hx.trans_le hr.1) hb).continuousAt.continuousWithinAt)
      (fun r hr => partial_deriv ν hp (hx.trans hr.1) hb)
    exact ⟨z, Ioo_subset_Icc_self hz, ((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he).symm⟩
  rcases lt_trichotomy a u with hlt|rfl|hlt
  · rw [uIcc_of_le hlt.le]
    exact h a u ha hlt
  · exact ⟨a,left_mem_uIcc,by ring⟩
  rw [uIcc_of_ge hlt.le]
  obtain ⟨z,hz,he⟩ := h u a hu hlt
  exact ⟨z,hz,by linarith⟩

set_option maxHeartbeats 400000 in
theorem path_deriv {G H : ℝ → ℝ → ℝ}
    (hs : ∀ {a b : ℝ}, 0 < a → 0 < b → G a b = G b a)
    (hd : ∀ {a b : ℝ}, 0 < a → 0 < b → HasDerivAt (fun t => G t b) (H a b) a)
    (hc₀ : ∀ (a : ℝ) {b : ℝ}, 0 < b → ContinuousAt (fun z : ℝ × ℝ => H z.1 z.2) (a,b))
    (hm : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ {u : ℝ}, 0 < u →
      ∃ z ∈ uIcc a u, G u b - G a b = H z b * (u-a))
    {u v : ℝ → ℝ} {x u' v' : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x)
    (hu₀ : 0 < u x) (hv₀ : 0 < v x) :
    HasDerivAt (fun r => G (u r) (v r))
      (H (u x) (v x) * u' + H (v x) (u x) * v') x := by
  have hnear : ∀ᶠ r in 𝓝 x, 0 < u r ∧ 0 < v r :=
    (hu.continuousAt.eventually (lt_mem_nhds hu₀)).and
      (hv.continuousAt.eventually (lt_mem_nhds hv₀))
  have hchoice (r : ℝ) : ∃ z ∈ uIcc (u x) (u r), 0 < u r ∧ 0 < v r →
      G (u r) (v r) - G (u x) (v r) = H z (v r) * (u r-u x) := by
    by_cases h : 0 < u r ∧ 0 < v r
    · obtain ⟨z,hz,he⟩ := hm hu₀ h.2 h.1
      exact ⟨z,hz,fun _ => he⟩
    exact ⟨u x,left_mem_uIcc,fun hc => (h hc).elim⟩
  choose z hz he using hchoice
  have hz' : Tendsto z (𝓝 x) (𝓝 (u x)) := by
    have ht := hu.continuousAt.tendsto
    have h₁ := (tendsto_const_nhds (x := u x)).min ht
    have h₂ := (tendsto_const_nhds (x := u x)).max ht
    rw [min_self] at h₁
    rw [max_self] at h₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ (fun r => (hz r).1) (fun r => (hz r).2)
  have hc : Tendsto (fun r => H (z r) (v r)) (𝓝 x) (𝓝 (H (u x) (v x))) :=
    (hc₀ (u x) hv₀).tendsto.comp (hz'.prodMk_nhds hv.continuousAt.tendsto)
  have h₂ := ((hd hv₀ hu₀).comp x hv)
  rw [hasDerivAt_iff_tendsto_slope] at hu h₂ ⊢
  refine (((hc.mono_left nhdsWithin_le_nhds).mul hu).add h₂).congr' ?_
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with r hr
  simp only [slope_def_field, Function.comp_apply]
  rw [hs hr.2 hu₀, hs hv₀ hu₀]
  rw [show G (u r) (v r) = H (z r) (v r) * (u r-u x) + G (u x) (v r)
    from (sub_eq_iff_eq_add.mp (he r hr))]
  ring

theorem balanced_F (hp : 2 < p) (A B δ : ℝ) (hα : 0 < A-δ) (hβ : 0 < B+δ) :
    IntegrableOn (PairKernel.gain (K p ν) (√(A-δ)) (√(B+δ))) (Ioo 0 1) (mix p) ∧
    HasDerivAt (fun r => F p ν (√(A-r)) (√(B+r)))
      ((2 * coeff p)⁻¹ * ∫ v in Ioo (0:ℝ) 1,
        PairKernel.gain (K p ν) (√(A-δ)) (√(B+δ)) v ∂mix p) δ := by
  have ha := Real.sqrt_pos.mpr hα
  have hb := Real.sqrt_pos.mpr hβ
  have hi := (K_mixed ν hp ha (√(B+δ))).1
  have hj := (K_mixed ν hp hb (√(A-δ))).1
  have he : PairKernel.gain (K p ν) (√(A-δ)) (√(B+δ)) =ᵐ[mix p]
      (fun v => K p ν (√(A-δ)*v) (√(B+δ)) - K p ν (√(B+δ)*v) (√(A-δ))) := by
    filter_upwards [mix_range hp] with v hv
    unfold PairKernel.gain
    rw [K_swap ν hp ha (mul_pos hb hv.1)]
  constructor
  · exact ((hi.sub hj).congr he.symm).integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem (mix_range hp), integral_congr_ae he,
    integral_sub hi hj]
  have h := path_deriv (G := F p ν) (H := partialF p ν) (F_swap ν hp) (partial_deriv ν hp)
    (fun a {_} hb => partial_cont ν hp a hb) (fun {_ _} ha hb {_} hu => chord ν hp ha hb hu)
    (((hasDerivAt_id' δ).const_sub A).sqrt hα.ne')
    (((hasDerivAt_id' δ).const_add B).sqrt hβ.ne') ha hb
  convert h using 1
  dsimp only
  rw [partial_mixed ν hp ha, partial_mixed ν hp hb]
  have hc := coeff_pos hp
  field_simp
  ring

end Lp.Layers
end
#print axioms Lp.Layers.balanced_F
