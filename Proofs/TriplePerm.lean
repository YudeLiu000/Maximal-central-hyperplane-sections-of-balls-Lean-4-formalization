import WindowLaw

/-! Pair the three cyclic terms of the slope change. -/
noncomputable section
open Set Real MeasureTheory Filter
namespace Lp.Triple
open Layers Curv
variable {p α β γ u v : ℝ}
abbrev law := Width.law

theorem law_prod (p α β : ℝ) :
    ∀ᵐ z ∂(law p α).prod (law p β), 0 < z.1 ∧ 0 < z.2 := by
  exact ((Measure.quasiMeasurePreserving_fst (μ := law p α) (ν := law p β)).ae (law_ae p α)).and
    ((Measure.quasiMeasurePreserving_snd (μ := law p α) (ν := law p β)).ae (law_ae p β))

theorem cmp_int {p α β : ℝ} (hp : 2 < p) (ha : 0 < α) (hb : 0 < β)
    (hu : 0 < u) (hv : u < v) {c : ℝ} (hc : 0 < c) :
    Integrable (Function.uncurry (fun a b => cmp u v (a+c) b))
      ((law p α).prod (law p β)) := by
  letI := width_finite hp ha
  letI := width_finite hp hb
  apply (integrable_const (1:ℝ)).mono'
  · exact ((cmp_cont hu hv).comp (show Continuous
      (fun z : ℝ × ℝ => (z.1+c,z.2)) by fun_prop)).aestronglyMeasurable
  filter_upwards [law_prod p α β] with z h
  exact cmp_le hu hv (add_pos h.1 hc) h.2

theorem cmp_int_avg (hp : 2 < p) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ)
    (hu : 0 < u) (hv : u < v) :
    Integrable (Function.uncurry (fun a b => ∫ c, cmp u v (a+c) b ∂law p γ))
      ((law p α).prod (law p β)) := by
  letI := width_finite hp ha
  letI := width_finite hp hb
  letI := width_finite hp hc
  apply (integrable_const (∫ _ : ℝ, (1:ℝ) ∂law p γ)).mono'
  · have hm := (cmp_cont hu hv).comp (show Continuous
      (fun z : (ℝ × ℝ) × ℝ => (z.1.1+z.2,z.1.2)) by fun_prop)
    exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards [law_prod p α β] with z h
  apply norm_integral_le_of_norm_le (integrable_const (1:ℝ))
  filter_upwards [law_ae p γ] with c hc'
  exact cmp_le hu hv (add_pos h.1 hc') h.2

theorem second_pos (hp : 2 < p) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ)
    (ht : Triangle p α β γ) (hu : 0 < u) (hv : u < v) :
    0 < ∫ a, ∫ b, ∫ c, cmp u v (a+c) b ∂law p γ ∂law p β ∂law p α := by
  letI := width_finite hp ha
  letI := width_finite hp hb
  have ht' : Triangle p β α γ :=
    ⟨ht.2.1,ht.1,by rw [add_comm]; exact ht.2.2⟩
  rw [integral_integral_swap (cmp_int_avg hp ha hb hc hu hv)]
  exact cmp_integral hp hb ha hc ht' hu hv

theorem third_pos (hp : 2 < p) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ)
    (ht : Triangle p α β γ) (hu : 0 < u) (hv : u < v) :
    0 < ∫ a, ∫ b, ∫ c, cmp u v (a+b) c ∂law p γ ∂law p β ∂law p α := by
  letI := width_finite hp hb
  letI := width_finite hp hc
  have ht' : Triangle p α γ β :=
    ⟨by rw [add_comm]; exact ht.1,ht.2.2,ht.2.1⟩
  refine (second_pos hp ha hc hb ht' hu hv).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [law_ae p α] with a ha'
  simp_rw [add_comm a]
  exact (integral_integral_swap (cmp_int hp hb hc hu hv ha')).symm

end Lp.Triple
end
