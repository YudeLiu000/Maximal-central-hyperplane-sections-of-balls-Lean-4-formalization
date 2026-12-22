import OriginSymmetry

/-! Law and continuous density of a scalar sum with arbitrary real
coefficients. Signs of the singled-out coefficient are absorbed by
reflection of its independent coordinate. -/
noncomputable section
open MeasureTheory Filter Set Real
namespace Lp.Layers
variable {n : ℕ} {p a : ℝ} {s : Set ℝ}

theorem offset_event (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : MeasurableSet s) :
    μ s = ENNReal.ofReal (offset μ (s.indicator (fun _ => 1)) 0) := by
  unfold offset
  simp only [zero_add]
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one,Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem offset_perm (hp : 2 < p) (w : Fin n → ℝ) (e : Equiv.Perm (Fin n))
    {H : ℝ → ℝ} (hm : Measurable H) :
    offset (remainder p (w ∘ e)) H = offset (remainder p w) H := by
  let T := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hT : MeasurePreserving T := measurePreserving_piCongrLeft (fun _ => volume) e
  have he (y : Fin n → ℝ) (i : Fin n) : T y (e i) = y i :=
    MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => ℝ) y i
  have ht (y : Fin n → ℝ) : tensor p (T y) = tensor p y := by
    unfold tensor
    rw [← Equiv.prod_comp e (fun i => f p 1 (T y i))]
    simp_rw [he]
  have hd (y : Fin n → ℝ) : dot w (T y) = dot (w ∘ e) y := by
    unfold dot
    rw [← Equiv.sum_comp e (fun i => w i * T y i)]
    simp_rw [he,Function.comp_apply]
  funext x
  rw [offset_remainder hp _ _ hm,offset_remainder hp _ _ hm,
    ← hT.integral_comp' (fun y => tensor p y * H (x+dot w y))]
  simp_rw [ht,hd]

theorem remainder_perm (hp : 2 < p) (w : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    remainder p (w ∘ e) = remainder p w := by
  letI := remainder_prob hp (w ∘ e)
  letI := remainder_prob hp w
  ext s hs
  rw [offset_event _ hs,offset_event (remainder p w) hs,offset_perm hp w e
    (measurable_const.indicator hs)]

theorem plus_abs (p a : ℝ) (H : ℝ → ℝ) (x : ℝ) : plus p a H x = plus p |a| H x := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,plus,plus,← integral_neg_eq_self]
  simp_rw [f_even,neg_mul,mul_neg]

theorem density_continuous (hp : 2 < p) (ha : a ≠ 0) (w : Fin n → ℝ) :
    Continuous (offset (remainder p w) (f p |a|)) := by
  letI := remainder_prob hp w
  exact offset_cont _ (f_cont hp _) (f_norm hp (abs_pos.mpr ha))

theorem density_positive (hp : 2 < p) (ha : a ≠ 0) (w : Fin n → ℝ) (x : ℝ) :
    0 < offset (remainder p w) (f p |a|) x := by
  letI := remainder_prob hp w
  have h : TestControl (f p |a|) := ⟨f_cont hp _,_,f_norm hp (abs_pos.mpr ha)⟩
  have h₀ (y : ℝ) := f_pos hp (abs_pos.mpr ha) (x+y)
  refine (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun y => (h₀ y).le) (h.shift_int _ x)).mpr ?_
  have hs : Function.support (fun y => f p |a| (x+y)) = Set.univ :=
    Set.eq_univ_of_forall fun y => (h₀ y).ne'
  rw [hs,measure_univ]
  exact one_pos

theorem shift_event (f : ℝ → ℝ) (z : ℝ) (hs : MeasurableSet s) :
    (∫ y, f y * s.indicator (fun _ => (1:ℝ)) (y+z)) = ∫ t in s, f (t-z) := by
  rw [← integral_indicator hs,
    ← integral_add_right_eq_self (s.indicator (fun t => f (t-z))) z]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y+z ∈ s <;> simp [indicator,hy]

theorem event_density (hp : 2 < p) (ha : a ≠ 0) (w : Fin n → ℝ) (hs : MeasurableSet s) :
    offset (remainder p (Fin.cons a w)) (s.indicator (fun _ => 1)) 0 =
      ∫ t in s, offset (remainder p w) (f p |a|) t := by
  let μ := remainder p w
  letI : IsProbabilityMeasure μ := remainder_prob hp w
  let H := s.indicator (fun _ => (1:ℝ))
  have hc := f_cont hp |a|
  have hf := f_int hp (abs_pos.mpr ha)
  have hm : Measurable H := measurable_const.indicator hs
  have hb : ∀ x, ‖H x‖ ≤ 1 := by
    intro x; by_cases hx : x ∈ s <;> simp [H,hx]
  have hi := line_int μ hf hc.measurable hm hb
  have hi' : Integrable (fun z : ℝ × ℝ => f p |a| (z.2-z.1))
      (μ.prod (volume.restrict s)) := by
    have hh : Integrable (fun z : ℝ × ℝ => f p |a| (z.2-z.1)) (μ.prod volume) := by
      refine (integrable_prod_iff (by fun_prop)).mpr
        ⟨Eventually.of_forall fun z => hf.comp_sub_right z,?_⟩
      simp only [Real.norm_of_nonneg (f_pos hp (abs_pos.mpr ha) _).le,sub_eq_add_neg,
        integral_add_right_eq_self (f p |a|)]
      exact integrable_const _
    rw [← Measure.restrict_univ (μ := μ),Measure.prod_restrict]
    exact hh.integrableOn
  rw [offset_cons hp a w 0 hm hb,plus_abs,plus_rewrite (abs_pos.mpr ha)]
  simp_rw [sub_zero]
  calc
    _ = ∫ z, ∫ y, f p |a| y * H (y+z) ∂volume ∂μ := by
      rw [← integral_integral_swap (f := fun y z => f p |a| y * H (y+z)) hi]
      simp only [integral_const_mul,offset,μ]
    _ = ∫ z, (∫ t in s, f p |a| (t-z)) ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      exact shift_event _ z hs
    _ = ∫ t in s, ∫ z, f p |a| (t-z) ∂μ :=
      integral_integral_swap (f := fun z t => f p |a| (t-z)) hi'
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      simp_rw [sub_eq_add_neg]
      exact remainder_symmetric hp w (H := fun z => f p |a| (t+z))
        (hc.comp (continuous_const.add continuous_id))

theorem remainder_cons_density (hp : 2 < p) (ha : a ≠ 0) (w : Fin n → ℝ) :
    remainder p (Fin.cons a w) =
      volume.withDensity (fun t => ENNReal.ofReal (offset (remainder p w) (f p |a|) t)) := by
  letI := remainder_prob hp w
  letI := remainder_prob hp (Fin.cons a w)
  have hi := offset_int (remainder p w) (f_cont hp |a|) (f_int hp (abs_pos.mpr ha))
  ext s hs
  rw [offset_event _ hs,event_density hp ha w hs,withDensity_apply _ hs,
    ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (Eventually.of_forall fun t => (density_positive hp ha w t).le)]

end Lp.Layers
end
#print axioms Lp.Layers.remainder_perm
#print axioms Lp.Layers.remainder_cons_density
#print axioms Lp.Layers.density_continuous
