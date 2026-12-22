import BetaGamma

/-! The two instances of the beta-gamma identity used in Sections 3 and 5. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace Lp.Mixing

def betaAvg (a b : ℝ) (F : ℝ → ℝ) :=
  (Gamma (a+b) / (Gamma a * Gamma b)) *
    ∫ z in Ioo (0:ℝ) 1, betaWeight a b z * F z

def gammaAvg (a : ℝ) (F : ℝ → ℝ) :=
  (∫ y in Ioi (0:ℝ), gammaWeight a y * F y) / Gamma a

def posG (a : ℝ) := (Ioi (0:ℝ)).indicator (gammaWeight a)

private theorem intG {a : ℝ} (ha : 0 < a) : Integrable (posG a) :=
  (gamma_int ha).integrable_indicator measurableSet_Ioi

private theorem test_pos (a : ℝ) (F : ℝ → ℝ) :
    (∫ u, posG a u * F u) = ∫ u in Ioi (0:ℝ), gammaWeight a u * F u := by
  unfold posG
  simp_rw [← Set.indicator_mul_left,integral_indicator measurableSet_Ioi]

private theorem joint_slice (a b s : ℝ) (F : ℝ × ℝ → ℝ) :
    (∫ u, posG a u * F (s,u/s) * posG b (s-u)) =
    (Ioi (0:ℝ)).indicator
      (fun x => gammaWeight (a+b) x * ∫ z in Ioo (0:ℝ) 1, betaWeight a b z * F (x,z)) s := by
  have he : (∫ u, posG a u * F (s,u/s) * posG b (s-u)) =
      ∫ u in Ioo 0 s, gammaWeight a u * F (s,u/s) * gammaWeight b (s-u) := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : 0 < u
    · by_cases hus : u < s
      · simp [posG,hu,hus,sub_pos.mpr hus]
      · simp [posG,hus,not_lt.mpr (sub_nonpos.mpr (le_of_not_gt hus))]
    · simp [posG,hu]
  rw [he]
  by_cases hs : 0 < s
  · rw [indicator_of_mem (show s ∈ Ioi (0:ℝ) from hs),← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs.le,rescale (fun u => F (s,u/s)) a b hs]
    simp_rw [mul_div_cancel_left₀ _ hs.ne']
  · rw [Ioo_eq_empty_of_le (le_of_not_gt hs),setIntegral_empty,
      indicator_of_notMem (show s ∉ Ioi (0:ℝ) from hs)]

theorem joint_beta_gamma_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (F : ℝ × ℝ → ℝ) 
    (hi : Integrable (Function.uncurry (fun u s => posG a u * F (s,u/s) * posG b (s-u)))
      (volume.prod volume)) :
    gammaAvg a (fun u => gammaAvg b (fun v => F (u+v,u/(u+v)))) =
    gammaAvg (a+b) (fun s => betaAvg a b (fun z => F (s,z))) := by
  let G := fun u s => posG a u * F (s,u/s) * posG b (s-u)

  change Integrable (Function.uncurry G) (volume.prod volume) at hi
  have he (u : ℝ) : (∫ s, G u s) =
      posG a u * ∫ v in Ioi (0:ℝ), gammaWeight b v * F (u+v,u/(u+v)) := by
    rw [← integral_add_left_eq_self (G u) u,← test_pos,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [G,add_sub_cancel_left]
    ring
  have he' := integral_integral_swap hi
  simp_rw [he] at he'
  rw [test_pos] at he'
  have he₂ (s : ℝ) := joint_slice a b s F
  unfold G at he'
  simp_rw [he₂] at he'
  rw [integral_indicator measurableSet_Ioi] at he'
  unfold betaAvg gammaAvg
  simp_rw [← mul_div_assoc, mul_left_comm (gammaWeight (a+b) _)
    (Gamma (a+b) / (Gamma a * Gamma b))]
  have h₁ := Gamma_pos_of_pos ha
  have h₂ := Gamma_pos_of_pos hb
  have h₃ := Gamma_pos_of_pos (add_pos ha hb)
  rw [integral_div,he',integral_const_mul]
  field_simp


/-- Equality against every bounded measurable two-variable test, in particular
the indicator of any Borel set in the product. -/
theorem joint_beta_gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (F : ℝ × ℝ → ℝ) (hm : Measurable F) {C : ℝ} (hc : ∀ x, |F x| ≤ C) :
    gammaAvg a (fun u => gammaAvg b (fun v => F (u+v,u/(u+v)))) =
    gammaAvg (a+b) (fun s => betaAvg a b (fun z => F (s,z))) := by
  let G := fun u s => posG a u * F (s,u/s) * posG b (s-u)
  have hi : Integrable (Function.uncurry G) (volume.prod volume) := by
    have hp := (intG ha).mul_prod (intG hb)
    have h := ((measurePreserving_prod_sub (volume : Measure ℝ) volume).integrable_comp
      hp.aestronglyMeasurable).mpr hp
    have hF : AEStronglyMeasurable (fun z : ℝ × ℝ => F (z.2,z.1/z.2)) (volume.prod volume) :=
      (hm.comp (by fun_prop : Measurable (fun z : ℝ × ℝ => (z.2,z.1/z.2)))).aestronglyMeasurable
    apply (h.norm.const_mul C).mono'
    · convert h.aestronglyMeasurable.mul hF using 1
      ext z
      simp only [Function.uncurry,G,Pi.mul_apply,Function.comp_apply]
      ring
    · filter_upwards with z
      simp only [G,Function.uncurry,Function.comp_apply,norm_mul,Real.norm_eq_abs]
      calc
        _ = |F (z.2,z.1/z.2)| * (|posG a z.1| * |posG b (z.2-z.1)|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hc _) (by positivity)

  exact joint_beta_gamma_integrable ha hb F hi

theorem beta_gamma_avg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (F : ℝ → ℝ)
    (hi : IntegrableOn (fun y => gammaWeight a y * F y) (Ioi 0)) :
    gammaAvg a F = gammaAvg (a+b) (fun x => betaAvg a b (fun z => F (x*z))) := by

  let T : ℝ × ℝ → ℝ := fun w => F (w.1*w.2)
  have h : Integrable (fun u => posG a u * F u) := by
    simpa only [posG,← Set.indicator_mul_left] using hi.integrable_indicator measurableSet_Ioi
  have hT : Integrable (Function.uncurry (fun u s => posG a u * T (s,u/s) * posG b (s-u)))
      (volume.prod volume) := by
    have hp := h.mul_prod (intG hb)
    apply ((measurePreserving_prod_sub (volume : Measure ℝ) volume).integrable_comp
      hp.aestronglyMeasurable |>.mpr hp).congr
    filter_upwards with z
    simp only [Function.uncurry,Function.comp_apply,T]
    by_cases hu : 0 < z.1
    · by_cases hv : 0 < z.2-z.1
      · rw [← mul_div_assoc,mul_div_cancel_left₀ _ (show z.2 ≠ 0 by linarith)]
      · simp [posG,hv]
    · simp [posG,hu]
  refine Eq.trans ?_ (joint_beta_gamma_integrable ha hb T hT)
  unfold gammaAvg
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  congr 1
  have hb' := Gamma_pos_of_pos hb
  rw [eq_div_iff hb'.ne',Gamma_eq_integral hb,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  dsimp [T,gammaWeight]
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ (add_pos (show 0 < u from hu) (show 0 < v from hv)).ne']
  ring

theorem betaAvg_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaAvg a b (fun _ => 1) = 1 := by
  -- Total mass is the constant bounded test in the joint change of variables.
  have he := joint_beta_gamma ha hb (fun _ => 1) measurable_const
    (C := 1) (fun _ => by simp)
  have hone : gammaAvg b (fun _ => 1) = 1 := by
    unfold gammaAvg gammaWeight
    simp only [mul_one]
    rw [← Gamma_eq_integral hb,div_self (Gamma_pos_of_pos hb).ne']
  simp only [hone] at he
  unfold gammaAvg at he
  rw [integral_mul_const,integral_mul_const,show (∫ x in Ioi (0:ℝ), gammaWeight a x) = Gamma a
    from (Gamma_eq_integral ha).symm,show (∫ x in Ioi (0:ℝ), gammaWeight (a+b) x) = Gamma (a+b)
      from (Gamma_eq_integral (add_pos ha hb)).symm] at he
  have h₁ := Gamma_pos_of_pos ha
  have h₂ := Gamma_pos_of_pos (add_pos ha hb)
  field_simp at he
  exact he.symm


theorem radial_beta {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2))
    (F : ℝ → ℝ) (hi : IntegrableOn (fun t => gammaWeight (3*q) t * F (t^q)) (Ioi 0)) :
    gammaAvg (1+q) (fun t => betaAvg (3*q) (1-2*q) (fun z => F ((t*z)^q))) =
    (1/q) / Gamma (3*q) * ∫ r in Ioi (0:ℝ), r^2 * Real.exp (-(r^(1/q))) * F r := by
  have ht := hq.1
  have he := beta_gamma_avg (show 0 < 3*q by positivity) (show 0 < 1-2*q by linarith [hq.2])
    (fun t => F (t^q)) hi
  rw [show 3*q+(1-2*q)=1+q by ring] at he
  rw [← he,gammaAvg,← integral_comp_rpow_Ioi_of_pos (one_div_pos.mpr ht),
    ← integral_div,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : 0 < r := hr
  rw [gammaWeight,smul_eq_mul,← Real.rpow_mul hr'.le,← Real.rpow_mul hr'.le,
    one_div_mul_cancel ht.ne',Real.rpow_one]
  have h : r^(1/q-1) * r^(1/q * (3*q-1)) = r^2 := by
    rw [← Real.rpow_add hr',show 1/q-1+1/q*(3*q-1) = (2:ℝ) by field_simp;ring]
    norm_num
  rw [← h]
  ring

end Lp.Mixing
end
#print axioms Lp.Mixing.radial_beta
