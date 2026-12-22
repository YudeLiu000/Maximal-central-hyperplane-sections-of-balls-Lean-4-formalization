import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import DiagonalLayer
import ChordSpeed

/-! # Curvature and the two quadratic factors in the uniform estimate -/
noncomputable section
open Set Real
namespace Lp.Arc.Fourier.Quadratic
open Lp.Arc.Fourier
variable {q t θ a b : ℝ}

def B (θ : ℝ) := 1 - 8*θ/7
def A₀ (θ : ℝ) := 4*θ*(1-θ)/7
def poly (a b t : ℝ) := 1 - a*t - b*t^2
def rate (a b t : ℝ) := (a+2*b*t) / poly a b t
def accel (a b t : ℝ) := 2*b / poly a b t + (rate a b t)^2
def Q (θ : ℝ) := poly (θ/4) (Lp.Appendix.beta θ)
def R (θ : ℝ) := poly (3*θ/4) (5*Lp.Appendix.beta θ)
def K (θ t : ℝ) := rate (θ/4) (Lp.Appendix.beta θ) t +
  rate (3*θ/4) (5*Lp.Appendix.beta θ) t

theorem beta_pos (hθ : θ ∈ Ioo (0:ℝ) (2/5)) : 0 < Lp.Appendix.beta θ := by
  unfold Lp.Appendix.beta
  nlinarith [hθ.1,mul_pos hθ.1 (sub_pos.mpr hθ.2)]

theorem poly_deriv (a b t : ℝ) : HasDerivAt (poly a b) (-(a+2*b*t)) t := by
  have h := hasDerivAt_id' t
  convert (((h.const_mul a).const_sub 1).sub ((h.pow 2).const_mul b)) using 1
  norm_num
  ring

theorem poly_anti (ha : 0 ≤ a) (hb : 0 ≤ b) : AntitoneOn (poly a b) (Ici 0) := by
  intro x hx y hy hxy
  unfold poly
  linarith only [mul_le_mul_of_nonneg_left hxy ha,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ x from hx) hxy 2) hb]

theorem rate_diff (h : 0 < poly a b t) : HasDerivAt (rate a b) (accel a b t) t := by
  convert ((((hasDerivAt_id' t).const_mul (2*b)).const_add a).fun_div
    (poly_deriv a b t) h.ne') using 1
  unfold accel rate
  field_simp
  ring

/-- The two reciprocal roots of one of the factors Q and R. -/
theorem split_factor (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (hp : 0 < poly a b t) :
    ∃ c d : ℝ, 0 < 1-c*t ∧ 0 < 1-d*t ∧
      (∀ x, poly a b x = (1-c*x)*(1-d*x)) ∧
      c+d = a ∧ c^2+d^2 = a^2+2*b ∧ c^3+d^3 = a^3+3*a*b ∧
      accel a b t = (c/(1-c*t))^2 + (d/(1-d*t))^2 := by
  let c := (a+√(a^2+4*b))/2
  let d := (a-√(a^2+4*b))/2
  have he₁ : c+d = a := by unfold c d; ring
  have hs := Real.sq_sqrt (by positivity : 0 ≤ a^2+4*b)
  have he₂ : c*d = -b := by unfold c d; linarith
  have he₃ : poly a b t = (1-c*t)*(1-d*t) := by
    rw [poly,←he₁,show b = -(c*d) from by rw [he₂,neg_neg]]
    ring
  have hd : 0 < 1-d*t := by
    have hn : d ≤ 0 := by unfold d; nlinarith [Real.sqrt_nonneg (a^2+4*b)]
    linarith [mul_nonpos_of_nonpos_of_nonneg hn ht]
  have hc : 0 < 1-c*t := pos_of_mul_pos_left (hp.trans_eq he₃) hd.le
  refine ⟨c,d,hc,hd,?_,he₁,?_,?_,?_⟩
  · intro x
    rw [poly,← he₁,show b = -(c*d) from by rw [he₂,neg_neg]]
    ring
  · rw [← he₁,show b = -(c*d) from by rw [he₂,neg_neg]]
    ring
  · rw [← he₁,show b = -(c*d) from by rw [he₂,neg_neg]]
    ring
  · unfold accel rate
    rw [he₃,←he₁,show b = -(c*d) from by rw [he₂,neg_neg]]
    field_simp
    ring

theorem factor_ratios (hl : 10/27 < θ) (hu : θ < 2/5) :
    θ/(1-θ) ≤ 2/3 ∧ B θ/θ < 27/10-8/7 := by
  have h₀ : 0 < θ := by linarith
  have hm : 0 < 1-θ := by linarith
  rw [div_le_iff₀ hm,div_lt_iff₀ h₀]
  unfold B
  constructor <;> linarith

/-- Coefficient comparison in Appendix A, lines 1792–1799. -/
theorem four_roots (ht : 0 ≤ t) (ht' : 10/27 < θ) (hθ : θ < 2/5)
    (hQ : 0 < Q θ t) (hR : 0 < R θ t) :
    ∃ c : Fin 4 → ℝ,
      (∀ i, 0 < 1-c i*t) ∧
      (∀ x, Q θ x * R θ x = ∏ i, (1-c i*x)) ∧
      (∑ i, c i) = θ ∧
      (∑ i, c i ^ 2) = A₀ θ ∧
      (2/A₀ θ) * (∑ i, c i ^ 3) = 2*θ - 21*θ^2/(32*(1-θ)) ∧
      25*θ/16 ≤ 2*θ - 21*θ^2/(32*(1-θ)) ∧ B θ < 25*θ/16 ∧
      deriv (K θ) t = ∑ i, (c i / (1-c i*t))^2 := by
  have h₀ : 0 < θ := by linarith
  have hb := beta_pos (show θ ∈ Ioo (0:ℝ) (2/5) from ⟨h₀,hθ⟩)
  unfold Q at hQ
  unfold R at hR
  obtain ⟨c,d,hc,hd,hcd,hs,htwo,hthree,hacc⟩ :=
    split_factor (by positivity) hb ht hQ
  obtain ⟨e,f,he,hf,hef,hs',htwo',hthree',hacc'⟩ :=
    split_factor (by positivity) (by positivity) ht hR
  have hm : 0 < 1-θ := by linarith
  have hcub : (2/A₀ θ) * (c^3+d^3 + (e^3+f^3)) = 2*θ - 21*θ^2/(32*(1-θ)) := by
    rw [hthree,hthree']
    unfold A₀ Lp.Appendix.beta
    field_simp
    ring
  obtain ⟨hμ,hB⟩ := factor_ratios ht' hθ
  have hbound : 25*θ/16 ≤ 2*θ - 21*θ^2/(32*(1-θ)) := by
    rw [show 21*θ^2/(32*(1-θ)) = 21*θ/32 * (θ/(1-θ)) by field_simp]
    linarith only [mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ 21*θ/32)]
  refine ⟨![c,d,e,f],?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact hc
    · exact hd
    · exact he
    · exact hf
  · intro x
    simp [Q,R,hcd x,hef x,Fin.prod_univ_succ,mul_assoc]
  · simp [Fin.sum_univ_succ]
    linarith only [hs,hs']
  · simp [Fin.sum_univ_succ]
    unfold Lp.Appendix.beta at htwo htwo'
    unfold A₀
    linarith only [htwo,htwo']
  · simpa [Fin.sum_univ_succ,add_assoc] using hcub
  · exact hbound
  · linarith only [h₀,(div_lt_iff₀ h₀).mp hB]
  · have H := (rate_diff hQ).add (rate_diff hR)
    rw [show deriv (K θ) t = _ from H.deriv,hacc,hacc']
    simp [Fin.sum_univ_succ,add_assoc]

/-- The manuscript's Jensen step with the four weights cᵢ²/A₀. -/
theorem weighted_exponential (c : Fin 4 → ℝ) (ht : 0 ≤ t) (ha : 0 < A₀ θ)
    (hc : ∀ i, 0 < 1-c i*t) (hs : (∑ i, c i ^ 2) = A₀ θ)
    (h₃ : B θ ≤ (2/A₀ θ) * (∑ i, c i ^ 3)) :
    A₀ θ * exp (B θ * t) ≤ (∑ i, c i^2 * exp (2*c i*t)) ∧
    (∑ i, c i^2 * exp (2*c i*t)) ≤ ∑ i, (c i / (1-c i*t))^2 := by
  constructor
  · have hw : ∑ i, c i ^ 2 / A₀ θ = 1 := by rw [← Finset.sum_div,hs,div_self ha.ne']
    have hJ := convexOn_exp.map_sum_le (fun i _ => div_nonneg (sq_nonneg (c i)) ha.le)
      hw (p := fun i => 2*c i*t) (fun _ _ => mem_univ _)
    simp only [smul_eq_mul] at hJ
    have he : (∑ i, c i^2/A₀ θ * (2*c i*t)) = 2/A₀ θ * (∑ i, c i^3) * t := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he] at hJ
    have h := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₃ ht)).trans hJ
    refine (mul_le_mul_of_nonneg_left h ha.le).trans_eq ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, mul_div_cancel₀ _ ha.ne']
  apply Finset.sum_le_sum
  intro i _
  have he : exp (c i*t) ≤ 1 / (1-c i*t) := by
    have h := Real.add_one_le_exp (-(c i*t))
    rw [Real.exp_neg, neg_add_eq_sub] at h
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (c i*t)).le
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at h'
    exact (le_div_iff₀ (hc i)).mpr h'
  rw [show 2*c i*t = c i*t+c i*t by ring,Real.exp_add,← sq]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le he 2) (sq_nonneg _)).trans_eq ?_
  rw [div_pow,div_pow,one_pow,mul_one_div]

/-- Logarithmic slope at zero, obtained from the four factors of P. -/
theorem K_at_zero (hl : 10/27 < θ) (hu : θ < 2/5) : K θ 0 = θ := by
  obtain ⟨c,_,hP,h₁,_⟩ := four_roots (le_refl (0:ℝ)) hl hu
    (by simp [Q,poly]) (by simp [R,poly])
  have hf (i : Fin 4) := ((hasDerivAt_id' (0:ℝ)).const_mul (c i)).const_sub 1
  have hd : HasDerivAt (fun x => Q θ x * R θ x) (-(∑ i, c i)) 0 := by
    rw [funext hP]
    simp only [Fin.prod_univ_succ,Fin.sum_univ_succ,Finset.prod_empty,Finset.sum_empty,
      Finset.univ_eq_empty,mul_one,add_zero]
    convert (hf 0).mul ((hf 1).mul ((hf 2).mul (hf 3))) using 1
    simp
    ring
  have he : HasDerivAt (fun x => Q θ x * R θ x) (-K θ 0) 0 := by
    convert (poly_deriv (θ/4) (Lp.Appendix.beta θ) 0).mul
      (poly_deriv (3*θ/4) (5*Lp.Appendix.beta θ) 0) using 1
    unfold K rate poly
    ring
  rw [h₁] at hd
  exact neg_injective (he.unique hd)

theorem K_diff (ht : 0 ≤ t) (ht' : 10/27 < θ) (hθ : θ < 2/5)
    (hQ : 0 < Q θ t) (hR : 0 < R θ t) :
    DifferentiableAt ℝ (K θ) t ∧ A₀ θ * exp (B θ * t) ≤ deriv (K θ) t := by
  have h₀ : 0 < θ := by linarith
  have hm : 0 < 1-θ := by linarith
  have hA : 0 < A₀ θ := by unfold A₀; positivity
  obtain ⟨c,hc,_,_,hs,hcube,h₃,hB,hK⟩ := four_roots ht ht' hθ hQ hR
  have hJ := weighted_exponential c ht hA hc hs ((hB.le.trans h₃).trans_eq hcube.symm)
  exact ⟨((rate_diff hQ).add (rate_diff hR)).differentiableAt, (hJ.1.trans hJ.2).trans_eq hK.symm⟩

theorem curvature_tangent_closed (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 ≤ t) :
    derivWithin (curvature q) (Ici 0) t ≤ A₀ (theta q) + B (theta q)*(curvature q t-theta q) := by
  have ht' := (curvature_deriv_closed hq ht).trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (LobeFamily.eta_bounds hq).1 (sq_nonneg (1-curvature q t))) _)
  refine ht'.trans ?_
  have hp : 0 < 1-theta q := by linarith [(theta_range hq).2]
  have he := (eta_range hq).1
  have hv : tiltEta q * (1-theta q) = 3*theta q/7 := by
    unfold tiltEta
    field_simp
  unfold A₀ B
  linarith only [mul_nonneg (add_nonneg zero_le_one he.le) (sq_nonneg (curvature q t-theta q)),
    hv,congrArg (fun z => z*curvature q t) hv,congrArg (fun z => z*theta q) hv]

private theorem curvature_tangent (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    deriv (curvature q) t ≤ A₀ (theta q) + B (theta q)*(curvature q t-theta q) := by
  have h := curvature_tangent_closed hq ht.le
  rwa [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at h

theorem curvature_exp_closed (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 ≤ t) :
    derivWithin (curvature q) (Ici 0) t ≤ A₀ (theta q) * exp (B (theta q)*t) := by
  let a := A₀ (theta q)
  let b := B (theta q)
  let f := fun r => a + b*(curvature q r-theta q)
  have hb : 0 < b := by unfold b B; linarith [(theta_range hq).2]
  have hc := curvature_cont hq
  have hm : AntitoneOn (fun r => f r * exp (-(b*r))) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ))
      (f' := fun r => b*(deriv (curvature q) r-f r)*exp (-(b*r)))
      (Continuous.continuousOn (by unfold f; fun_prop)) ?_ ?_
    · intro r hr
      rw [interior_Ici] at hr
      have hd := ((((curvature_deriv hq hr).1.hasDerivAt.sub_const (theta q)).const_mul b).const_add a)
      apply HasDerivAt.hasDerivWithinAt
      convert hd.mul ((hasDerivAt_id' r).const_mul b).neg.exp using 1
      simp only [Pi.neg_apply, f]
      ring
    · intro r hr
      rw [interior_Ici] at hr
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr (curvature_tangent hq hr)))
        (exp_pos _).le
  have h := hm left_mem_Ici (mem_Ici.mpr ht) ht
  change f t * exp (-(b*t)) ≤ f 0 * exp (-(b*0)) at h
  rw [show f 0 = a by simp [f,curvature_zero hq],mul_zero,neg_zero,exp_zero,mul_one,
    exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at h
  exact (curvature_tangent_closed hq ht).trans h

theorem curvature_exp (hq : q ∈ Ioo (0:ℝ) (1/2)) (ht : 0 < t) :
    deriv (curvature q) t ≤ A₀ (theta q) * exp (B (theta q)*t) := by
  have h := curvature_exp_closed hq ht.le
  rwa [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at h

end Lp.Arc.Fourier.Quadratic
end

#print axioms Lp.Arc.Fourier.Quadratic.K_diff
#print axioms Lp.Arc.Fourier.Quadratic.curvature_exp


#print axioms Lp.Arc.Fourier.Quadratic.four_roots
#print axioms Lp.Arc.Fourier.Quadratic.weighted_exponential
