import BoundaryLaw
import RadialBeta

/-! The moments of the width law needed in the curvature estimate. -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}


theorem beta_raw (ha : 0 < a) (hb : 0 < b) :
    (∫ z in Ioo (0:ℝ) 1, Mixing.betaWeight a b z) =
      Gamma a * Gamma b / Gamma (a+b) := by
  have h := Mixing.betaAvg_one ha hb
  unfold Mixing.betaAvg at h
  simp only [mul_one] at h
  have h₁ := Gamma_pos_of_pos ha
  have h₂ := Gamma_pos_of_pos hb
  have h₃ := Gamma_pos_of_pos (add_pos ha hb)
  field_simp at h ⊢
  linarith only [h]

theorem beta_raw_int (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (Mixing.betaWeight a b) (Ioo 0 1) :=
  by
    by_contra hn
    have he := beta_raw ha hb
    rw [integral_undef hn] at he
    exact (div_pos (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hb)) (Gamma_pos_of_pos (add_pos ha hb))).ne he

private theorem power_inside (hq : 0 < q) (hz : z ∈ Ioo (0:ℝ) 1) : z^q ∈ Ioo (0:ℝ) 1 :=
  ⟨rpow_pos_of_pos hz.1 _,rpow_lt_one hz.1.le hz.2 hq⟩

theorem beta_subst (_hq : q ∈ Ioo (0:ℝ) (1/2)) {F : ℝ → ℝ} (hm : Measurable F) :
    (∫ v, F v ∂mix (1/q)) =
      ∫ z in Ioo (0:ℝ) 1, Mixing.betaWeight (3*q) (1-2*q) z * F (z^q) := by
  rw [mix_integral _ hm,one_div_one_div,Curv.posVol]
  let f := fun z : ℝ => z⁻¹-1
  have hr : f '' Ioo (0:ℝ) 1 = Ioi 0 := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact sub_pos.mpr ((one_lt_inv₀ hz.1).mpr hz.2)
    intro w hw
    have h : 0 < w := hw
    exact ⟨(1+w)⁻¹, ⟨by positivity,(inv_lt_one_of_one_lt₀ (by linarith))⟩,
      by simp [f]⟩
  have hd : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivWithinAt f (-(z^2)⁻¹) (Ioo 0 1) z := by
    intro z hz
    simpa only [neg_div,one_div] using
      (((hasDerivAt_id' z).inv hz.1.ne').sub_const 1).hasDerivWithinAt (s := Ioo 0 1)
  have hi : InjOn f (Ioo (0:ℝ) 1) := by
    intro x _ y _ h
    simpa only [f,sub_left_inj,inv_inj] using h
  have he := integral_image_eq_integral_abs_deriv_smul (f' := fun z => -(z^2)⁻¹)
    measurableSet_Ioo hd hi (fun w => Layers.weight q w * F (shrink q w))
  rw [hr] at he
  apply he.trans
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro z hz
  have h₀ := hz.1
  have h₁ := sub_pos.mpr hz.2
  dsimp only [f,Layers.weight,shrink,Mixing.betaWeight]
  rw [smul_eq_mul,abs_neg,abs_of_pos (by positivity : 0 < (z^2)⁻¹),
    show 1+(z⁻¹-1)=z⁻¹ by ring,show z⁻¹-1=(1-z)/z by field_simp,
    div_rpow h₁.le h₀.le,inv_rpow h₀.le,inv_rpow h₀.le,
    show -2*q = -(2*q) by ring,rpow_neg h₀.le,rpow_neg h₀.le,rpow_neg h₀.le,inv_inv,inv_inv]
  have hp : z^(3*q-1) = z^(2*q)*z^(1+q)/z^2 := by
    rw [← rpow_two,← rpow_add h₀,← rpow_sub h₀]
    congr 1; ring
  rw [hp,show 1-2*q-1 = -(2*q) by ring,div_inv_eq_mul]
  ring

theorem mix_second (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    (∫ v, v^2 ∂mix (1/q)) =
      (1-theta q) * (∫ _ : ℝ, (1:ℝ) ∂mix (1/q)) := by
  have h₀ := hq.1
  have h₁ : 0 < 1-2*q := by linarith [hq.2]
  rw [beta_subst hq (show Measurable (fun v : ℝ => v^2) by fun_prop),
    beta_subst hq (show Measurable (fun _ : ℝ => (1:ℝ)) from measurable_const)]
  have he : (∫ z in Ioo (0:ℝ) 1, Mixing.betaWeight (3*q) (1-2*q) z * (z^q)^2) =
      ∫ z in Ioo (0:ℝ) 1, Mixing.betaWeight (5*q) (1-2*q) z := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    dsimp only [Mixing.betaWeight]
    rw [← Real.rpow_two,← Real.rpow_mul hz.1.le,
      show 5*q-1 = 3*q-1 + q*2 by ring,rpow_add hz.1]
    ring
  rw [he,integral_mul_const,mul_one,beta_raw (by positivity) h₁,beta_raw (by positivity) h₁,
    show 5*q+(1-2*q)=3*q+1 by ring,show 3*q+(1-2*q)=q+1 by ring,theta,momentRatio,
    Gamma_add_one (by positivity : 5*q ≠ 0),Gamma_add_one (by positivity : 3*q ≠ 0)]
  have h₂ := Gamma_pos_of_pos (show 0 < 3*q by positivity)
  have h₃ := Gamma_pos_of_pos (show 0 < q+1 by positivity)
  field_simp
  ring

def tiltTest (v : ℝ) := (v^2 - 3/7)*(1-v^2)

/-- The increasing tilt of the density of S, in the original s coordinate. -/
def omegaS (q s : ℝ) := (1 - s ^ (1 / (2*q))) ^ (-2*q)

/-- The two laws have density proportional to s^(r-1) ω(s), r = 3/2 or 5/2.
The raw measure here is divided by its mass when evaluating an expectation. -/
theorem scaled_density (hq : q ∈ Ioo (0:ℝ) (1/2)) (m : ℕ) {G : ℝ → ℝ}
    (hG : Measurable G) :
    (∫ v, (v^2)^m * G (v^2) ∂mix (1/q)) =
      (1/(2*q)) * ∫ s in Ioo (0:ℝ) 1,
        s^((3:ℝ)/2 + m - 1) * omegaS q s * G s := by
  let c := 1/(2*q)
  have h₀ := hq.1
  have hc : 0 < c := by unfold c; positivity
  have hr : (fun s : ℝ => s^c) '' Ioo (0:ℝ) 1 = Ioo (0:ℝ) 1 := by
    apply Subset.antisymm
    · rintro _ ⟨s,hs,rfl⟩
      exact power_inside hc hs
    intro z hz
    exact ⟨z^c⁻¹,power_inside (inv_pos.mpr hc) hz,Real.rpow_inv_rpow hz.1.le hc.ne'⟩
  have hd : ∀ s ∈ Ioo (0:ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => t^c) (c*s^(c-1)) (Ioo 0 1) s :=
    fun s hs => (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne') (p:=c)).hasDerivWithinAt
  have hi : InjOn (fun s : ℝ => s^c) (Ioo 0 1) := by
    intro x hx y hy h
    exact (Real.rpow_left_inj hx.1.le hy.1.le hc.ne').mp h
  let F := fun v : ℝ => (v^2)^m * G (v^2)
  have he := integral_image_eq_integral_abs_deriv_smul (f' := fun s => c*s^(c-1))
    measurableSet_Ioo hd hi (fun z => Mixing.betaWeight (3*q) (1-2*q) z * F (z^q))
  rw [hr] at he
  rw [beta_subst hq (show Measurable F by unfold F; fun_prop),he,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have he₀ : ((s^c)^q)^2 = s := by
    rw [←rpow_two,←rpow_mul hs.1.le,←rpow_mul hs.1.le,show c*q*2=1 by unfold c;field_simp,
      rpow_one]
  have he₁ : s^(c-1) * (s^c)^(3*q-1) * s^m = s^((3:ℝ)/2+m-1) := by
    rw [←rpow_mul hs.1.le,←rpow_add hs.1,←rpow_natCast,←rpow_add hs.1]
    congr 1
    unfold c
    field_simp
    ring
  dsimp only [F,Mixing.betaWeight]
  rw [smul_eq_mul,abs_of_pos (mul_pos hc (rpow_pos_of_pos hs.1 _)),
    he₀,←he₁,show 1-2*q-1= -2*q by ring]
  change _ = c * (_ * (1-s^c)^(-2*q) * G s)
  ring

def centeredS (s : ℝ) := Mixing.betaWeight (3/2) 2 s * (s-3/7)

/-- The mean of the untilted Beta(3/2, 2) distribution is 3/7. -/
theorem beta_centered :
    IntegrableOn centeredS (Ioo (0:ℝ) 1) ∧
    (∫ s in Ioo (0:ℝ) 1, centeredS s) = 0 := by
  have he : centeredS =ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      (fun s => Mixing.betaWeight (5/2) 2 s - (3/7) * Mixing.betaWeight (3/2) 2 s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    unfold centeredS Mixing.betaWeight
    rw [show (5:ℝ)/2-1=3/2-1+1 by norm_num,rpow_add hs.1,rpow_one]
    ring
  have h₁ := (beta_raw_int (by norm_num : (0:ℝ)<5/2) two_pos).integrable
  have h₂ := (beta_raw_int (by norm_num : (0:ℝ)<3/2) two_pos).integrable.const_mul (3/7)
  refine ⟨(h₁.sub h₂).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub h₁ h₂,integral_const_mul,beta_raw (by norm_num) two_pos,
    beta_raw (by norm_num) two_pos,show (5:ℝ)/2+2 = 3/2+2+1 by norm_num,
    show (5:ℝ)/2=3/2+1 by norm_num,Gamma_add_one (by norm_num : (3:ℝ)/2 ≠ 0),
    Gamma_add_one (by norm_num : (3:ℝ)/2+2 ≠ 0)]
  have hp := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<3/2+2)
  field_simp
  ring

theorem tilt_nonneg (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    0 ≤ ∫ v, tiltTest v ∂mix (1/q) := by
  let G (s : ℝ) := (s - 3/7)*(1-s)
  have he := scaled_density hq 0 (G:=G) (by unfold G;fun_prop)
  simp only [pow_zero,one_mul,Nat.cast_zero,add_zero] at he
  change 0 ≤ ∫ v, G (v^2) ∂mix (1/q)
  rw [he]
  have h₀ := hq.1
  apply mul_nonneg (by positivity)
  have he₁ : (fun s : ℝ => s^((3:ℝ)/2 - 1) * omegaS q s * G s) =
      fun s => omegaS q s * centeredS s := by
    ext s
    unfold G centeredS Mixing.betaWeight
    rw [show (2:ℝ)-1=1 by norm_num,rpow_one]
    ring
  rw [he₁]
  have hm : MonotoneOn (omegaS q) (Ioo (0:ℝ) 1) := by
    intro x hx y hy h
    exact Real.rpow_le_rpow_of_nonpos
      (sub_pos.mpr (power_inside (by positivity : 0<1/(2*q)) hy).2)
      (sub_le_sub_left (rpow_le_rpow hx.1.le h (by positivity)) 1) (by linarith)
  have ha : (3:ℝ)/7 ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hi : IntegrableOn (fun s => omegaS q s * centeredS s) (Ioo (0:ℝ) 1) := by
    refine (beta_raw_int one_pos (show 0 < 1-2*q by linarith [hq.2])).integrable.mono' ?_ ?_
    · unfold centeredS omegaS Mixing.betaWeight
      fun_prop
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs₀ := hs.1
    have hs₁ := sub_pos.mpr hs.2
    have hc : 1 ≤ 1/(2*q) := by rw [le_div_iff₀ (by positivity)];linarith [hq.2]
    have hc' : s^(1/(2*q)) ≤ s :=
      (Real.rpow_le_rpow_of_exponent_ge hs₀ hs.2.le hc).trans_eq (Real.rpow_one _)
    have hw : omegaS q s ≤ (1-s)^(-2*q) :=
      Real.rpow_le_rpow_of_nonpos hs₁ (sub_le_sub_left hc' 1) (by linarith)
    have hw₀ : 0 ≤ omegaS q s :=
      Real.rpow_nonneg (sub_nonneg.mpr (hc'.trans hs.2.le)) _
    have hδ : |centeredS s| ≤ 1 := by
      unfold centeredS Mixing.betaWeight
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ s^((3:ℝ)/2-1)*(1-s)^((2:ℝ)-1)),
        show (2:ℝ)-1=1 by norm_num,rpow_one]
      refine mul_le_one₀ (mul_le_one₀ (Real.rpow_le_one hs₀.le hs.2.le (by norm_num))
        hs₁.le (by linarith)) (abs_nonneg _) ?_
      rw [abs_le];constructor <;> linarith [hs.2]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hw₀,Mixing.betaWeight,sub_self,Real.rpow_zero,
      one_mul,show 1-2*q-1= -2*q by ring]
    exact (mul_le_of_le_one_right hw₀ hδ).trans hw
  refine le_trans (b:=∫ s in Ioo (0:ℝ) 1, omegaS q (3/7) * centeredS s)
    (by rw [integral_const_mul,beta_centered.2,mul_zero]) ?_
  apply setIntegral_mono_on (beta_centered.1.integrable.const_mul _) hi measurableSet_Ioo
  intro s hs
  have hs₀ : 0 ≤ Mixing.betaWeight (3/2) 2 s :=
    mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
  rcases le_total (3/7) s with h|h
  · exact mul_le_mul_of_nonneg_right (hm ha hs h) (mul_nonneg hs₀ (sub_nonneg.mpr h))
  exact mul_le_mul_of_nonpos_right (hm hs ha h) (mul_nonpos_of_nonneg_of_nonpos hs₀ (sub_nonpos.mpr h))


end Lp.Arc.Fourier
end

