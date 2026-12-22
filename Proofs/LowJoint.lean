import LowFinite
import LowWeight

/-! The r-dimensional exponential substitution followed by integration
in t=E₁. Only the final simplex evaluation will use iterated integrals. -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Low.AllDim
open Overlap (J)
open Curv
variable {p t u a M : ℝ} {r h : ℕ}
set_option maxHeartbeats 800000

/-- A continuous integrand on the closed box, vanishing outside the
simplex in the positive orthant, is integrable there. -/
theorem simplex_integrable {f : (Fin r → ℝ) → ℝ}
    (hc : ContinuousOn f (Set.univ.pi fun _ => Icc (0:ℝ) u))
    (hz : ∀ x ∈ orthant r, u ≤ ∑ i, x i → f x = 0) :
    IntegrableOn f (orthant r) := by
  let K : Set (Fin r → ℝ) := Set.univ.pi fun _ => Icc (0:ℝ) u
  have hk : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hi : Integrable (K.indicator f) := (integrable_indicator_iff hk.measurableSet).mpr
    (hc.integrableOn_compact hk)
  apply hi.integrableOn.congr
  filter_upwards [ae_restrict_mem (orthant_meas r)] with x hx
  by_cases h : u ≤ ∑ i, x i
  · simp [Set.indicator,hz _ hx h]
  have hm : x ∈ K := by
    apply Set.mem_univ_pi.mpr
    intro i
    exact ⟨(orthant_pos hx i).le,
      (Finset.single_le_sum (f := x) (fun j _ => (orthant_pos hx j).le)
        (Finset.mem_univ i)).trans (le_of_not_ge h)⟩
  exact indicator_of_mem hm _

def xprod (p : ℝ) (x : Fin r → ℝ) := ∏ i, (x i)^(p-1)
def powers (p : ℝ) (x : Fin r → ℝ) := ∑ i, (x i)^p

theorem xprod_cont (hp : 2 < p) : Continuous (@xprod r p) := by
  have hp₁ : 0 ≤ p-1 := by linarith
  unfold xprod
  exact continuous_finset_prod _ fun i _ => (continuous_rpow_const hp₁).comp (continuous_apply i)

theorem powers_cont (hp : 2 < p) : Continuous (@powers r p) := by
  have hp₁ : 0 ≤ p := by linarith
  unfold powers
  exact continuous_finset_sum _ fun i _ => (continuous_rpow_const hp₁).comp (continuous_apply i)

theorem powers_nonneg (p : ℝ) {x : Fin r → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ powers p x := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hx i) _)

theorem xprod_nonneg (p : ℝ) {x : Fin r → ℝ} (hx : x ∈ orthant r) :
    0 ≤ xprod p x := Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (orthant_pos hx i).le _)

def joint (p u : ℝ) (h : ℕ) (t : ℝ) (x : Fin r → ℝ) : ℝ :=
  ((p*t)^r * (t^(1/p))^h * exp (-(t*powers p x))) *
    (xprod p x * cut h (u-∑ i, x i))

theorem joint_nonneg (hp : 2 < p) (ht : 0 < t) (h : ℕ) (u : ℝ)
    {x : Fin r → ℝ} (hx : x ∈ orthant r) : 0 ≤ joint p u h t x := by
  have hx' := xprod_nonneg p hx
  have hp₀ : 0 < p := by linarith
  unfold joint cut
  positivity

theorem joint_cont (hp : 2 < p) (h : ℕ) (u : ℝ) :
    Continuous (Function.uncurry (joint (r := r) p u h)) := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 ≤ 1/p := (one_div_pos.mpr hp₀).le
  have hprod := xprod_cont (r := r) hp
  have hpow := powers_cont (r := r) hp
  unfold Function.uncurry joint cut
  fun_prop (disch := positivity)

theorem joint_int (hp : 2 < p) (hh : h ≠ 0) (t u : ℝ) :
    IntegrableOn (joint (r := r) p u h t) (orthant r) := by
  apply simplex_integrable (u := u)
  · exact ((joint_cont (r := r) hp h u).comp (continuous_const.prodMk continuous_id)).continuousOn
  intro x _ hx
  rw [joint,cut,max_eq_right (sub_nonpos.mpr hx),zero_pow hh,mul_zero,mul_zero]

/-- The transformed negative radii divided by the first radius are xᵢ. -/
theorem normalized_ratio (hp : 2 < p) (ht : 0 < t) {x : Fin r → ℝ} (hx : x ∈ orthant r)
    (i : Fin r) : R p (ratio_map p t x i) / R p t = x i := by
  have hp₀ : 0 < p := by linarith
  have hx' := orthant_pos hx i
  rw [R,R,div_div_div_cancel_right₀ (Jpos hp).ne',ratio_map,Real.mul_rpow ht.le (Real.rpow_nonneg hx'.le p),
    ← Real.rpow_mul hx'.le,mul_one_div_cancel hp₀.ne',Real.rpow_one,
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht _).ne']

theorem radius_ratio (hp : 2 < p) (ht : 0 < t) {x : Fin r → ℝ} (hx : x ∈ orthant r)
    (i : Fin r) : (ratio_map p t x i)^(1/p) = t^(1/p) * x i := by
  have hr := normalized_ratio hp ht hx i
  rw [R,R,div_div_div_cancel_right₀ (Jpos hp).ne',
    div_eq_iff (Real.rpow_pos_of_pos ht _).ne',mul_comm (x i)] at hr
  exact hr

theorem joint_slice (hp : 2 < p) (ht : 0 < t) (u : ℝ) (h r : ℕ) :
    signed p 0 r (cut h) (u*t^(1/p)) =
      ∫ x in orthant r, joint p u h t x := by
  have hi := (sample_integral hp (cut_grows h le_rfl) (fun _ => by unfold cut; positivity)
      (le_refl r) (u*t^(1/p))).2
  rw [Nat.sub_self] at hi
  rw [← hi,ratio_substitution hp ht]
  apply setIntegral_congr_fun (orthant_meas r)
  intro x hx
  have hc : signedSum p r (ratio_map p t x) = -(t^(1/p) * ∑ i, x i) := by
    rw [signedSum,Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [if_pos i.isLt,neg_one_mul,radius_ratio hp ht hx]
  have hcut : cut h (u*t^(1/p) + signedSum p r (ratio_map p t x)) =
      (t^(1/p))^h * cut h (u-∑ i, x i) := by
    rw [hc,show u*t^(1/p) + -(t^(1/p) * ∑ i, x i) = t^(1/p)*(u-∑ i, x i) by ring]
    exact cut_scale (p:=p) (Real.rpow_pos_of_pos ht _) h _
  dsimp only
  rw [hcut,joint,xprod,powers]
  ring

theorem joint_integrable (hp : 2 < p) (hh : h ≠ 0) (u : ℝ) :
    Integrable (Function.uncurry (joint (r := r) p u h))
      (exponential.prod (volume.restrict (orthant r))) := by
  apply (integrable_prod_iff (joint_cont hp h u).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fun t => joint_int hp hh t u),?_⟩
  have hi := (signed_growth hp (cut_grows h le_rfl) 0 r).int hp u 0
  rw [← exp_power_map hp] at hi
  have hi' := (integrable_map_measure hi.aestronglyMeasurable
    (by fun_prop : AEMeasurable (fun t : ℝ => t^(1/p)) exponential)).mp hi
  apply hi'.congr
  filter_upwards [exponential_pos] with t ht
  change signed p 0 r (cut h) (0+u*t^(1/p)) = _
  rw [zero_add,joint_slice hp ht]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (orthant_meas r)] with x hx
  exact (Real.norm_of_nonneg (joint_nonneg hp ht h u hx)).symm

/-- Perform the integral in the first exponential t, after the
simultaneous ratio substitution. -/
theorem time_moment (hp : 2 < p) (ha : 0 ≤ a) (h r : ℕ) :
    (∫ t, (p*t)^r * (t^(1/p))^h * exp (-(t*a)) ∂exponential) =
      pref p h r * (m p h * J p ^ h) / (1+a)^(1+(h:ℝ)/p+r) := by
  have hp₀ : 0 < p := by linarith
  have hpos : 0 < 1+a := by positivity
  rw [← weight_moment hp,weight_gamma hp,exp_integral]
  calc
    _ = p^r * ∫ t, wt 1 (1+a) ((h:ℝ)/p+r) t ∂posVol := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      rw [wt,Real.rpow_one,Real.rpow_add ht',Real.rpow_natCast,
        show (h:ℝ)/p = 1/p*h by ring,Real.rpow_mul ht'.le,Real.rpow_natCast,
        mul_pow,show -(1+a)*t = -t + -(t*a) by ring,Real.exp_add]
      ring
    _ = _ := by
      have hn : -1 < (h:ℝ)/p+r := by
        have hr : 0 ≤ (h:ℝ)/p+r := by positivity
        linarith
      rw [wt_integral one_pos hpos hn,div_one,div_one,div_one,
        show (h:ℝ)/p+r+1 = 1+(h:ℝ)/p+r by ring,Real.rpow_neg hpos.le]
      field_simp

def simplex_density (p a u : ℝ) (h : ℕ) (M : ℝ) (x : Fin r → ℝ) : ℝ :=
  xprod p x * (cut h (u-∑ i, x i) / (1+(a+powers p x))^M)

theorem ratios_after_time (hp : 2 < p) (hh : h ≠ 0) (u : ℝ) (r : ℕ) :
    (∫ v, signed p 0 r (cut h) (u*v) ∂radii p) =
      pref p h r * (m p h * J p ^ h) *
        ∫ x in orthant r, simplex_density p 0 u h (1+(h:ℝ)/p+r) x := by
  rw [exponential_radii hp]
  calc
    _ = ∫ t, (∫ x in orthant r, joint p u h t x) ∂exponential := by
      apply integral_congr_ae
      filter_upwards [exponential_pos] with t ht
      exact joint_slice hp ht u h r
    _ = _ := by
      rw [integral_integral_swap (joint_integrable hp hh u),← integral_const_mul]
      apply setIntegral_congr_fun (orthant_meas r)
      intro x hx
      have ha := powers_nonneg p (x:=x) (fun i => (orthant_pos hx i).le)
      dsimp only [joint,simplex_density]
      rw [integral_mul_const,time_moment hp ha,zero_add]
      ring

end Lp.Low.AllDim
end

#print axioms Lp.Low.AllDim.ratios_after_time
