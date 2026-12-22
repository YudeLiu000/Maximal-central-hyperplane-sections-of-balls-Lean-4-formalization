import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Integrating a three-piece upper bound for the oscillatory tail -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Arc.Fourier

variable {a b c d : ℝ} {n : ℕ}

private theorem first_piece (ha : 0 < a) (hd : 0 < d) (n : ℕ) :
    (∫ x in Ioc a (a*(1+d)), ((x-a)/a)^n) = a*d^(n+1)/(n+1) := by
  have hab : a ≤ a*(1+d) := by nlinarith
  simp_rw [div_pow]
  rw [integral_div,← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_right (fun t => t^n) a,integral_pow,
    sub_self,zero_pow (Nat.succ_ne_zero n),sub_zero,show a*(1+d)-a = a*d by ring,
    mul_pow,pow_succ a]
  field_simp

private theorem last_piece (hc : 0 < c) (hd : 0 < d) (hn : 2 ≤ n) :
    IntegrableOn (fun x : ℝ => (c/x)^n) (Ioi (c/d)) ∧
    (∫ x in Ioi (c/d), (c/x)^n) = c*d^(n-1)/(n-1) := by
  have hr := div_pos hc hd
  have hn' : -(n:ℝ) < -1 := by
    have hn₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have he : (fun x : ℝ => (c/x)^n) = (fun x : ℝ => c^n*x^(-(n:ℝ))) := by
    funext x
    rw [div_pow,Real.rpow_neg_natCast,zpow_neg,zpow_natCast,div_eq_mul_inv]
  rw [he]
  refine ⟨(integrableOn_Ioi_rpow_of_lt hn' hr).const_mul _, ?_⟩
  rw [integral_const_mul,integral_Ioi_rpow_of_lt hn' hr,
    show -(n:ℝ)+1 = -((n-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num; ring,
    Real.rpow_neg_natCast,zpow_neg,zpow_natCast,div_pow,inv_div,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,
    neg_div_neg_eq,show c^n = c^(n-1)*c by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]]
  field_simp

private theorem split_integral {f : ℝ → ℝ} (h : IntegrableOn f (Ioi a))
    (hab : a ≤ b) :
    ∫ t in Ioi a, f t = (∫ t in Ioc a b, f t) + ∫ t in Ioi b, f t := by
  have hd : Disjoint (Ioc a b) (Ioi b) :=
    disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 hy
  rw [← Ioc_union_Ioi_eq_Ioi hab,setIntegral_union hd measurableSet_Ioi
    (h.mono_set Ioc_subset_Ioi_self) (h.mono_set (Ioi_subset_Ioi hab))]

theorem envelope_integral {f : ℝ → ℝ} (ha : 0 < a) (hd : 0 < d)
    (hab : a*(1+d) ≤ c/d) (hn : 2 ≤ n)
    (hi : IntegrableOn f (Ioi a))
    (hf : ∀ x ∈ Ioi a, f x ≤ ((x-a)/a)^n ∧ f x ≤ d^n ∧ f x ≤ (c/x)^n) :
    (∫ x in Ioi a, f x) ≤ d^(n-1) * (c*n/(n-1) - a*d*(1+n*d/(n+1))) := by
  have hb : a ≤ a*(1+d) := by nlinarith
  have hc : 0 < c := (div_pos_iff_of_pos_right hd).mp (ha.trans_le (hb.trans hab))
  have hi' := hi.mono_set (Ioi_subset_Ioi hb)
  obtain ⟨ih,eh⟩ := last_piece hc hd hn
  have hi₁ : IntegrableOn (fun t => ((t-a)/a)^n) (Ioc a (a*(1+d))) :=
    (show Continuous (fun t => ((t-a)/a)^n) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hi₂ : IntegrableOn (fun _ : ℝ => d^n) (Ioc (a*(1+d)) (c/d)) :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h₁ := setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self) hi₁ measurableSet_Ioc
    (fun x hx => (hf x hx.1).1)
  have h₂ := setIntegral_mono_on (hi'.mono_set Ioc_subset_Ioi_self) hi₂ measurableSet_Ioc
    (fun x hx => (hf x (hb.trans_lt hx.1)).2.1)
  have h₃ := setIntegral_mono_on (hi'.mono_set (Ioi_subset_Ioi hab)) ih measurableSet_Ioi
    (fun x hx => (hf x ((hb.trans hab).trans_lt hx)).2.2)
  rw [first_piece ha hd] at h₁
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h₂
  rw [eh] at h₃
  rw [split_integral hi hb,split_integral hi' hab]
  apply (add_le_add h₁ (add_le_add h₂ h₃)).trans_eq
  have hn' : (1:ℝ) < n := by exact_mod_cast show 1 < n by omega
  rw [show d^(n+1) = d^(n-1)*d^2 by rw [← pow_add]; congr 1; omega,
    show d^n = d^(n-1)*d by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]]
  rw [show c*n/(n-1) = c + c/(n-1) by
    rw [div_eq_iff (by linarith : (n:ℝ)-1 ≠ 0),add_mul,div_mul_cancel₀ _ (by linarith)]
    ring]
  field_simp
  ring

end Lp.Arc.Fourier
end

