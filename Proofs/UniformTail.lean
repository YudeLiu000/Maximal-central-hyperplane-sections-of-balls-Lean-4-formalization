import SineComparison
import QuadraticMain
import LimitExponent
import UniformEnvelope

/-! # Explicit integrated bound for the tail beyond the first zero -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Bounds

variable {q x : ℝ} {n : ℕ}

theorem radius_chain (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    9/5 < π/√3 ∧ π/√3 ≤ rho q := by
  have hr : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < √3 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]
    have hs : √3 < 1.74 := by nlinarith
    linarith [Real.pi_gt_d2]
  have ht := theta_range hq
  have h₁ : 0 < 3*(2+5*theta q) := by linarith [ht.1]
  have h₂ : π^2/6 ≤ 2*π^2 / (3*(2+5*theta q)) := by
    rw [div_le_div_iff₀ (by norm_num) h₁]
    linarith only [mul_le_mul_of_nonneg_left (show 3*(2+5*theta q) ≤ 12 by linarith [ht.2])
      (sq_nonneg π)]
  have hs : (π/√3)^2 ≤ rho q ^ 2 := by
    rw [div_pow,hr]
    linarith only [h₂.trans (first_radius_pi hq)]
  exact le_of_sq_le_sq hs (first_zero hq).1.le

theorem radius_beyond (hq : q ∈ Ioo (0:ℝ) (1/2)) : 9/5 ≤ rho q :=
  (radius_chain hq).1.le.trans (radius_chain hq).2

theorem tail_one (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : rho q ≤ x) :
    |chi q x| ≤ (x-9/5)/(9/5) ∧ |chi q x| ≤ lam ∧ |chi q x| ≤ Lp.Moments.C q/x := by
  have hρ := radius_beyond hq
  have hx₀ := hρ.trans hx
  have h := chi_beyond hq hx
  have he : 2 * standard q 0 = Lp.Moments.C q := by
    rw [standard,mul_zero,abs_zero,Real.zero_rpow (one_div_pos.mpr hq.1).ne',neg_zero,
      Real.exp_zero,Lp.Moments.C_eq hq.1,add_comm (1:ℝ) q]
    ring
  rw [he] at h
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
  refine ⟨?_,chi_oscillation hq hx,?_⟩
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 9/5),mul_comm]
    exact (mul_le_mul_of_nonneg_right hx₀ (abs_nonneg _)).trans
      (h₂.trans (sub_le_sub_left hρ _))
  rw [le_div_iff₀ (by linarith : 0 < x),mul_comm]
  exact h₁

theorem tail_integral_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hn : 4 ≤ n) :
    |∫ x in Ioi (rho q), chi q x ^ n| ≤ lam^(n-1) * bracket (Lp.Moments.C q) lam n := by
  let f := (Ioi (rho q)).indicator (fun x => |chi q x ^ n|)
  have he : Ioi (9/5:ℝ) ∩ Ioi (rho q) = Ioi (rho q) :=
    inter_eq_self_of_subset_right (Ioi_subset_Ioi (radius_beyond hq))
  have hi : IntegrableOn f (Ioi (9/5:ℝ)) := by
    unfold IntegrableOn f
    rw [integrable_indicator_iff measurableSet_Ioi,IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi,inter_comm,he]
    exact ((first_data hq).tail_integrable hn).abs
  have hd := lam_pos
  have hC : 1/√3 < Lp.Moments.C q := by
    rw [← Moments.endpoints.1]
    exact Moments.C_strict (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self hq) hq.1
  have hC₀ : 0 < Lp.Moments.C q := lt_trans (by positivity) hC
  have hh : 9/5*(1+lam) < Lp.Moments.C q/lam := by
    rw [lt_div_iff₀ hd]
    have h₁ : 1/2 < 1/√3 := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
    refine lt_trans ?_ (h₁.trans hC)
    nlinarith [lam_sq,sq_nonneg (lam-2/9)]
  have hf (x : ℝ) (hx : x ∈ Ioi (9/5:ℝ)) :
      f x ≤ ((x-9/5)/(9/5))^n ∧ f x ≤ lam^n ∧ f x ≤ (Lp.Moments.C q/x)^n := by
    by_cases hx' : x ∈ Ioi (rho q)
    · obtain ⟨h₁,h₂,h₃⟩ := tail_one hq (mem_Ioi.mp hx').le
      rw [show f x = |chi q x|^n by simp [f,hx',abs_pow]]
      exact ⟨pow_le_pow_left₀ (abs_nonneg _) h₁ _,pow_le_pow_left₀ (abs_nonneg _) h₂ _,
        pow_le_pow_left₀ (abs_nonneg _) h₃ _⟩
    rw [show f x = 0 from indicator_of_notMem hx' _]
    have hx₁ := sub_pos.mpr (mem_Ioi.mp hx)
    have hx₂ : 0 < x := by linarith
    exact ⟨by positivity,by positivity,by positivity⟩
  apply le_trans _ (envelope_integral (by norm_num) hd hh.le (by omega : 2 ≤ n) hi hf)
  unfold f
  rw [setIntegral_indicator measurableSet_Ioi,he]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := volume.restrict (Ioi (rho q)))
      (fun x => chi q x ^ n))

/-- This is √(2/π) n^(5/2) λ^(n-1), written without real powers. -/
def tail_prefactor (n : ℕ) := (n:ℝ)^2 * FourierTail.coeff n * lam^(n-1)

theorem prefactor_sq (n : ℕ) : π * tail_prefactor n ^ 2 = 2 * tailFactor n := by
  rw [tail_prefactor,mul_pow,mul_pow,FourierTail.coeff,Real.sq_sqrt (by positivity),
    ← pow_mul lam,mul_comm (n-1),pow_mul,lam_sq,div_pow,one_pow,tailFactor]
  field_simp

theorem prefactor_strict {m n : ℕ} (hm : 6 ≤ m) (hmn : m < n) :
    tail_prefactor n < tail_prefactor m := by
  have hm' : (6:ℝ) ≤ m := by exact_mod_cast hm
  have hh : 0 < (m:ℝ) := by linarith
  have hf : tailFactor (m+1) < tailFactor m := by
    have hpow : ((m:ℝ)+1)^5 < 21*(m:ℝ)^5 := by
      calc
        _ ≤ (7/6*(m:ℝ))^5 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ < _ := by
          rw [mul_pow]
          exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    unfold tailFactor
    rw [Nat.cast_succ, show m+1 - 1 = m - 1 + 1 by omega, pow_succ (21:ℝ) (m-1)]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_lt_mul_of_pos_right hpow (show (0:ℝ) < 21^(m-1) by positivity)]
  have h := (tailFactor_le (show 6 ≤ m+1 by omega) hmn).trans_lt hf
  have hl : 0 ≤ tail_prefactor m := by
    unfold tail_prefactor FourierTail.coeff
    have := lam_pos
    positivity
  by_contra! he
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl he 2) Real.pi_pos.le
  rw [prefactor_sq,prefactor_sq] at hs
  linarith

theorem prefactor_decreasing {m n : ℕ} (hm : 6 ≤ m) (hmn : m ≤ n) :
    tail_prefactor n ≤ tail_prefactor m := by
  rcases hmn.eq_or_lt with h|h
  · exact h ▸ le_rfl
  exact (prefactor_strict hm h).le

theorem bracket_strict {C : ℝ} (hC : 0 ≤ C) :
    StrictAntiOn (bracket C lam) (Ici 6) := by
  intro x hx y _ hxy
  have hx₀ : (6:ℝ) ≤ x := hx
  have hx₁ : 0 < x-1 := by linarith
  have hy₁ : 0 < y-1 := by linarith
  have hd := lam_pos
  unfold bracket
  refine lt_of_le_of_lt (sub_le_sub ?_ le_rfl) (sub_lt_sub_left ?_ _)
  · rw [div_le_div_iff₀ hy₁ hx₁]
    linarith only [mul_le_mul_of_nonneg_left hxy.le hC]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  refine add_lt_add_of_le_of_lt le_rfl ?_
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith only [mul_lt_mul_of_pos_right hxy hd]

theorem bracket_decreasing {C : ℝ} (hC : 0 ≤ C) :
    AntitoneOn (bracket C lam) (Ici 6) := (bracket_strict hC).antitoneOn
theorem exact_majorant (hq : q ∈ Ioo (0:ℝ) (1/2)) (hn : 4 ≤ n) :
    (n:ℝ)^2*|W n q - FourierTail.main (chi q) (rho q) n| ≤
      tail_prefactor n * bracket (Lp.Moments.C q) lam n := by
  have hc : 0 ≤ FourierTail.coeff n := Real.sqrt_nonneg _
  rw [tail_prefactor,(first_data hq).difference hn,abs_mul,abs_of_nonneg hc,← mul_assoc,
    mul_assoc ((n:ℝ)^2*FourierTail.coeff n)]
  exact mul_le_mul_of_nonneg_left (tail_integral_bound hq hn) (by positivity)

theorem uniform_majorant (hq : q ∈ Ioo (0:ℝ) (1/2)) (hC : Lp.Moments.C q ≤ 0.59)
    (hn : 6 ≤ n) :
    ∃ C d t : ℝ, C ≤ 0.59 ∧ 0 ≤ d ∧ d^2 = 1/21 ∧ 0 ≤ t ∧
      3.14*t^2 ≤ 2*tailFactor n ∧
      (n:ℝ)^2*|W n q - FourierTail.main (chi q) (rho q) n| ≤ t*bracket C d n := by
  have hh := lam_pos
  refine ⟨Lp.Moments.C q,lam,tail_prefactor n,hC,hh.le,lam_sq,?_,?_,exact_majorant hq (by omega)⟩
  · unfold tail_prefactor FourierTail.coeff
    positivity
  exact (mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (sq_nonneg _)).trans_eq (prefactor_sq n)

theorem highTests :
    HighTests (fun p => theta (1/p)) (fun n p => W n (1/p))
      (fun n p => FourierTail.main (chi (1/p)) (rho (1/p)) n) := by
  have h₂ (p : ℝ) (hp : 10 ≤ p) : 1/p ∈ Ioo (0:ℝ) (1/2) :=
    ⟨one_div_pos.mpr (by linarith),one_div_lt_one_div_of_lt two_pos (by linarith)⟩
  exact ⟨fun _ hp => Numerical.theta_p10 hp,
    fun _ p hn hp => (mainpart (h₂ p hp) (by omega)).1,
    fun _ p hn hp => main_quadratic (h₂ p hp) (Numerical.theta_p10 hp).1 (by omega),
    fun _ p hn hp => uniform_majorant (h₂ p hp) (Numerical.C_p10 hp).2.le hn,
    fun p hp => even_remainder (h₂ p hp) (by decide) (by decide)⟩

theorem tail_at_cut (hq : q ∈ Ioo (0:ℝ) (1/2)) (hC : Lp.Moments.C q ≤ 0.59)
    (hn : 6 ≤ n) :
    (n:ℝ)^2*|W n q - FourierTail.main (chi q) (rho q) n| ≤
      if n = 6 then (9:ℝ)/1000 else (1:ℝ)/400 := by
  have hl := lam_pos
  have ht (k : ℕ) : 0 ≤ tail_prefactor k := by unfold tail_prefactor FourierTail.coeff; positivity
  have hs (k : ℕ) : 3.14*tail_prefactor k^2 ≤ 2*tailFactor k :=
    (mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (sq_nonneg _)).trans_eq (prefactor_sq k)
  apply le_trans (exact_majorant hq (by omega))
  have hb {m : ℕ} (hm : 6 ≤ m) (hmn : m ≤ n) :
      bracket (Lp.Moments.C q) lam n ≤ bracket (Lp.Moments.C q) lam m := by
    apply bracket_decreasing (Lp.Moments.C_pos hq.1.le).le
    · exact mem_Ici.mpr (by exact_mod_cast hm)
    · exact mem_Ici.mpr (by exact_mod_cast hn)
    exact_mod_cast hmn
  split
  · have h₁ := prefactor_decreasing (by decide : 6 ≤ 6) hn
    have h₂ : tail_prefactor 6 ≤ 0.035 := by
      have hh : 2*tailFactor 6 < 3.14*0.035^2 := by norm_num [tailFactor]
      nlinarith only [hs 6,hh,sq_nonneg (tail_prefactor 6-0.035)]
    have h₃ : bracket (Lp.Moments.C q) lam n ≤ 0.243 := by
      apply le_trans (hb (by decide : 6 ≤ 6) hn)
      norm_num
      exact (bracket_bound hC hl.le lam_sq (by norm_num : (6:ℝ) ≤ 6) le_rfl).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left h₃ (ht n)).trans (by linarith)
  · have hn' : 7 ≤ n := by omega
    have h₁ := prefactor_decreasing (by decide : 6 ≤ 7) hn'
    have h₂ : tail_prefactor 7 ≤ 0.0112 := by
      have hh : 2*tailFactor 7 < 3.14*0.0112^2 := by norm_num [tailFactor]
      nlinarith only [hs 7,hh,sq_nonneg (tail_prefactor 7-0.0112)]
    have h₃ : bracket (Lp.Moments.C q) lam n ≤ 0.222 := by
      apply le_trans (hb (by decide : 6 ≤ 7) hn')
      norm_num
      exact (bracket_bound hC hl.le lam_sq (by norm_num : (6:ℝ) ≤ 7) le_rfl).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left h₃ (ht n)).trans (by linarith)
theorem uniformdiag {p : ℝ} (hn : 6 ≤ n) (hp : 10 ≤ p) :
    |Bounds.A (theta (1/p))/(1-W n (1/p)) - (n:ℝ)| < 1/8 := by
  have hq : 1/p ∈ Ioo (0:ℝ) (1/2) :=
    ⟨one_div_pos.mpr (by linarith),one_div_lt_one_div_of_lt two_pos (by linarith)⟩
  apply uniform_of_tail hq (Numerical.theta_p10 hp).1 hn
  exact tail_at_cut hq (Numerical.C_p10 hp).2.le hn

end Lp.Arc.Fourier
end

#print axioms Lp.Arc.Fourier.highTests
#print axioms Lp.Arc.Fourier.uniformdiag


#print axioms Lp.Arc.Fourier.exact_majorant
#print axioms Lp.Arc.Fourier.bracket_decreasing
#print axioms Lp.Arc.Fourier.prefactor_decreasing
