import ArcLaplace
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Section 2. Euler's product for the fourth moment and strict increase
of each factor on the nonnegative half-line. -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.LogDerivative
variable {q : ℝ}
def momentRatio (q : ℝ) := Gamma (5*q+1) * Gamma (q+1) / Gamma (3*q+1) ^ 2

def theta (q : ℝ) := 1 - 3 / 5 * momentRatio q

end Lp.Arc.Fourier

namespace Lp.Moments.Euler
open Lp.Arc.Fourier
variable {q : ℝ}

theorem second_product (hq : 0 ≤ q) :
    Tendsto (fun n : ℕ => ∏ i ∈ Finset.range (n+1), second q i)
      atTop (𝓝 (momentRatio q)) := by
  have h3 : 0 ≤ 3*q := by positivity
  have h5 : 0 ≤ 5*q := by positivity
  have hg := Gamma_pos_of_pos (show 0 < 3*q+1 by positivity)
  have h := ((gamma_limit h5).mul (gamma_limit hq)).div ((gamma_limit h3).pow 2)
    (by positivity)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq' := Real.rpow_pos_of_pos hn' q
  have h₁ := Finset.prod_pos (s:=Finset.range (n+1)) (fun i _ => piece_pos hq i)
  have h₂ := Finset.prod_pos (s:=Finset.range (n+1)) (fun i _ => piece_pos h3 i)
  have h₃ := Finset.prod_pos (s:=Finset.range (n+1)) (fun i _ => piece_pos h5 i)
  have he (i : ℕ) : second q i = (piece (3*q) i)^2 / (piece (5*q) i * piece q i) := by
    unfold second piece
    rw [show q+1+(i:ℝ) = i+1+q by ring,show 5*q+1+(i:ℝ) = i+1+5*q by ring]
    field_simp
    ring
  simp only [Pi.div_apply,he,Finset.prod_div_distrib,Finset.prod_pow,Finset.prod_mul_distrib,seq]
  have hpow (j : ℕ) : (n:ℝ)^((j:ℝ)*q) = ((n:ℝ)^q)^j := by
    rw [mul_comm,Real.rpow_mul hn'.le, Real.rpow_natCast]
  rw [show (n:ℝ)^(5*q) = ((n:ℝ)^q)^5 by simpa using hpow 5,
    show (n:ℝ)^(3*q) = ((n:ℝ)^q)^3 by simpa using hpow 3]
  field_simp


theorem second_strict (k : ℕ) : StrictMonoOn (fun q => second q k) (Ici 0) := by
  intro x hx y hy h
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have hk : 0 < (k:ℝ)+1 := by positivity
  simp only [second,add_lt_add_iff_left]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_pos (sub_pos.mpr h) (show 0 < 4*((k:ℝ)+1) *
    (((k:ℝ)+1)*(x+y)+6*x*y) by have : 0 < y := hx'.trans_lt h; positivity)
  linarith only [hh]

theorem ratio_strict : StrictMonoOn momentRatio (Ici (0:ℝ)) := by
  intro x hx y hy h
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have he : momentRatio x * second y 0 ≤ momentRatio y * second x 0 := by
    apply le_of_tendsto_of_tendsto ((second_product hx').mul_const (second y 0))
      ((second_product hy').mul_const (second x 0))
    filter_upwards with n
    have h0 : 0 ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.mul_prod_erase _ (second x) h0,← Finset.mul_prod_erase _ (second y) h0]
    have hh := Finset.prod_le_prod (s := (Finset.range (n+1)).erase 0)
      (f:=second x) (g:=second y) (fun _ _ => by unfold second; positivity)
      (fun i _ => (second_strict i hx hy h).le)
    have hxy : 0 ≤ second x 0 * second y 0 := by unfold second; positivity
    linarith only [mul_le_mul_of_nonneg_left hh hxy]
  have hm : 0 < momentRatio x := by
    unfold momentRatio
    exact div_pos (mul_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos (by positivity)))
      (sq_pos_of_pos (Gamma_pos_of_pos (by positivity)))
  exact lt_of_mul_lt_mul_right ((mul_lt_mul_of_pos_left (second_strict 0 hx hy h) hm).trans_le he)
    (by unfold second; positivity)

theorem theta_product (hq : 0 ≤ q) :
    Tendsto (fun n : ℕ => ∏ i ∈ Finset.range (n+1), second q i)
      atTop (𝓝 (5/3*(1-theta q))) := by
  rw [theta,show (5:ℝ)/3 * (1-(1-3/5*momentRatio q))=momentRatio q by ring]
  exact second_product hq

end Lp.Moments.Euler
namespace Lp.Arc.Fourier
open Lp.FourierTail
variable {q : ℝ}
theorem momentRatio_mono : StrictMonoOn momentRatio (Icc (0:ℝ) (1/2)) :=
  fun _ hx _ hy h => Lp.Moments.Euler.ratio_strict hx.1 hy.1 h
theorem theta_range (hq : q ∈ Ioo (0 : ℝ) (1/2)) : theta q ∈ Ioo (0 : ℝ) (2/5) := by
  have hq' : q ∈ Icc (0 : ℝ) (1/2) := ⟨hq.1.le, hq.2.le⟩
  have h0 := momentRatio_mono (left_mem_Icc.mpr (by norm_num)) hq' hq.1
  have h1 := momentRatio_mono hq' (right_mem_Icc.mpr (by norm_num)) hq.2
  have hhalf : momentRatio (1/2) = 5/3 := by
    have ha := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1/2+1)
    unfold momentRatio
    rw [show 5 * (1/2 : ℝ)+1 = 1/2+1+1+1 by norm_num,
      show 3 * (1/2 : ℝ)+1 = 1/2+1+1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1/2+1+1 : ℝ) ≠ 0),
      Real.Gamma_add_one (by norm_num : (1/2+1 : ℝ) ≠ 0)]
    field_simp
    ring
  rw [hhalf] at h1
  rw [show momentRatio 0 = 1 by simp [momentRatio]] at h0
  unfold theta
  constructor <;> linarith

theorem theta_moment (hq : 0 < q) :
    theta q = 1 - (∫ x : ℝ, x ^ 4 * standard q x) / 3 := by
  have h1 := Real.Gamma_pos_of_pos hq
  have h3 := Real.Gamma_pos_of_pos (show 0 < 3*q by positivity)
  have h4 := standard_moment hq (by norm_num : (-1 : ℝ) < 4)
  have hx (x : ℝ) : |x| ^ (4 : ℝ) = x ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, pow_mul]
  simp_rw [hx, show (4 : ℝ) + 1 = 5 by norm_num] at h4
  have hs : sigma q ^ (4 : ℝ) = (Gamma (3*q) / Gamma q) ^ 2 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sigma,
      show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  rw [theta, momentRatio, h4, hs, Gamma_add_one (by positivity : 5*q ≠ 0),
    Gamma_add_one hq.ne', Gamma_add_one (by positivity : 3*q ≠ 0)]
  field_simp

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.theta_range
#print axioms Lp.Arc.Fourier.theta_moment

#print axioms Lp.Moments.Euler.theta_product
#print axioms Lp.Moments.Euler.ratio_strict
