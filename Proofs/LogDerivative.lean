import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import MaximalSections
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.Deriv

/-! The first Euler product from §2, its locally uniformly convergent derivative,
and the logarithmic derivative of W₂. -/
noncomputable section
open Set Filter Topology Real
namespace Lp
namespace LogDerivative

def psi := deriv (Real.log ∘ Real.Gamma)

theorem differentiable_logGamma {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (Real.log ∘ Real.Gamma) x := by
  have hΓ : DifferentiableAt ℝ Real.Gamma x := by
    apply Real.differentiableAt_Gamma
    intro n
    exact ne_of_gt ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans_lt hx)
  exact (hΓ.hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne').differentiableAt

theorem psi_mono : MonotoneOn psi (Ioi 0) :=
  Real.convexOn_log_Gamma.monotoneOn_deriv fun _ hx => differentiable_logGamma hx

theorem psi_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => Real.log (Real.Gamma y)) (psi x) x :=
  (differentiable_logGamma hx).hasDerivAt

theorem psi_succ {x : ℝ} (hx : 0 < x) : psi (x + 1) = psi x + x⁻¹ := by
  have h₁ : HasDerivAt (fun t => Real.log (Real.Gamma (t+1))) (psi (x+1)) x := by
    simpa only [mul_one, Function.comp_def] using
      (psi_deriv (show 0 < x + 1 by positivity)).comp x ((hasDerivAt_id' x).add_const 1)
  have h₂ : HasDerivAt (fun t => Real.log (Real.Gamma (t+1))) (psi x + x⁻¹) x := by
    apply ((psi_deriv hx).add (Real.hasDerivAt_log hx.ne')).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with t ht
    change Real.log (Real.Gamma (t+1)) = Real.log (Real.Gamma t) + Real.log t
    rw [Real.Gamma_add_one ht.ne', Real.log_mul ht.ne' (Real.Gamma_pos_of_pos ht).ne', add_comm]
  exact h₁.unique h₂

def kappa := Real.log (Real.sqrt 2) - Real.log (Real.sqrt (2/Real.pi)) - Real.log 3 / 2

theorem log_pair_eq {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    Real.log (W 2 q) = kappa + (Real.log (Real.Gamma (3*q+1)) -
      3 * Real.log (Real.Gamma (q+1))) / 2 - q * Real.log 2 := by
  have hq₀ := hq.1
  have h₁ := Real.Gamma_pos_of_pos (show 0 < q + 1 by positivity)
  have h₃ := Real.Gamma_pos_of_pos (show 0 < 3*q+1 by positivity)
  have h₄ : 0 < Real.Gamma (3*q+1) / (3*Real.Gamma (q+1)) := by positivity
  have h₅ := Real.sqrt_pos.mpr h₄
  rw [W_two_eq hq, pairLimitFn, add_comm (1:ℝ) q, Real.log_div (by positivity) (by positivity),
    Real.log_inv, Real.log_div (by positivity) (by positivity), Real.log_rpow two_pos q,
    Real.log_mul (by positivity) (by positivity), Real.log_div h₁.ne' h₅.ne',
    Real.log_sqrt h₄.le, Real.log_div h₃.ne' (by positivity), Real.log_mul (by norm_num) h₁.ne']
  unfold kappa
  ring

end LogDerivative

namespace Moments
variable {q : ℝ}
def C (q : ℝ) := √(Gamma (3*q+1) / (3*Gamma (q+1)^3))

theorem C_pos (hq : 0 ≤ q) : 0 < C q := by
  have h₃ := Real.Gamma_pos_of_pos (by positivity : 0 < 3*q+1)
  have := Real.Gamma_pos_of_pos (by positivity : 0 < q+1)
  unfold C
  positivity

theorem log_formula (hq : 0 ≤ q) : log (C q) =
    (log (Gamma (3*q+1)) - 3*log (Gamma (q+1)) - log 3)/2 := by
  have h1 := Real.Gamma_pos_of_pos (show 0 < q+1 by positivity)
  have h3 := Real.Gamma_pos_of_pos (show 0 < 3*q+1 by positivity)
  rw [C,Real.log_sqrt (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  ring

def term (q : ℝ) (k : ℕ) := 3*q/(((k:ℝ)+1+q)*((k:ℝ)+1+3*q))

theorem term_sum (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasSum (term q) (3*q*Bounds.S (2*q) (q^2)) := by
  have he : term q = (fun k => 3*q * Bounds.summand (2*q) (q^2) k) := by
    funext k
    rw [term,Bounds.summand,show ((k:ℝ)+1+2*q)^2-q^2=
      ((k:ℝ)+1+q)*((k:ℝ)+1+3*q) by ring,mul_one_div]
  rw [he]
  exact (Bounds.series_sum (x := 2*q) (y := q^2)
    (by linarith [hq.1]) (by nlinarith [hq.1,hq.2])).1.hasSum.mul_left _

namespace Euler

def piece (q : ℝ) (i : ℕ) := (q+1+i)/(1+i:ℝ)
def seq (q : ℝ) (n : ℕ) := (n:ℝ)^q / ∏ i ∈ Finset.range (n+1), piece q i
def first (q : ℝ) (i : ℕ) := ((i:ℝ)+1+q)^3/(((i:ℝ)+1)^2*((i:ℝ)+1+3*q))
def second (q : ℝ) (i : ℕ) := 1+4*q^2/(((i:ℝ)+1+q)*((i:ℝ)+1+5*q))

theorem gamma_limit_open (hq : -1 < q) : Tendsto (seq q) atTop (𝓝 (Gamma (q+1))) := by
  have h := (GammaSeq_tendsto_Gamma (q+1)).div (GammaSeq_tendsto_Gamma 1)
    (Gamma_pos_of_pos zero_lt_one).ne'
  rw [Gamma_one,div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h₁ : 0 < ∏ i ∈ Finset.range (n+1), (1+(i:ℝ)) :=
    Finset.prod_pos fun i _ => by linarith [Nat.cast_nonneg (α:=ℝ) i]
  have h₂ : 0 < ∏ i ∈ Finset.range (n+1), (q+1+(i:ℝ)) :=
    Finset.prod_pos fun i _ => by linarith [Nat.cast_nonneg (α:=ℝ) i]
  simp only [Pi.div_apply,seq,piece,GammaSeq,Finset.prod_div_distrib,Real.rpow_add hn',Real.rpow_one]
  field_simp

theorem gamma_limit (hq : 0 ≤ q) : Tendsto (seq q) atTop (𝓝 (Gamma (q+1))) :=
  gamma_limit_open (by linarith)

theorem piece_pos_open (hq : -1 < q) (i : ℕ) : 0 < piece q i := by
  exact div_pos (by linarith [Nat.cast_nonneg (α:=ℝ) i]) (by positivity)

theorem piece_pos (hq : 0 ≤ q) (i : ℕ) : 0 < piece q i := by unfold piece; positivity

theorem first_product (hq : -(1:ℝ)/6 < q) :
    Tendsto (fun n : ℕ => ∏ i ∈ Finset.range (n+1), first q i) atTop (𝓝 (3*C q^2)) := by
  have h1 : -1 < q := by linarith
  have h3 : -1 < 3*q := by linarith
  have hg := Gamma_pos_of_pos (show 0 < q+1 by linarith)
  have hg' := Gamma_pos_of_pos (show 0 < 3*q+1 by linarith)
  have h := (gamma_limit_open h3).div ((gamma_limit_open h1).pow 3) (by positivity)
  rw [C,Real.sq_sqrt (by positivity : 0 ≤ Gamma (3*q+1)/(3*Gamma (q+1)^3)),
    show 3*(Gamma (3*q+1)/(3*Gamma (q+1)^3)) = Gamma (3*q+1)/Gamma (q+1)^3 by ring]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq' := Real.rpow_pos_of_pos hn' q
  have h₁ := Finset.prod_pos (s:=Finset.range (n+1)) (fun i _ => piece_pos_open h1 i)
  have h₂ := Finset.prod_pos (s:=Finset.range (n+1)) (fun i _ => piece_pos_open h3 i)
  have he (i : ℕ) : first q i = (piece q i)^3 / piece (3*q) i := by
    have ht : 0 < (i:ℝ)+1+3*q := by linarith [Nat.cast_nonneg (α:=ℝ) i]
    unfold first piece
    rw [show q+1+(i:ℝ) = i+1+q by ring,show 3*q+1+(i:ℝ) = i+1+3*q by ring,
      add_comm 1 (i:ℝ)]
    field_simp
  simp only [Pi.div_apply,he,Finset.prod_div_distrib,Finset.prod_pow,seq]
  have hpow : (n:ℝ)^(3*q) = ((n:ℝ)^q)^3 := by
    rw [mul_comm 3 q,Real.rpow_mul hn'.le,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  rw [hpow]
  field_simp

def logPiece (i : ℕ) (q : ℝ) := log (first q i) / 2

theorem piece_diff (i : ℕ) (hq : -(1:ℝ)/6 < q) :
    HasDerivAt (logPiece i) (term q i) q := by
  let k := (i:ℝ)+1
  have hk : 0 < k := by unfold k; positivity
  have ht : 0 < k+q := by unfold k; linarith [Nat.cast_nonneg (α:=ℝ) i]
  have ht' : 0 < k+3*q := by unfold k; linarith [Nat.cast_nonneg (α:=ℝ) i]
  have h₁ := (((hasDerivAt_id' q).const_add k).log ht.ne').const_mul 3
  have h₂ := ((((hasDerivAt_id' q).const_mul 3).const_add k).log ht'.ne')
  have H := ((h₁.sub (h₂.const_add (2*log k))).div_const 2)
  refine (H.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hq] with x hx
    change log ((k+x)^3/(k^2*(k+3*x))) / 2 =
      (3*log (k+x) - (2*log k + log (k+3*x)))/2
    have ha : 0 < k+x := by unfold k; linarith [Nat.cast_nonneg (α:=ℝ) i]
    have hb : 0 < k+3*x := by unfold k; linarith [Nat.cast_nonneg (α:=ℝ) i]
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity)
      hb.ne', Real.log_pow,Real.log_pow]
    push_cast
    rfl
  · unfold term
    dsimp [k] at ht ht' ⊢
    field_simp [ht.ne',ht'.ne']
    ring

def partialLog (n : ℕ) (x : ℝ) :=
  (∑ i ∈ Finset.range n, logPiece i x) - log 3 / 2

theorem log_limit (hq : -(1:ℝ)/6 < q) :
    Tendsto (fun n => partialLog n q) atTop (𝓝 (log (C q))) := by
  have hc : 0 < C q := by
    have h₁ := Gamma_pos_of_pos (show 0 < q+1 by linarith)
    have h₃ := Gamma_pos_of_pos (show 0 < 3*q+1 by linarith)
    unfold C
    positivity
  have h := (((first_product hq).log (by positivity)).div_const 2).sub_const (log 3/2)
  rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity),Real.log_pow,
    show (log 3 + ((2:ℕ):ℝ) * log (C q))/2-log 3/2 = log (C q) by push_cast;ring] at h
  refine (tendsto_add_atTop_iff_nat 1).mp (h.congr' (Eventually.of_forall fun n => ?_))
  simp only [partialLog,logPiece,← Finset.sum_div]
  rw [Real.log_prod _ _ (fun i _ => by
    have ht : 0 < (i:ℝ)+1+3*q := by linarith [Nat.cast_nonneg (α:=ℝ) i]
    have hu : 0 < (i:ℝ)+1+q := by linarith [Nat.cast_nonneg (α:=ℝ) i]
    unfold first
    positivity)]

theorem uniform_term {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (k : ℕ) :
    ‖term x k‖ ≤ 3*Bounds.summand 0 0 k := by
  have hx' := hx.1
  rw [term,Real.norm_of_nonneg (by positivity),Bounds.summand,add_zero,sub_zero,← mul_div_assoc]
  exact div_le_div₀ (by norm_num) (by linarith [hx.2])
    (by positivity) (by nlinarith [Nat.cast_nonneg (α:=ℝ) k])

theorem uniform_open {x : ℝ} (hx : x ∈ Ioo (-(1:ℝ)/6) 1) (k : ℕ) :
    ‖term x k‖ ≤ 12*Bounds.summand 0 0 k := by
  have hk := Nat.cast_nonneg (α:=ℝ) k
  have hl : (k+1:ℝ)/2 ≤ (k:ℝ)+1+x := by linarith [hx.1]
  have hr : (k+1:ℝ)/2 ≤ (k:ℝ)+1+3*x := by linarith [hx.1]
  have hd : ((k:ℝ)+1)^2/4 ≤ ((k:ℝ)+1+x)*((k:ℝ)+1+3*x) := by
    rw [show ((k:ℝ)+1)^2/4=((k:ℝ)+1)/2*(((k:ℝ)+1)/2) by ring]
    exact mul_le_mul hl hr (by positivity) (by linarith)
  have hn : |3*x| ≤ 3 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [term,Real.norm_eq_abs,abs_div,abs_of_pos (lt_of_lt_of_le (by positivity) hd),
    Bounds.summand,add_zero,sub_zero]
  exact (div_le_div₀ (by norm_num) hn (by positivity) hd).trans_eq (by field_simp; ring)

/-- Differentiate the Euler product on an open interval containing the
entire closed parameter interval, including the zero endpoint. -/
theorem log_derivative (hq : q ∈ Ioo (-(1:ℝ)/6) 1) :
    HasDerivAt (fun x => log (C x)) (∑' i, term q i) q := by
  have hu := tendstoUniformlyOn_tsum_nat (f := fun i x => term x i)
    (((Bounds.series_sum (x:=0) (y:=0) le_rfl (by norm_num)).1).mul_left 12)
    (s := Ioo (-(1:ℝ)/6) 1) (fun i _ hx => uniform_open hx i)
  apply hasDerivAt_of_tendstoUniformlyOn (f:=partialLog) isOpen_Ioo hu _
    (fun x hx => log_limit hx.1) hq
  filter_upwards with n
  intro x hx
  exact (HasDerivAt.fun_sum (u:=Finset.range n) (A:=logPiece)
    (A':=term x) (fun i _ => piece_diff i hx.1)).sub_const _

theorem series_closed (hq : q ∈ Icc (0:ℝ) (1/2)) :
    HasDerivAt (fun x => log (C x)) (∑' i, term q i) q :=
  log_derivative ⟨by linarith [hq.1],by linarith [hq.2]⟩

theorem series_summable (hq : q ∈ Icc (0:ℝ) (1/2)) : Summable (term q) := by
  apply Summable.of_norm_bounded (((Bounds.series_sum (x:=0) (y:=0) le_rfl
    (by norm_num)).1).mul_left 3)
  exact fun i => uniform_term ⟨hq.1,by linarith [hq.2]⟩ i

end Euler

theorem log_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (fun x => log (C x)) (3*q*Bounds.S (2*q) (q^2)) q := by
  rw [← (term_sum hq).tsum_eq]
  exact Euler.series_closed ⟨hq.1.le,hq.2.le⟩

end Moments

open LogDerivative in
theorem log_deriv_full {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    HasDerivAt (fun r => Real.log (W 2 r))
      (3*q*Bounds.S (2*q) (q^2) - Real.log 2) q := by
  have h := ((Moments.log_deriv hq).const_add (kappa+log 3/2)).sub
    ((hasDerivAt_id' q).mul_const (log 2))
  rw [one_mul] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hq.1 hq.2] with r hr
  simp only [Pi.sub_apply,log_pair_eq hr,Moments.log_formula hr.1.le]
  ring

namespace LogDerivative
theorem psi_difference {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    psi (3*q + 1) - psi (q+1) = 2*q * Bounds.S (2*q) (q^2) := by
  have hq₀ := hq.1
  have h₁ : HasDerivAt (fun r => Real.log (Real.Gamma (r+1))) (psi (q+1)) q := by
    simpa only [Function.comp_def, mul_one] using
      (psi_deriv (show 0 < q+1 by positivity)).comp q ((hasDerivAt_id' q).add_const 1)
  have h₃ : HasDerivAt (fun r => Real.log (Real.Gamma (3*r+1))) (psi (3*q+1) * 3) q := by
    simpa only [Function.comp_def, mul_one] using
      (psi_deriv (show 0 < 3*q+1 by positivity)).comp q
        (((hasDerivAt_id' q).const_mul 3).add_const 1)
  have hd := (((h₃.sub (h₁.const_mul 3)).div_const 2).const_add kappa).sub
    ((hasDerivAt_id' q).mul_const (Real.log 2))
  have he : HasDerivAt (fun r => Real.log (W 2 r))
      ((psi (3*q+1)*3 - 3*psi (q+1)) / 2 - 1 * Real.log 2) q := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with r hr
    exact log_pair_eq hr
  linarith only [he.unique (log_deriv_full hq)]

end LogDerivative
theorem log_deriv_proved (q : ℝ) (hq : q ∈ Set.Ioc (0 : ℝ) (4/17)) :
    HasDerivAt (fun r => Real.log (W 2 r))
      (3*q*Bounds.S (2*q) (q^2) - Real.log 2) q :=
  log_deriv_full ⟨hq.1, hq.2.trans_lt (by norm_num)⟩

end Lp
end

#print axioms Lp.Moments.Euler.first_product
#print axioms Lp.Moments.Euler.series_closed
#print axioms Lp.Moments.Euler.series_summable
#print axioms Lp.log_deriv_full
