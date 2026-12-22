import ArcMain

/-! Logarithmic differentiation and coefficient comparisons for the tail test. -/
noncomputable section
open Set Real Filter Topology
namespace Lp.Arc.Fourier.TailFactor

variable {t x : ℝ}

def A (k t : ℝ) := 1 + 4*k*t + 2*k*t^2
def E (k t : ℝ) := A k t * exp (-((1/3 + 2*k)*(2*t)))
def T (t : ℝ) := √(1+t) * E (5/9) t * (sinh (2*t)/(2*t))

theorem E_decreasing (ht : 0 < t) : StrictAntiOn (fun k => E k t) (Ici (5/9)) := by
  let V := fun k : ℝ => log (A k t) - (1/3+2*k)*(2*t)
  have hp (k : ℝ) (hk : 5/9 ≤ k) : 0 < A k t := by
    have hk0 : 0 < k := by linarith
    unfold A;positivity
  have hd (k : ℝ) (hk : 5/9 ≤ k) :
      HasDerivAt V ((4*t + 2*t^2)/A k t - 4*t) k := by
    have ha : HasDerivAt (fun k => A k t) (4*t + 2*t^2) k := by
      apply (((((hasDerivAt_id' k).const_mul 4).mul_const t).const_add 1).add
        (((hasDerivAt_id' k).const_mul 2).mul_const (t^2))).congr_deriv
      ring
    apply ((ha.log (hp k hk).ne').sub
      ((((hasDerivAt_id' k).const_mul 2).const_add (1/3)).mul_const (2*t))).congr_deriv
    ring
  have hanti : StrictAntiOn V (Ici (5/9)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun k hk => (hd k hk).continuousAt.continuousWithinAt)
    intro k hk
    have h := show 5/9 ≤ k from interior_subset hk
    rw [(hd k h).deriv,sub_neg,div_lt_iff₀ (hp k h)]
    unfold A
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg t),
      mul_pos (show 0 < k by linarith) (pow_pos ht 3),sq_pos_of_pos ht]
  have hV (k : ℝ) (hk : 5/9 ≤ k) : E k t = exp (V k) := by
    unfold E V
    rw [sub_eq_add_neg,exp_add,exp_log (hp k hk)]
  intro k hk l hl hkl
  dsimp only
  rw [hV _ hk,hV _ hl]
  exact exp_lt_exp.mpr (hanti hk hl hkl)

theorem coth_bound (hx : 0 < x) : cosh x / sinh x - 1/x ≤ x/(1+x) := by
  have he := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2*x) 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hs := sinh_pos_iff.mpr hx
  rw [sub_le_iff_le_add,div_le_iff₀ hs,Real.cosh_eq,Real.sinh_eq,
    exp_neg]
  rw [show 2*x=x+x by ring,exp_add] at he
  field_simp
  linarith

def logT (t : ℝ) := log (1+t) / 2 + log (A (5/9) t)
  - (26/9)*t + log (sinh (2*t)) - log (2*t)

theorem T_repr (ht : 0 < t) : T t = exp (logT t) := by
  have hs := sinh_pos_iff.mpr (show 0 < 2*t by positivity)
  have hp : 0 < A (5/9) t := by unfold A; positivity
  rw [logT,exp_sub,exp_add,exp_sub,exp_add,exp_log hs,
    exp_log (by positivity : 0 < 2*t),exp_log hp,← log_sqrt (by positivity),
    exp_log (by positivity),T,E,show -((1/3+2*(5/9))*(2*t))=-(26/9*t) by ring,exp_neg]
  ring

theorem log_bound_exact (ht : 0 < t) :
    49/(18*(1+t))-26/9+4*t/(1+2*t) =
      -(32*t^2-14*t+3)/(18*(1+t)*(1+2*t)) ∧
    -(32*t^2-14*t+3)/(18*(1+t)*(1+2*t)) < 0 := by
  constructor
  · field_simp
    ring
  exact div_neg_of_neg_of_pos (by nlinarith [sq_nonneg (32*t-7)]) (by positivity)

theorem T_decreasing : StrictAntiOn T (Ioi 0) := by
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt logT (1/(2*(1+t)) + (20*(1+t))/(10*(1+t)^2-1) - 26/9 +
        2*(cosh (2*t)/sinh (2*t)-1/(2*t))) t := by
    have h2 := (hasDerivAt_id' t).const_mul 2
    have ha : HasDerivAt (A (5/9)) (20*(1+t)/9) t := by
      apply (((((hasDerivAt_id' t).const_mul (4*(5/9))).const_add 1)).add
        (((hasDerivAt_id' t).pow 2).const_mul (2*(5/9)))).congr_deriv
      ring
    have hA : 0 < A (5/9) t := by unfold A; positivity
    have hs := sinh_pos_iff.mpr (show 0 < 2*t by positivity)
    apply (((((((hasDerivAt_id' t).const_add 1).log (by positivity)).div_const 2).add
      (ha.log hA.ne')).sub ((hasDerivAt_id' t).const_mul (26/9))).add
      (((Real.hasDerivAt_sinh _).comp t h2).log hs.ne')).sub
      (h2.log (by positivity)) |>.congr_deriv
    rw [show 10*(1+t)^2-1=9*A (5/9) t by unfold A;ring]
    simp only [Function.comp_apply]
    field_simp
    ring
  have hs : StrictAntiOn logT (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    intro t ht
    have ht' : 0 < t := interior_subset ht
    rw [(hd t ht').deriv]
    have ha : 20*(1+t)/(10*(1+t)^2-1) ≤ 20/(9*(1+t)) := by
      rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith [mul_nonneg ht'.le (sq_nonneg t)]
    have hb := coth_bound (show 0 < 2*t by positivity)
    have h := (log_bound_exact ht').1.trans_lt (log_bound_exact ht').2
    have he : 49/(18*(1+t)) = 1/(2*(1+t))+20/(9*(1+t)) := by field_simp; ring
    rw [he, show 4*t/(1+2*t) = 2 * (2*t/(1+2*t)) by ring] at h
    linarith
  intro a ha b hb hab
  rw [T_repr ha,T_repr hb]
  exact exp_lt_exp.mpr (hs ha hb hab)

/-- F as in the manuscript with the removable singularity filled in. -/
def manuscriptF (t : ℝ) := if t = 0 then 1 else T t

theorem F_formula (ht : 0 < t) :
    manuscriptF t = √(1+t) * ((10*(1+t)^2-1)/9) * exp (-26*t/9) *
      (sinh (2*t)/(2*t)) := by
  rw [manuscriptF,if_neg ht.ne',T,E,show -((1/3+2*(5/9))*(2*t))= -26*t/9 by ring]
  unfold A
  ring

theorem F_zero : manuscriptF 0 = 1 := if_pos rfl

theorem F_continuous : ContinuousWithinAt manuscriptF (Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,F_zero]
  have hlim : Tendsto (fun u : ℝ => sinh (2*u)/(2*u)) (𝓝[>] 0) (𝓝 1) := by
    have h := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sinh 0)
    rw [cosh_zero] at h
    have hh : Tendsto (fun u : ℝ => 2*u) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (continuousAt_const.mul (continuousAt_id (x := (0:ℝ))) :
          ContinuousAt (fun u : ℝ => 2*u) 0).tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (mul_pos two_pos (show 0 < u from hu)).ne'
    simpa only [Function.comp_def,slope_def_field,sinh_zero,sub_zero] using h.comp hh
  have hc : Continuous (fun u : ℝ => √(1+u)*E (5/9) u) := by unfold E A;fun_prop
  have hlim' : Tendsto T (𝓝[>] 0) (𝓝 1) := by
    unfold T
    simpa [E,A] using ((hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).mul hlim
  apply hlim'.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (if_neg (show 0 < t from ht).ne').symm

theorem F_strict : StrictAntiOn manuscriptF (Ici 0) := by
  intro x hx y _ hxy
  have hy := (show 0 ≤ x from hx).trans_lt hxy
  rcases (show 0 ≤ x from hx).eq_or_lt with h|h
  · subst x
    have h2 : 0 < y/2 := by positivity
    rw [show manuscriptF y = T y from if_neg hy.ne']
    apply (T_decreasing h2 hy (by linarith)).trans_le
    have hl := (F_continuous.mono (show Ioi (0:ℝ) ⊆ Ici 0 from Ioi_subset_Ici_self)).tendsto
    apply ge_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsGT h2] with u hu
    rw [manuscriptF,if_neg hu.1.ne']
    exact (T_decreasing hu.1 h2 hu.2).le
  rw [manuscriptF,manuscriptF,if_neg hy.ne',if_neg h.ne']
  exact T_decreasing h hy hxy

theorem T_one (ht : 0 < t) : T t < 1 := by
  have h := F_strict (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
  rw [F_zero,F_formula ht] at h
  refine lt_of_eq_of_lt ?_ h
  rw [T,E,show -((1/3+2*(5/9))*(2*t))= -26*t/9 by ring]
  unfold A
  ring


private theorem factorial_sinh (n : ℕ) :
    (6:ℝ)^n * n.factorial ≤ (2*n+1).factorial := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega,Nat.factorial_succ (2*n+1+1),
      Nat.factorial_succ (2*n+1), Nat.factorial_succ n,pow_succ]
    push_cast
    calc
      _ = (6*((n:ℝ)+1))*(6^n*n.factorial) := by ring
      _ ≤ (2*(n:ℝ)+1+1+1)*((2*(n:ℝ)+1+1)*(2*n+1).factorial : ℝ) := by
        conv_rhs => rw [← mul_assoc]
        exact mul_le_mul (by nlinarith [sq_nonneg (n:ℝ)]) ih (by positivity) (by positivity)

private theorem paired_exp (x : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (2*n), x^j / j.factorial) -
      (∑ j ∈ Finset.range (2*n), (-x)^j / j.factorial) =
      2 * ∑ j ∈ Finset.range n, x^(2*j+1)/(2*j+1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [Finset.sum_range_succ]
    rw [pow_succ (-x) (2*n),pow_succ x (2*n),pow_mul (-x) 2,neg_sq,← pow_mul,mul_neg,neg_div]
    linarith

theorem sinh_exp (hx : 0 < x) : sinh x / x ≤ exp (x^2/6) := by
  have hh (x : ℝ) := (NormedSpace.expSeries_div_hasSum_exp ℝ x).tendsto_sum_nat
  have hd : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun (n : ℕ) => show n ≤ 2*n by omega) tendsto_id
  have h := ((hh x).comp hd).sub ((hh (-x)).comp hd)
  simp only [Function.comp_apply,← Real.exp_eq_exp_ℝ] at h
  rw [sinh_eq,div_le_iff₀ hx,div_le_iff₀ two_pos]
  apply le_of_tendsto h
  apply Eventually.of_forall
  intro n
  rw [paired_exp,mul_comm _ 2]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x^2/6) n) hx.le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [pow_succ, pow_mul,div_pow]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (factorial_sinh i)).trans_eq
    (by field_simp)


private theorem T_cap (ht : 0 < t) :
    T t ≤ √(1+t)*A (5/9) t*exp (-(26/9*t - (2*t)^2/6)) := by
  have hp : 0 < A (5/9) t := by unfold A;positivity
  unfold T E
  refine (mul_le_mul_of_nonneg_left (sinh_exp (by positivity : 0 < 2*t)) (by positivity)).trans_eq ?_
  rw [mul_assoc, mul_assoc, ← exp_add,show -((1/3+2*(5/9))*(2*t))+(2*t)^2/6 =
    -(26/9*t - (2*t)^2/6) by ring]
  ring

private theorem fourth_lt_exp (ht : 0 < t) :
    1+t+t^2/2+t^3/6+t^4/24 < exp t := by
  have h := Real.sum_le_exp_of_nonneg ht.le 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith [pow_pos ht 5]

theorem F_third : manuscriptF (1/3) ≤ 302/(81*√3)*exp (-(8/9)) ∧
    302/(81*√3)*exp (-(8/9)) < 8/9 := by
  have he : √(1+(1:ℝ)/3)*A (5/9) (1/3) = 302/(81*√3) := by
    rw [show (1:ℝ)+1/3 = 2^2/3 by norm_num,Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    unfold A
    field_simp
    ring
  rw [← he,manuscriptF,if_neg (by norm_num)]
  constructor
  · have h := T_cap (show 0 < (1:ℝ)/3 by norm_num)
    rw [show (26:ℝ)/9*(1/3)-(2*(1/3))^2/6 = 8/9 by norm_num] at h
    exact h
  rw [exp_neg,← div_eq_mul_inv,
    div_lt_iff₀ (exp_pos _)]
  refine lt_trans ?_ (mul_lt_mul_of_pos_left (fourth_lt_exp (by norm_num)) (by norm_num))
  unfold A
  have h : √(1+(1:ℝ)/3) ≤ 11548/10000 := Real.sqrt_le_iff.mpr (by norm_num)
  linarith

theorem F_half : manuscriptF (1/2) ≤ 43/18*√(3/2)*exp (-(23/18)) ∧
    43/18*√(3/2)*exp (-(23/18)) < 5/6 := by
  have he : √(1+(1:ℝ)/2)*A (5/9) (1/2) = 43/18*√(3/2) := by
    rw [show (1:ℝ)+1/2 = 3/2 by norm_num]
    unfold A
    ring
  rw [← he,manuscriptF,if_neg (by norm_num)]
  constructor
  · have h := T_cap (show 0 < (1:ℝ)/2 by norm_num)
    rw [show (26:ℝ)/9*(1/2)-(2*(1/2))^2/6 = 23/18 by norm_num] at h
    exact h
  rw [exp_neg,← div_eq_mul_inv,
    div_lt_iff₀ (exp_pos _)]
  refine lt_trans ?_ (mul_lt_mul_of_pos_left (fourth_lt_exp (by norm_num)) (by norm_num))
  unfold A
  have h : √(1+(1:ℝ)/2) ≤ 12248/10000 := Real.sqrt_le_iff.mpr (by norm_num)
  linarith

theorem T_eight_ninths (ht : 1/3 < t) : T t < 8/9 := by
  have h := F_strict (mem_Ici.mpr (show 0 ≤ (1:ℝ)/3 by norm_num))
    (mem_Ici.mpr (by linarith)) ht
  rw [show manuscriptF t = T t from if_neg (by linarith)] at h
  exact h.trans (F_third.1.trans_lt F_third.2)

theorem T_five_sixths (ht : 1/2 < t) : T t < 5/6 := by
  have h := F_strict (mem_Ici.mpr (show 0 ≤ (1:ℝ)/2 by norm_num))
    (mem_Ici.mpr (by linarith)) ht
  rw [show manuscriptF t = T t from if_neg (by linarith)] at h
  exact h.trans (F_half.1.trans_lt F_half.2)

end Lp.Arc.Fourier.TailFactor
end
#print axioms Lp.Arc.Fourier.TailFactor.T_one
#print axioms Lp.Arc.Fourier.TailFactor.T_eight_ninths
#print axioms Lp.Arc.Fourier.TailFactor.T_five_sixths
