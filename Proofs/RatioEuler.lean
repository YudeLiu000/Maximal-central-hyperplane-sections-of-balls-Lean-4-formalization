import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries

import RatioDifference

noncomputable section
open Set Real Filter Topology
namespace Lp.Numerical
variable {j : ℕ} {q : ℝ}

def m (q : ℝ) (j : ℕ) := Gamma (j*q+1) / Gamma (q+1)^j
def factors (q : ℝ) := (1+q)*(1+q/2)*(1+q/3)*(1+q/4)
def P (q : ℝ) (j : ℕ) := factors q ^ j / factors (j*q)

theorem shift_four (hq : 0 ≤ q) :
    Gamma (5+q) = Gamma 5 * Gamma (q+1) * factors q := by
  have h (x : ℝ) (hx : 0 ≤ x) : Gamma (5+x) =
      (x+4)*(x+3)*(x+2)*(x+1)*Gamma (x+1) := by
    rw [show 5+x = x+4+1 by ring,Gamma_add_one (by positivity : x+4 ≠ 0),
      show x+4=x+3+1 by ring,Gamma_add_one (by positivity : x+3 ≠ 0),
      show x+3=x+2+1 by ring,Gamma_add_one (by positivity : x+2 ≠ 0),
      show x+2=x+1+1 by ring,Gamma_add_one (by positivity : x+1 ≠ 0)]
    ring
  have h5 := h 0 le_rfl
  simp only [add_zero,zero_add,Gamma_one] at h5
  rw [h q hq,h5]
  unfold factors
  ring

theorem factors_pos (hq : 0 ≤ q) : 0 < factors q := by unfold factors;positivity

theorem m_pos (hq : 0 ≤ q) (j : ℕ) : 0 < m q j := by
  have h := Gamma_pos_of_pos (by positivity : 0 < q+1)
  have h' := Gamma_pos_of_pos (by positivity : 0 < (j:ℝ)*q+1)
  unfold m
  positivity

theorem P_pos (hq : 0 ≤ q) (j : ℕ) : 0 < P q j :=
  div_pos (pow_pos (factors_pos hq) j) (factors_pos (by positivity))

theorem shifted_ratio (hq : 0 ≤ q) (j : ℕ) :
    log (m q j/P q j) = delta (log ∘ Gamma) j q := by
  have h := Gamma_pos_of_pos (by positivity : 0 < q+1)
  have h' := Gamma_pos_of_pos (by positivity : 0 < (j:ℝ)*q+1)
  have h₅ := Gamma_pos_of_pos (by norm_num : (0:ℝ) < 5)
  have hf := factors_pos hq
  have hf' := factors_pos (by positivity : 0 ≤ (j:ℝ)*q)
  rw [Real.log_div (m_pos hq j).ne' (P_pos hq j).ne',m,P,
    Real.log_div h'.ne' (by positivity),Real.log_div (by positivity) hf'.ne',
    Real.log_pow,Real.log_pow]
  simp only [delta,Function.comp_apply,shift_four hq,shift_four (by positivity : 0 ≤ (j:ℝ)*q)]
  rw [Real.log_mul (by positivity) hf'.ne',Real.log_mul h₅.ne' h'.ne',
    Real.log_mul (by positivity) hf.ne',Real.log_mul h₅.ne' h.ne']
  ring

end Lp.Numerical
end
/-! Appendix, lines 1953–1960. Euler products for shifted Gamma quotients,
followed by locally uniform differentiation and telescoping. -/
noncomputable section
open Set Real Filter Topology
namespace Lp.Numerical
open LogDerivative
variable {x a : ℝ}

def nextU (x : ℝ) (n : ℕ) := U (x+n) - U (x+n+1)
def gapD (x : ℝ) (n : ℕ) := 1/(6*(x+n)^3*(x+n+1)^3)

theorem gapD_pair (hx : 0 < x) (n : ℕ) :
    0 < gapD x n ∧ gapD x n < nextU x n :=
  ⟨by unfold gapD; positivity, derivative_bound (by positivity : 0 < x+n)⟩

theorem telescopeU (hx : 0 < x) : HasSum (nextU x) (U x) := by
  have he (n : ℕ) : ∑ i ∈ Finset.range n, nextU x i = U x - U (x+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,nextU,Nat.cast_succ,← add_assoc]
      ring
  have hs := summable_of_sum_range_le (f := nextU x) (c := U x)
    (fun n => ((gapD_pair hx n).1.trans (gapD_pair hx n).2).le)
    (fun n => by rw [he]; exact sub_le_self _ (by unfold U; positivity))
  have ht : Tendsto (fun n : ℕ => x+(n:ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (k-x))] with n hn
    have hn' : k-x ≤ n := hn
    linarith
  have hu : Tendsto (fun n : ℕ => U (x+n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp
      ht).const_mul_atTop (by norm_num : (0:ℝ) < 30))
  have hu' := hu.const_sub (U x)
  rw [sub_zero] at hu'
  have h := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
    (hu'.congr' (Eventually.of_forall (fun n => (he n).symm)))
  exact h ▸ hs.hasSum

def eulerDiff (d x : ℝ) (n : ℕ) := 1/(x+n)-1/(x+d+n)
def eulerLog (d : ℝ) (n : ℕ) (x : ℝ) :=
  d*log ((n:ℝ)-1) + ∑ i ∈ Finset.range n, (log (x+i)-log (x+d+i))

theorem eulerLog_limit {d : ℝ} (hd : 0 < d) (hx : 0 < x) :
    Tendsto (fun n => eulerLog d n x) atTop (𝓝 (log (Gamma (x+d))-log (Gamma x))) := by
  have h := ((GammaSeq_tendsto_Gamma (x+d)).log (Gamma_pos_of_pos (add_pos hx hd)).ne').sub
    ((GammaSeq_tendsto_Gamma x).log (Gamma_pos_of_pos hx).ne')
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h₁ : 0 < ∏ i ∈ Finset.range (n+1), (x+(i:ℝ)) :=
    Finset.prod_pos fun _ _ => by positivity
  have h₂ : 0 < ∏ i ∈ Finset.range (n+1), (x+d+(i:ℝ)) :=
    Finset.prod_pos fun _ _ => by positivity
  simp only [eulerLog,GammaSeq,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  rw [log_div (by positivity) h₂.ne',log_div (by positivity) h₁.ne',
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow hn',log_rpow hn',log_prod _ _ (fun _ _ => by positivity),
    log_prod _ _ (fun _ _ => by positivity),Finset.sum_sub_distrib]
  ring

theorem euler_majorant (ha : 0 < a) : Summable (eulerDiff 1 a) := by
  apply summable_of_sum_range_le (c := 1/a)
  · intro n
    unfold eulerDiff
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  intro n
  have he : ∑ i ∈ Finset.range n, eulerDiff 1 a i = 1/a-1/(a+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,eulerDiff,Nat.cast_succ,
        show a+1+(n:ℝ)=a+((n:ℝ)+1) by ring]
      ring
  rw [he]
  exact sub_le_self _ (by positivity)

theorem euler_dom {d : ℝ} (ha : 0 < a) (hd : 0 < d) (hd' : d ≤ 1) (hx : a ≤ x) (n : ℕ) :
    ‖eulerDiff d x n‖ ≤ eulerDiff 1 a n := by
  have hx' := ha.trans_le hx
  have he (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
      eulerDiff c b n = c/((b+n)*(b+c+n)) := by unfold eulerDiff; field_simp; ring
  rw [Real.norm_of_nonneg (show 0 ≤ eulerDiff d x n by rw [he _ _ hx' hd]; positivity)]
  apply le_trans (b := eulerDiff 1 x n)
  · unfold eulerDiff
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by linarith)) _
  rw [he _ _ hx' one_pos,he _ _ ha one_pos]
  gcongr

theorem euler_psi (ha : 0 < a) (hx : x ∈ Ioo a (a+1)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, (1/(a+i)-1/(x+i))) atTop (𝓝 (psi x-psi a)) := by
  let d := x-a
  have hd : 0 < d := sub_pos.mpr hx.1
  have hd' : d ≤ 1 := by unfold d; linarith [hx.2]
  have hb := half_pos ha
  have hu := tendstoUniformlyOn_tsum_nat (f := fun i y => eulerDiff d y i)
    (euler_majorant hb) (s := Ioi (a/2))
    (fun i y hy => euler_dom hb hd hd' (le_of_lt hy) i)
  have h : HasDerivAt (fun y => log (Gamma (y+d))-log (Gamma y))
      (∑' i, eulerDiff d a i) a := by
    apply hasDerivAt_of_tendstoUniformlyOn (f:=eulerLog d) isOpen_Ioi hu _
      (fun _ hy => eulerLog_limit hd (hb.trans hy)) (half_lt_self ha)
    filter_upwards with n
    intro y hy
    have hy' := hb.trans (show a/2 < y from hy)
    apply HasDerivAt.const_add
    refine HasDerivAt.fun_sum (u:=Finset.range n)
      (A:=fun i z => log (z+i)-log (z+d+i)) (A':=eulerDiff d y) (fun i _ => ?_)
    simpa only [eulerDiff,one_div] using
      ((((hasDerivAt_id' y).add_const (i:ℝ)).log (by positivity)).sub
       ((((hasDerivAt_id' y).add_const d).add_const (i:ℝ)).log (by positivity)))
  have h' : HasDerivAt (fun y => log (Gamma (y+d))-log (Gamma y)) (psi (a+d)-psi a) a := by
    simpa only [Function.comp_def,mul_one] using
      (((psi_deriv (add_pos ha hd)).comp a ((hasDerivAt_id' a).add_const d)).sub (psi_deriv ha))
  have hs := (euler_majorant ha).of_norm_bounded (fun i => euler_dom ha hd hd' le_rfl i)
  have he := h.unique h'
  rw [show a+d=x by unfold d;ring] at he
  rw [← he]
  simpa only [eulerDiff,show a+d=x by unfold d;ring] using hs.hasSum.tendsto_sum_nat
/-- Euler's product, differentiated twice at an arbitrary positive x. -/
theorem euler_second (hx : 0 < x) :
    HasDerivAt psi (∑' i : ℕ, 1/(x+i)^2) x ∧ Summable (fun i : ℕ => 1/(x+i)^2) := by
  let a := max (x/2) (x-1/2)
  have ha : 0 < a := lt_max_of_lt_left (by positivity)
  have hi : x ∈ Ioo a (a+1) := by
    constructor
    · exact max_lt (by linarith) (by linarith)
    · linarith [show x-1/2 ≤ a from le_max_right _ _]
  let G (i : ℕ) (y : ℝ) := 1/(y+i)^2
  have hmaj := (euler_majorant ha).mul_left ((a+1)/a)
  have hb (i : ℕ) (y : ℝ) (hy : y ∈ Ioo a (a+1)) :
      ‖G i y‖ ≤ (a+1)/a * eulerDiff 1 a i := by
    have h := hy.1
    have hy₀ := ha.trans h
    unfold G eulerDiff
    rw [Real.norm_of_nonneg (by positivity)]
    apply le_trans (b := 1/(a+i)^2)
    · gcongr
    field_simp
    linarith only [show 0 ≤ (i:ℝ) from Nat.cast_nonneg _]
  refine ⟨?_,hmaj.of_norm_bounded (fun i => hb i x hi)⟩
  have hu := tendstoUniformlyOn_tsum_nat (f := G) hmaj (s := Ioo a (a+1)) hb
  let E (n : ℕ) (y : ℝ) := (∑ i ∈ Finset.range n, (1/(a+i)-1/(y+i))) + psi a
  apply hasDerivAt_of_tendstoUniformlyOn (f:=E) isOpen_Ioo hu _ _ hi
  · filter_upwards with n
    intro y hy
    have := ha.trans hy.1
    apply HasDerivAt.add_const
    refine HasDerivAt.fun_sum (u:=Finset.range n)
      (A:=fun i z => 1/(a+i)-1/(z+i)) (A':=fun i => G i y) (fun i _ => ?_)
    convert (((hasDerivAt_const y (1:ℝ)).div
      ((hasDerivAt_id' y).add_const (i:ℝ)) (by positivity)).const_sub (1/(a+i))) using 1
    unfold G
    ring
  · intro y hy
    simpa only [sub_add_cancel] using (euler_psi ha hy).add_const (psi a)

/-- The second difference in line 1955, before taking the sum. -/
theorem R_second_step (hx : 0 < x) :
    T x - T (x+1) - 1/x^2 = 1/(6*x^3*(x+1)^3) := by
  unfold T
  field_simp
  ring

theorem second_telescope (hx : 0 < x) (m : ℕ) :
    (∑ i ∈ Finset.range m, gapD x i) =
      T x - T (x+m) - ∑ i ∈ Finset.range m, 1/(x+i)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,gapD,
      ← R_second_step (by positivity : 0 < x+m), Nat.cast_succ,← add_assoc]
    ring

theorem H_slope (hx : 0 < x) :
    HasDerivAt H (∑' n, gapD x n) x := by
  obtain ⟨hd,hs⟩ := euler_second hx
  have ht : Tendsto (fun n : ℕ => x+(n:ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (k-x))] with n hn
    have hn' : k-x ≤ n := hn
    linarith
  have hl : Tendsto (fun n : ℕ => T (x+n)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n : ℕ => 1/(x+n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
    have h₂ : Tendsto (fun n : ℕ => 1/(2*(x+n)^2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        ht).const_mul_atTop (by norm_num : (0:ℝ) < 2))
    have h₃ : Tendsto (fun n : ℕ => 1/(6*(x+n)^3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
        ht).const_mul_atTop (by norm_num : (0:ℝ) < 6))
    simpa only [add_zero] using (h₁.add h₂).add h₃
  have hg := Summable.of_nonneg_of_le (fun n => (gapD_pair hx n).1.le)
    (fun n => (gapD_pair hx n).2.le) (telescopeU hx).summable
  have he := (hl.const_sub (T x)).sub hs.hasSum.tendsto_sum_nat
  rw [sub_zero] at he
  apply ((S_diff hx).sub hd).congr_deriv
  exact tendsto_nhds_unique he (hg.hasSum.tendsto_sum_nat.congr'
    (Eventually.of_forall (second_telescope hx)))

theorem R_logGamma_second (hx : 0 < x) :
    0 < deriv (deriv (R - (log ∘ Gamma))) x ∧
    deriv (deriv (R - (log ∘ Gamma))) x < 1/(30*x^5) := by
  have hh : deriv (R - (log ∘ Gamma)) =ᶠ[𝓝 x] H := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact ((R_diff hy).sub (psi_deriv hy)).deriv
  rw [hh.deriv_eq,(H_slope hx).deriv]
  have hs := Summable.of_nonneg_of_le (fun n => (gapD_pair hx n).1.le)
    (fun n => (gapD_pair hx n).2.le) (telescopeU hx).summable
  exact ⟨hs.tsum_pos (fun n => (gapD_pair hx n).1.le) 0 (gapD_pair hx 0).1,
    hasSum_lt (fun n => (gapD_pair hx n).2.le) (gapD_pair hx 0).2 hs.hasSum (telescopeU hx)⟩

end Lp.Numerical
end
#print axioms Lp.Numerical.R_logGamma_second



noncomputable section
open Set Real Filter Topology
namespace Lp.Numerical
open LogDerivative
variable {x j q : ℝ}

theorem delta_nonneg {F : ℝ → ℝ} (h : ConvexOn ℝ (Ici 5) F)
    (hj : 1 ≤ j) (hq : 0 ≤ q) : 0 ≤ delta F j q := by
  have hj' : 0 < j := by linarith
  have he := h.2 (show 5+j*q ∈ Ici (5:ℝ) from mem_Ici.mpr (by nlinarith))
    (show (5:ℝ) ∈ Ici 5 from mem_Ici.mpr le_rfl)
    (show 0 ≤ 1/j by positivity) (show 0 ≤ 1-1/j by
      rw [sub_nonneg,div_le_iff₀ hj']; linarith) (by ring)
  simp only [smul_eq_mul, show 1/j*(5+j*q)+(1-1/j)*5 = 5+q by field_simp;ring] at he
  field_simp at he
  rw [mul_comm q j] at he
  unfold delta
  linarith

theorem delta_pos_of_convex {F : ℝ → ℝ} (h : StrictConvexOn ℝ (Ici 5) F)
    (hj : 1 < j) (hq : 0 < q) : 0 < delta F j q := by
  refine lt_of_le_of_ne (delta_nonneg h.convexOn hj.le hq.le) ?_
  intro heq
  have hj' : 0 < j := by linarith
  have he := h.2 (show 5+j*q ∈ Ici (5:ℝ) from mem_Ici.mpr (by nlinarith))
    (show (5:ℝ) ∈ Ici 5 from mem_Ici.mpr le_rfl) (by nlinarith)
    (show 0 < 1/j by positivity) (show 0 < 1-1/j by
      rw [sub_pos,div_lt_iff₀ hj']; linarith) (by ring)
  simp only [smul_eq_mul, show 1/j*(5+j*q)+(1-1/j)*5 = 5+q by field_simp;ring] at he
  field_simp at he
  rw [mul_comm q j] at he
  unfold delta at heq
  linarith only [he,heq]

theorem delta_square (j q : ℝ) : delta (fun x => x^2/2) j q = j*(j-1)/2*q^2 := by
  unfold delta
  ring

theorem delta_upper {F G : ℝ → ℝ} {c : ℝ}
    (h : ∀ x, 0 < x → HasDerivAt F (G x) x)
    (hd : ∀ x, 5 < x → DifferentiableAt ℝ G x ∧ deriv G x < c)
    (hj : 1 < j) (hq : 0 < q) : delta F j q < j*(j-1)/2*q^2*c := by
  let K (z : ℝ) := z^2/2*c - F z
  have hk {z : ℝ} (hz : 0 < z) : HasDerivAt K (z*c-G z) z := by
    convert ((((hasDerivAt_id' z).pow 2).div_const 2).mul_const c).sub (h z hz) using 1
    ring
  have hc : StrictConvexOn ℝ (Ici 5) K := by
    apply strictConvexOn_of_deriv2_pos (convex_Ici _)
      (fun z hz => (hk (show 0 < z by linarith [show 5 ≤ z from hz])).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro z hz
    have hz' : 5 < z := hz
    have he : deriv K =ᶠ[𝓝 z] fun y => y*c-G y := by
      filter_upwards [lt_mem_nhds (show 0 < z by linarith)] with y hy
      exact (hk hy).deriv
    change 0 < deriv (deriv K) z
    have h' := hd z hz'
    rw [he.deriv_eq,show deriv (fun y => y*c-G y) z = 1*c - deriv G z from
      (((hasDerivAt_id' z).mul_const c).sub h'.1.hasDerivAt).deriv]
    linarith [h'.2]
  have he := delta_pos_of_convex hc hj hq
  rw [← delta_square]
  unfold delta K at he
  unfold delta
  linarith

theorem H_second (hx : 0 < x) : 0 < deriv H x ∧ deriv H x < U x := by
  have hh : deriv (R - (log ∘ Gamma)) =ᶠ[𝓝 x] H := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact ((R_diff hy).sub (psi_deriv hy)).deriv
  rw [← hh.deriv_eq]
  exact R_logGamma_second hx

theorem delta_lower {F G : ℝ → ℝ}
    (h : ∀ x, 0 < x → HasDerivAt F (G x) x)
    (hd : ∀ x, 5 < x → 0 < deriv G x)
    (hj : 1 < j) (hq : 0 < q) : 0 < delta F j q := by
  refine delta_pos_of_convex ?_ hj hq
  apply strictConvexOn_of_deriv2_pos (convex_Ici _)
    (fun z hz => (h z (show 0 < z by linarith [show 5 ≤ z from hz])).continuousAt.continuousWithinAt)
  rw [interior_Ici]
  intro z hz
  have hz' : 5 < z := hz
  have he : deriv F =ᶠ[𝓝 z] G := by
    filter_upwards [lt_mem_nhds (show 0 < z by linarith)] with y hy
    exact (h y hy).deriv
  change 0 < deriv (deriv F) z
  rw [he.deriv_eq]
  exact hd z hz'

theorem delta_bounds_convex (hj : 1 < j) (hq : 0 < q) :
    0 < remainder j q ∧ remainder j q < allowance j q := by
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt (R - (log ∘ Gamma)) (H y) y :=
    (R_diff hy).sub (psi_deriv hy)
  have he : remainder j q = delta (R - (log ∘ Gamma)) j q := by
    simp only [remainder,delta,Pi.sub_apply]
    ring
  rw [he,allowance]
  refine ⟨delta_lower hd (fun _ hy => (H_second (by linarith)).1) hj hq,
    delta_upper hd ?_ hj hq⟩
  intro y hy
  have h : 0 < y := by linarith
  refine ⟨(H_slope h).differentiableAt,(H_second h).2.trans_le ?_⟩
  unfold U
  gcongr

theorem T_U (hx : 5 ≤ x) : U x < T x ∧ T x < 1/4 := by
  have h : 0 < x := by linarith
  have h₁ : 1/x ≤ 1/(5:ℝ) := by gcongr
  have h₂ : 1/(2*x^2) ≤ 1/(2*(5:ℝ)^2) := by gcongr
  have h₃ : 1/(6*x^3) ≤ 1/(6*(5:ℝ)^3) := by gcongr
  have h₄ : U x < 1/x := by
    unfold U
    apply one_div_lt_one_div_of_lt h
    nlinarith [show x^1 ≤ x^5 from pow_le_pow_right₀ (by linarith) (by decide),pow_pos h 5]
  unfold T
  constructor
  · linarith [show 0 < 1/(2*x^2) by positivity,show 0 < 1/(6*x^3) by positivity]
  · linarith

theorem numerical_log_range {j : ℕ} (hj : 2 ≤ j) (hj' : j ≤ 5) (hq : 0 < q) (hq' : q < 1/4) :
    0 < log (m q j/P q j) ∧ log (m q j/P q j) < delta R j q ∧ delta R j q < 5/32 := by
  have h₁ : 1 < (j:ℝ) := by exact_mod_cast (show 1 < j by omega)
  have h₂ : (j:ℝ) ≤ 5 := by exact_mod_cast hj'
  rw [shifted_ratio hq.le]
  have hlog : 0 < delta (log ∘ Gamma) j q := by
    apply delta_lower (G:=psi) (fun _ h => psi_deriv h) _ h₁ hq
    intro y hy
    have h : 0 < y := by linarith
    have he := (S_diff h).sub (H_slope h)
    have ht : S - H = psi := by ext x; simp [H]
    rw [ht] at he
    rw [he.deriv, ← (H_slope h).deriv]
    exact sub_pos.mpr ((H_second h).2.trans (T_U hy.le).1)
  have hr := delta_bounds_convex h₁ hq
  have hd := delta_upper (G:=S) (F:=R) (c:=1/4) (fun _ h => R_diff h)
    (fun y hy => by
      have h : 0 < y := by linarith
      exact ⟨(S_diff h).differentiableAt,by rw [(S_diff h).deriv]; exact (T_U hy.le).2⟩) h₁ hq
  refine ⟨hlog,sub_pos.mp hr.1,hd.trans ?_⟩
  calc
    _ ≤ 5*((5:ℝ)-1)/2*q^2*(1/4) := by
      have : 0 < (j:ℝ)-1 := by linarith
      gcongr
    _ < 5*((5:ℝ)-1)/2*(1/4:ℝ)^2*(1/4) := by
      have : 0 < (j:ℝ)-1 := by linarith
      gcongr
    _ = _ := by norm_num

end Lp.Numerical
end
#print axioms Lp.Numerical.delta_bounds_convex
#print axioms Lp.Numerical.numerical_log_range

noncomputable section
open Set Real Filter Topology
namespace Lp.Numerical
variable {q : ℝ}
theorem error_bounds_full {j : ℕ} (hj : 2 ≤ j) (_hj' : j ≤ 5) (hq : 0 < q) (_hq' : q < 1/2) :
    0 < delta R j q - log (m q j/P q j) ∧
      delta R j q - log (m q j/P q j) < (j:ℝ)*((j:ℝ)-1)/2*q^2/(30*5^5) := by
  have h₁ : (1:ℝ) < j := by exact_mod_cast (show 1 < j by omega)
  rw [shifted_ratio hq.le]
  have h := delta_bounds_convex h₁ hq
  simpa only [remainder,allowance,U,div_eq_mul_inv,one_mul] using h

def expFive (u : ℝ) := ∑ i ∈ Finset.range 6, u ^ i / (i.factorial:ℝ)

/-- The exponential enclosure used after the logarithmic expansion, line 1966. -/
theorem exp_fifth {u : ℝ} (hu : 0 < u) (h : u < 1/2) :
    0 < exp u - expFive u ∧ exp u - expFive u < u^6/360 := by
  have h0 : |u| ≤ 1 := by rw [abs_of_pos hu]; linarith
  have h6 := Real.exp_bound h0 (show 0 < 6 by decide)
  have h7 := Real.exp_bound h0 (show 0 < 7 by decide)
  rw [abs_of_pos hu] at h6
  rw [show 7 = Nat.succ 6 from rfl,Finset.sum_range_succ,abs_of_pos hu] at h7
  change |exp u - expFive u| ≤ _ at h6
  change |exp u - (expFive u + u^6/↑(Nat.factorial 6))| ≤ _ at h7
  norm_num [Nat.factorial] at h6 h7
  have he : u^7 < u^6/2 := by
    rw [pow_succ]; linarith only [mul_lt_mul_of_pos_left h (by positivity : 0 < u^6)]
  constructor
  · linarith only [(abs_le.mp h7).1,he,show 0 < u^6 by positivity]
  · linarith only [(abs_le.mp h6).2,show 0 < u^6 by positivity]

end Lp.Numerical
end
#print axioms Lp.Numerical.error_bounds_full
#print axioms Lp.Numerical.exp_fifth
