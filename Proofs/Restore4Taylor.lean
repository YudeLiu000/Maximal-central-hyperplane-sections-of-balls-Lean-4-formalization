import Restore4Core

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier.LobeFamily
open Lp.FourierTail

variable {q s t y : ℝ}


variable {c x b : ℝ}

/-- The Taylor polynomial of H, centered at c and evaluated at x. -/
def polynomialH (q x : ℝ) (n : ℕ) (c : ℝ) :=
  ∑ j ∈ Finset.range (n+1), (c-x)^j * familyJet q j c / j.factorial

private theorem poly_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) (n : ℕ) (hc : 0 ≤ c) :
    HasDerivWithinAt (polynomialH q x n)
      (-((c-x)^n * familyJet q (n+1) c / n.factorial)) (Ici 0) c := by
  induction n with
  | zero =>
    have h : polynomialH q x 0 = familyJet q 0 := by ext z; simp [polynomialH]
    rw [h]
    simpa only [Nat.factorial_zero,Nat.cast_one,pow_zero,one_mul,div_one] using
      jet_deriv hq 0 hc
  | succ n ih =>
    have he : polynomialH q x (n+1) = fun t => polynomialH q x n t +
        (t-x)^(n+1) * familyJet q (n+1) t / (n+1).factorial := by
      ext t
      rw [polynomialH, polynomialH,Finset.sum_range_succ]
    rw [he]
    apply (ih.add (((((hasDerivAt_id' c).sub_const x).pow (n+1)).hasDerivWithinAt.mul
      (jet_deriv hq (n+1) hc)).div_const ((n+1).factorial:ℝ))).congr_deriv
    simp only [Pi.pow_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp
    ring

theorem poly_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) (hc : 0 ≤ c) (n : ℕ) :
    ‖polynomialH q x n c - H q x‖ ≤ (|c-x|^n / n.factorial) * |c-x| := by
  have hx' : x ∈ Icc (min x c) (max x c) := ⟨min_le_left _ _,le_max_left _ _⟩
  have hc' : c ∈ Icc (min x c) (max x c) := ⟨min_le_right _ _,le_max_right _ _⟩
  have hsub : Icc (min x c) (max x c) ⊆ Ici (0:ℝ) := fun _ ht => (le_min hx hc).trans ht.1
  have hd (t : ℝ) (ht : t ∈ Icc (min x c) (max x c)) :=
    (poly_deriv hq x n (hsub ht)).mono hsub
  have hb (t : ℝ) (ht : t ∈ Icc (min x c) (max x c)) :
      ‖-((t-x)^n * familyJet q (n+1) t / (n.factorial:ℝ))‖ ≤ |c-x|^n / n.factorial := by
    have hh : |t-x| ≤ |c-x| := by
      rcases le_total x c with h|h
      · rw [min_eq_left h,max_eq_right h] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1),abs_of_nonneg (sub_nonneg.mpr h)]
        linarith [ht.2]
      rw [min_eq_right h,max_eq_left h] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [ht.1]
    rw [norm_neg,norm_div,norm_mul,norm_pow,Real.norm_eq_abs (t-x),Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (by positivity)
      ((jet_cont_bound hq (n+1)).2 _)).trans (pow_le_pow_left₀ (abs_nonneg _) hh n))
      (by positivity)
  have he : polynomialH q x n x = H q x := by
    rw [polynomialH,Finset.sum_range_succ']
    simp [familyJet]
  have hh := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hx' hc'
  rwa [he,Real.norm_eq_abs (c-x)] at hh

private theorem local_poly (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (h : |c-x| ≤ 1) :
    Tendsto (fun n => polynomialH q x n c) atTop (𝓝 (H q x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ (Real.summable_pow_div_factorial 1).tendsto_atTop_zero
  intro n
  refine (poly_bound hq hx hc n).trans ?_
  apply (mul_le_of_le_one_right (by positivity) h).trans
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h n) (by positivity)

open FormalMultilinearSeries

def entireSeries (q c : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  ofScalars ℂ (fun n : ℕ => (-1:ℂ)^n * (familyJet q n c : ℂ) / n.factorial)

/-- Factorial control for all coefficients gives infinite radius of convergence. -/
theorem infinite_radius (c : ℝ) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    (entireSeries q c).radius = ⊤ := by
  apply radius_eq_top_of_summable_norm
  intro r
  apply (Real.summable_pow_div_factorial (r:ℝ)).of_nonneg_of_le
  · intro n; positivity
  intro n
  rw [entireSeries,ofScalars_norm,norm_div,norm_mul,norm_pow,norm_neg,norm_one,
    one_pow,one_mul,Complex.norm_real,Complex.norm_natCast]
  have h := (jet_cont_bound hq n).2 c
  calc
    _ ≤ 1 / (n.factorial:ℝ) * (r:ℝ)^n := by gcongr
    _ = _ := by ring


private theorem seriesDiff (c : ℝ) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Differentiable ℂ (entireSeries q c).sum := by
  have hh := (entireSeries q c).hasFPowerSeriesOnBall (by rw [infinite_radius c hq]; exact ENNReal.zero_lt_top)
  have hd := hh.differentiableOn
  rw [infinite_radius c hq,show EMetric.ball (0:ℂ) ⊤ = Set.univ from Set.eq_univ_of_forall fun _ => edist_lt_top _ _,differentiableOn_univ] at hd
  exact hd

private theorem seriesLimit (hq : q ∈ Ioo (0:ℝ) (1/2)) (x c : ℝ) :
    Tendsto (fun n => (polynomialH q x n c : ℂ)) atTop
      (𝓝 ((entireSeries q c).sum ((x:ℂ) - c))) := by
  have hmem : ((x : ℂ) - c) ∈ EMetric.ball (0 : ℂ) (entireSeries q c).radius := by
    rw [infinite_radius c hq]
    exact edist_lt_top _ _
  apply (((entireSeries q c).hasSum hmem).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).congr'
  filter_upwards with n
  simp only [Function.comp_apply,polynomialH,Complex.ofReal_sum,entireSeries,ofScalars_apply_eq,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  rw [show (c:ℂ)-x = -1*((x:ℂ)-c) by ring,mul_pow]
  ring

private theorem seriesLocal (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (h : |c-x| ≤ 1) :
    (entireSeries q c).sum ((x:ℂ) - c) = (H q x : ℂ) :=
  tendsto_nhds_unique (seriesLimit hq x c)
    (Filter.tendsto_ofReal_iff.mpr (local_poly hq hx hc h))

private theorem real_ray {f g : ℂ → ℂ} {a : ℝ}
    (hf : AnalyticOnNhd ℂ f univ) (hg : AnalyticOnNhd ℂ g univ)
    (h : ∀ᶠ t : ℝ in 𝓝[>] a, f t = g t) : f = g := by
  apply hf.eq_of_frequently_eq hg (z₀ := (a:ℂ))
  have ht : Tendsto Complex.ofReal (𝓝[>] a) (𝓝[≠] (a:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun he => (ne_of_gt ht) (Complex.ofReal_injective he)
  intro hn
  exact (h.and (ht.eventually hn)).exists.elim fun _ hh => hh.2 hh.1

/-- A square root of 2z, with no analytic branch assumption. -/
private def root2 (z : ℂ) : ℂ :=
  if z = 0 then 0 else Complex.exp (Complex.log (2*z)/2)

private theorem root_square (z : ℂ) : root2 z ^ 2 = 2*z := by
  by_cases h : z = 0
  · simp [h,root2]
  rw [root2,if_neg h,sq,←Complex.exp_add,add_halves,Complex.exp_log (mul_ne_zero two_ne_zero h)]

def entireH (q : ℝ) (z : ℂ) := complexChi q (root2 z)

/-- Evenness removes the sign ambiguity in passing from χ(t) to H(t²/2). -/
theorem entireH_square (q : ℝ) (t : ℂ) : entireH q (t^2/2) = complexChi q t := by
  have he : root2 (t^2/2) ^ 2 = t^2 := by rw [root_square];ring
  rw [entireH]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · rw [h]
  rw [h,complexChi_even]

theorem entireH_eq (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) :
    entireH q (x:ℂ) = (H q x : ℂ) := by
  have he : (↑(√(2*x)):ℂ)^2/2 = x := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
    push_cast
    ring
  rw [← he,entireH_square,complexChi_real hq]
  rfl

/-- The even entire transform extends its local series from the real ray.
The substitution z = t²/2 then identifies its analytic descent everywhere. -/
theorem entireH_diff (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Differentiable ℂ (entireH q) := by
  have hs := seriesDiff 0 hq
  have he : (fun t : ℂ => (entireSeries q 0).sum (t^2/2)) = complexChi q := by
    apply real_ray (a:=0) _ (complexChi_analytic hq)
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht hu
      change 0 < t at ht
      change t < 1 at hu
      have h := seriesLocal hq (x:=t^2/2) (by positivity) (c:=0) le_rfl
        (by rw [zero_sub,abs_neg,abs_of_nonneg (by positivity)];nlinarith)
      rw [←entireH_eq hq (by positivity)] at h
      push_cast at h
      rw [sub_zero,entireH_square] at h
      exact h
    apply (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
    rw [differentiableOn_univ]
    fun_prop
  have hi : entireH q = (entireSeries q 0).sum := by
    ext z : 1
    simp only [entireH,←he,root_square]
    ring_nf
  rwa [hi]

theorem poly_limit (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) (hc : 0 ≤ c) :
    Tendsto (fun n => polynomialH q x n c) atTop (𝓝 (H q x)) := by
  have hs := seriesDiff c hq
  have hd := (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
    (entireH_diff hq).differentiableOn
  have he : (fun t : ℂ => (entireSeries q c).sum (t-c)) = entireH q := by
    apply real_ray (a:=c) _ hd
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith : c<c+1))] with t ht hu
      change c < t at ht
      change t < c+1 at hu
      rw [entireH_eq hq (hc.trans ht.le)]
      exact seriesLocal hq (hc.trans ht.le) hc (by rw [abs_le];constructor <;> linarith)
    apply (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
    rw [differentiableOn_univ]
    fun_prop
  apply Filter.tendsto_ofReal_iff.mp
  rw [← entireH_eq hq hx,←he]
  exact seriesLimit hq x c

/-- Taylor pairing on either side of v. All odd contributions are nonpositive. -/
theorem H_reflect (hq : q ∈ Ioo (0:ℝ) (1/2)) (hb : 0 < b)
    (hp : ∀ z ∈ Ico 0 b, 0 < D q z) (he : D q b = 0)
    {v d : ℝ} (hv : v ∈ Icc 0 b) (hd : d ∈ Icc 0 v) :
    H q (v+d) ≤ H q (v-d) := by
  have h₁ := poly_limit hq (add_nonneg hv.1 hd.1) hv.1
  have h₂ := poly_limit hq (sub_nonneg.mpr hd.2) hv.1
  apply le_of_tendsto_of_tendsto' h₁ h₂
  intro n
  unfold polynomialH
  apply Finset.sum_le_sum
  intro j _
  rw [show v-(v+d)=-d by ring,show v-(v-d)=d by ring]
  cases j with
  | zero => simp
  | succ j =>
    have hj : 0 ≤ familyJet q (j+1) v := by
      cases j with
      | zero =>
        rw [jet_one hq]
        rcases hv.2.eq_or_lt with rfl|h
        · exact he.ge
        exact (hp _ ⟨hv.1,h⟩).le
      | succ j => exact (jet_top_strict hq hb hp j hv).le
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hj
    apply (le_abs_self _).trans
    rw [abs_pow,abs_neg,abs_of_nonneg hd.1]

end Lp.Arc.Fourier.LobeFamily
end

#print axioms Lp.Arc.Fourier.LobeFamily.entireH_diff
#print axioms Lp.Arc.Fourier.LobeFamily.entireH_eq
#print axioms Lp.Arc.Fourier.LobeFamily.H_reflect


