import MomentConvexity

/-! §6. Apply the strict convexity lemma for log C before estimating at 4/17. -/
noncomputable section
open Set Real Filter Topology
namespace Lp

namespace Moments

theorem log_rate_strict :
    StrictMonoOn (fun q => 3*q*Bounds.S (2*q) (q^2)) (Ioo (0:ℝ) (1/2)) := by
  have hm := log_strict.strictMonoOn_deriv (fun _ hq =>
    (Euler.series_closed hq).differentiableAt)
  intro x hx y hy hxy
  have h := hm (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy
  rw [(log_deriv hx).deriv, (log_deriv hy).deriv] at h
  exact h

end Moments

namespace Bounds

theorem log_rate_cutoff {q : ℝ} (hq : 0 < q) (hu : q ≤ 4/17) :
    3*q * S (2*q) (q^2) < Real.log 2 := by
  have hx : q ∈ Ioo (0:ℝ) (1/2) := ⟨hq,hu.trans_lt (by norm_num)⟩
  have hy : (4:ℝ)/17 ∈ Ioo (0:ℝ) (1/2) := by constructor <;> norm_num
  refine (Moments.log_rate_strict.monotoneOn hx hy hu).trans_lt ?_
  change 3*((4:ℝ)/17)*S (2*(4/17)) ((4/17)^2) < Real.log 2
  rw [show 3*((4:ℝ)/17)=12/17 by norm_num, show 2*((4:ℝ)/17)=8/17 by norm_num,
    show ((4:ℝ)/17)^2 = 16/289 by norm_num]
  exact derivative_margin

theorem pair_deriv_negative {w : ℝ → ℝ}
    (hpos : ∀ q ∈ Ioo (0 : ℝ) (1/2), 0 < w q)
    (hd : ∀ q ∈ Ioc (0 : ℝ) (4/17),
      HasDerivAt (fun r => Real.log (w r)) (3*q*S (2*q) (q^2) - Real.log 2) q)
    {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (4/17)) :
    DifferentiableAt ℝ w q ∧ deriv w q < 0 := by
  have hq' : q ∈ Ioo (0 : ℝ) (1/2) := ⟨hq.1,hq.2.trans_lt (by norm_num)⟩
  have hd' : HasDerivAt w (Real.exp (Real.log (w q)) *
      (3*q*S (2*q) (q^2) - Real.log 2)) q := by
    apply (hd q hq).exp.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hq'.1 hq'.2] with r hr
    exact (Real.exp_log (hpos r hr)).symm
  refine ⟨hd'.differentiableAt,?_⟩
  rw [hd'.deriv]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr (log_rate_cutoff hq.1 hq.2))

theorem strictAnti_log_rate {w : ℝ → ℝ}
    (hpos : ∀ q ∈ Ioo (0 : ℝ) (1/2), 0 < w q)
    (hd : ∀ q ∈ Ioc (0 : ℝ) (4/17),
      HasDerivAt (fun r => Real.log (w r)) (3*q*S (2*q) (q^2) - Real.log 2) q) :
    StrictAntiOn w (Ioc (0 : ℝ) (4/17)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (fun _ hq => (pair_deriv_negative hpos hd hq).1.continuousAt.continuousWithinAt) ?_
  exact fun _ hq => (pair_deriv_negative hpos hd (interior_subset hq)).2

/-- The intermediate bound in the second estimate, before substituting
q₀ = 4/17 into the decreasing series. -/
theorem euler_bound_exact {q : ℝ} (hq : 4/17 ≤ q) (hq' : q < 1/2) :
    (∑' k, eulerTerm q k) ≤ (1-2*q)*S q (5*(1-2*q)^2/9) ∧
    (1-2*q)*S q (5*(1-2*q)^2/9) ≤ 9/17 * S (4/17) (45/289) := by
  have ha : (1-2*q)^2 ≤ (9/17:ℝ)^2 := by gcongr <;> linarith
  have hs : Summable (fun k => lambdaTerm k q) :=
    (series_sum (x:=q) (y:=5*(1-2*q)^2/9) (by linarith) (by linarith)).1.mul_left _
  have ht := (series_sum (x:=4/17) (y:=45/289) (by norm_num) (by norm_num)).1.mul_left (9/17:ℝ)
  have he := Summable.of_nonneg_of_le (fun k => (euler_term_lambda hq hq' k).1)
    (fun k => (euler_term_lambda hq hq' k).2) hs
  unfold S
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine ⟨he.tsum_le_tsum (fun k => (euler_term_lambda hq hq' k).2) hs, hs.tsum_le_tsum ?_ ht⟩
  intro k
  have h := (lambdaTerm_strict k).antitoneOn
    (show (4/17:ℝ) ∈ Ico (4/17:ℝ) (1/2) from ⟨le_rfl,by norm_num⟩) ⟨hq,hq'⟩ hq
  change lambdaTerm k q ≤ 9/17 * summand (4/17) (45/289) k
  unfold lambdaTerm at h ⊢
  norm_num at h ⊢
  exact h

theorem lambda_by_series {q l : ℝ} (hq : 4/17 ≤ q) (hq' : q < 1/2) (hl : 0 < l)
    (h : Real.log l / (1 - 2*q) + Real.log 2 = ∑' k, eulerTerm q k) : l < 1 := by
  obtain ⟨he,hc⟩ := euler_bound_exact hq hq'
  have hn : Real.log l / (1-2*q) < 0 := by linarith only [h,he,hc,lambda_margin]
  have hneg := (div_lt_iff₀ (show 0 < 1-2*q by linarith)).mp hn
  exact (Real.log_lt_log_iff hl one_pos).mp (by simpa using hneg)

theorem improve_origin_interval {F G : ℝ → ℝ} {c : ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (G t) t)
    (hg : G 0 = 0) (hdg : HasDerivAt G c 0) (hc : 0 < c) :
    ∃ u ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) u, F 0 < F t := by
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < G t := by
    filter_upwards [eventually_mem_nhdsWithin,
      hdg.tendsto_slope_zero_right.eventually (lt_mem_nhds hc)] with t ht he
    have ht' : 0 < t := ht
    simp only [zero_add, hg, sub_zero, smul_eq_mul] at he
    by_contra! hno
    exact he.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hno)
  obtain ⟨u, hu, hup⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset
    (s := {t | 0 < G t}) (show (0 : ℝ) < 1 by norm_num)).mp hp
  have hm : StrictMonoOn F (Icc (0 : ℝ) u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hd t ⟨ht.1, ht.2.trans hu.2⟩).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t ⟨ht.1.le, ht.2.le.trans hu.2⟩).deriv]
    exact hup ht
  exact ⟨u,hu,fun _ ht => hm ⟨le_rfl,hu.1.le⟩ ⟨ht.1.le,ht.2.le⟩ ht.1⟩

/-- The §5 arc estimate, Euler's identity and the second derivative formula
yield the second comparison of Lemma 6.2. Here F is normalized by W₂. -/
theorem cutoff_by_series {F G : ℝ → ℝ} {q l u v : ℝ}
    (hq : 4/17 ≤ q) (hq' : q < 1/2) (hl : 0 < l)
    (h : Real.log l / (1 - 2*q) + Real.log 2 = ∑' k, eulerTerm q k)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (G t) t)
    (hg : G 0 = 0) (hdg : HasDerivAt G ((1-l)/2) 0)
    (hu : 0 < u) (h₀ : F 0 = 1)
    (harc : ∀ t ∈ Ioo (0 : ℝ) 1, u * F t < max u v) : u < v := by
  have hl' := lambda_by_series hq hq' hl h
  obtain ⟨r,hr,hpos⟩ := improve_origin_interval hd hg hdg (by linarith)
  obtain ⟨t,ht₀,htr⟩ := exists_between hr.1
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨ht₀,htr.trans_le hr.2⟩
  have ht' := hpos t ⟨ht₀,htr⟩
  have hgt := mul_lt_mul_of_pos_left ht' hu
  rw [h₀, mul_one] at hgt
  exact (lt_max_iff.mp (hgt.trans (harc t ht))).resolve_left (lt_irrefl _)

end Bounds

/-- Keep the comparison inputs together and use the logarithmic rate lemma
for the decrease of the two-coordinate section. -/
structure SavedComparison (W : ℕ → ℝ → ℝ) : Prop where
  inputs : ComparisonInputs W

variable {W : ℕ → ℝ → ℝ}

theorem SavedComparison.toCrossing (h : SavedComparison W) : CrossingHyp W where
  cont_two := h.inputs.cont_two
  cont := h.inputs.cont
  near_zero := by
    obtain ⟨c, hc, hlim⟩ := h.inputs.origin
    exact hlim.eventually (lt_mem_nhds hc)
  inc_q := by
    intro n hn
    exact strictMonoOn_of_deriv_pos (convex_Ioo _ _) (h.inputs.cont hn)
      (fun q hq => h.inputs.deriv_pos hn q (interior_subset hq))
  inc_n := h.inputs.inc_n
  conv := by
    intro q hq
    obtain ⟨P, hp, herr⟩ := h.inputs.fourier q hq
    exact fourier_tail_limit hp herr
  dec_two := Bounds.strictAnti_log_rate h.inputs.positive h.inputs.log_deriv
  vs_three := by
    intro q hq
    obtain ⟨l, F, G, hl, he, hd, hg, hdg, h₀, harc⟩ := h.inputs.origin_arc q hq
    exact Bounds.cutoff_by_series hq.1 hq.2 hl he hd hg hdg
      (h.inputs.positive q ⟨lt_of_lt_of_le (by norm_num) hq.1, hq.2⟩) h₀ harc

theorem SavedComparison.thresholds (h : SavedComparison W) :
    ∃ (p : ℕ → ℝ) (pInf : ℝ), Thresholds W p pInf :=
  exists_thresholds h.toCrossing

end Lp
end

#print axioms Lp.Moments.log_rate_strict
#print axioms Lp.SavedComparison.thresholds
