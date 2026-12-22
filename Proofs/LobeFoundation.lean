import S4SincAll
noncomputable section
open MeasureTheory Set Filter Real Topology

namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

/-- On a closed interval a uniform integrable derivative bound suffices
for differentiation from the right, including at its left endpoint. -/
theorem right_expectation {μ : Measure ℝ} {F G : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    {x R : ℝ} (hx : x < R) (hint : ∀ y ∈ Icc x R, Integrable (F y) μ)
    (hb : Integrable b μ)
    (hd : ∀ᵐ v ∂μ, ∀ y ∈ Icc x R,
      HasDerivWithinAt (fun t => F t v) (G y v) (Ici x) y ∧ ‖G y v‖ ≤ b v) :
    HasDerivWithinAt (fun t => ∫ v, F t v ∂μ) (∫ v, G x v ∂μ) (Ici x) x := by
  have hx' := left_mem_Icc.mpr hx.le
  let K (t v : ℝ) := (F t v - F x v)/(t-x)
  have ht : Tendsto (fun t => ∫ v, K t v ∂μ) (𝓝[>] x) (𝓝 (∫ v, G x v ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hb ?_
    · filter_upwards [Ioo_mem_nhdsGT hx] with t ht
      exact (((hint _ (Ioo_subset_Icc_self ht)).sub (hint _ hx')).div_const _).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hx] with t ht
      filter_upwards [hd] with v hv
      have hs : Icc x t ⊆ Icc x R := Icc_subset_Icc_right ht.2.le
      obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun y => F y v) (fun y => G y v)
        ht.1 (fun _ hy => (hv _ (hs hy)).1.continuousWithinAt.mono (fun _ hz => hz.1))
        (fun _ hy => (hv _ (hs (Ioo_subset_Icc_self hy))).1.hasDerivAt (Ici_mem_nhds hy.1))
      exact (show ‖K t v‖ = ‖G u v‖ from congrArg norm he.symm).le.trans
        (hv _ (hs (Ioo_subset_Icc_self hu))).2
    filter_upwards [hd] with v hv
    have hd' := (hv x hx').1
    rw [hasDerivWithinAt_iff_tendsto_slope,Ici_diff_left] at hd'
    apply hd'.congr'
    filter_upwards with t
    rw [slope_def_field]
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_diff_left]
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT hx] with t ht
  rw [slope_def_field]
  simp only [K,integral_div,integral_sub (hint _ (Ioo_subset_Icc_self ht)) (hint _ hx')]

variable {q p a x v : ℝ}

theorem scale_finite (hq : q ∈ Ioo (0 : ℝ) (1/2)) : IsFiniteMeasure (mix (1/q)) := by

  obtain ⟨b,hb,hv⟩ := Metric.eventually_nhds_iff.mp
    (show ∀ᶠ x in 𝓝 (0:ℝ), 0 < profile q x from
      (profile_cont hq.1).continuousAt.eventually
        (lt_mem_nhds (by rw [profile_zero hq.1]; exact zero_lt_one)))
  let z := b/2
  have hz : 0 < z := half_pos hb
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hz.le)
    (profile_cont hq.1).continuousOn
  have hp : 0 < profile q u := hv (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hu.1]; exact hu.2.trans_lt (half_lt_self hb))
  apply (integrable_const_iff_isFiniteMeasure hp.ne').mp
  apply (mixed_chi hq hz).1.mono' aestronglyMeasurable_const
  filter_upwards [mix_range (q_domain hq)] with v hv
  rw [Real.norm_of_nonneg hp.le]
  exact hmin (show v^2*z ∈ Icc (0:ℝ) z from
    ⟨mul_nonneg (sq_nonneg v) hz.le, mul_le_of_le_one_left hz.le (pow_le_one₀ hv.1.le hv.2.le)⟩)

private theorem profile_bound (hq : 0 < q) (x : ℝ) : ‖profile q x‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  rcases le_total x 0 with h | h
  · rw [profile, Real.sqrt_eq_zero_of_nonpos h, chi, (standard_density hq).transform_zero,
      abs_one]
  rcases h.eq_or_lt with h | h
  · rw [← h, profile_zero hq, abs_one]
  exact ((standard_density hq).strict (Real.sqrt_pos.mpr h)).le

theorem profile_int (hq : q ∈ Ioo (0 : ℝ) (1/2)) (x : ℝ) :
    Integrable (fun v => profile q (v^2*x)) (mix (1/q)) := by
  haveI := scale_finite hq
  refine (integrable_const (1:ℝ)).mono' ?_ (Eventually.of_forall fun v => profile_bound hq.1 _)
  exact ((profile_cont hq.1).comp
    ((continuous_id'.pow 2).mul continuous_const)).aestronglyMeasurable

def profileSlope (q x : ℝ) :=
  intensity q * ∫ v, profile q (v^2*x) ∂mix (1/q)

def hazard (q x : ℝ) := profileSlope q x / profile q x

theorem profile_deriv (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hx : 0 < x) :
    HasDerivAt (profile q) (-profileSlope q x) x := (mixed_chi hq hx).2

theorem profileSlope_cont (hq : q ∈ Ioo (0 : ℝ) (1/2)) : Continuous (profileSlope q) := by
  haveI := scale_finite hq
  unfold profileSlope
  apply continuous_const.mul
  refine continuous_of_dominated (fun _ => ?_)
    (fun _ => Eventually.of_forall fun _ => profile_bound hq.1 _)
    (integrable_const (1:ℝ)) (Eventually.of_forall fun _ => ?_)
  · exact ((profile_cont hq.1).comp
      ((continuous_id'.pow 2).mul continuous_const)).aestronglyMeasurable
  · exact (profile_cont hq.1).comp (continuous_const.mul continuous_id')


theorem potential_limit (hq : 0 < q) :
    Tendsto (potential q) (𝓝[>] 0) (𝓝 (1/2)) := by
  obtain ⟨r,hr,h⟩ := (standard_density hq).cutoff (chi_square_integrable hq).integrableOn
  have hlog := ((standard_density hq).kernel hr h).log_quadratic
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Real.sqrt_pos.mpr hx
  have he := (hlog.comp hs).neg
  norm_num at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change -(Real.log (chi q (√x)) / (√x) ^ 2) = potential q x
  rw [Real.sq_sqrt (le_of_lt hx), potential, neg_div]


namespace LobeFamily
theorem within_right {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t, 0 < t → HasDerivAt f (g t) t) (hx : 0 ≤ x) :
    HasDerivWithinAt f (g x) (Ici 0) x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      hf.continuousWithinAt self_mem_nhdsWithin ?_
    apply ((hg.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hd t ht).deriv.symm
  exact (hd x h).hasDerivWithinAt


end LobeFamily

theorem profileSlope_zero (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    profileSlope q 0 = 1/2 := by
  have h := (radial_beta_sinc hq 0).2.2
  have he := profile_radius_identity hq (x:=0) le_rfl
  rw [Real.sqrt_zero] at he
  rw [←integral_congr_ae he,mul_assoc,←profileSlope] at h
  have hs : tiltedSinc q 0 = 1 := by
    simp only [tiltedSinc,zero_mul,sinc₀,if_true,mul_one]
    exact (standard_density hq.1).second
  linarith

end Lp.Arc.Fourier
end

/-! Derivatives of H and D, placed before the tail reflection to follow §4.3. -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier.LobeFamily
open Lp.Layers Lp.FourierTail

variable {q x : ℝ}

def law (q : ℝ) := ENNReal.ofReal (2*intensity q) • mix (1/q)

theorem expectation (hq : q ∈ Ioo (0:ℝ) (1/2)) (g : ℝ → ℝ) :
    (∫ v, g v ∂law q) = 2*intensity q * ∫ v, g v ∂mix (1/q) := by
  have h := intensity_pos hq
  rw [law,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]

theorem probability (hq : q ∈ Ioo (0:ℝ) (1/2)) : IsProbabilityMeasure (law q) := by
  have h := profileSlope_zero hq
  simp only [profileSlope,mul_zero,profile_zero hq.1] at h
  have he : (∫ _v, (1:ℝ) ∂law q) = 1 := by
    rw [expectation hq,mul_assoc,h]
    norm_num
  rw [integral_const,smul_eq_mul,mul_one,Measure.real] at he
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp he⟩

theorem law_range (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∀ᵐ v ∂law q, v ∈ Ioo (0:ℝ) 1 :=
  Measure.ae_smul_measure (mix_range (q_domain hq)) _


def H (q y : ℝ) := profile q (2*y)
def D (q y : ℝ) := 2*profileSlope q (2*y)

theorem D_expectation (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    D q x = ∫ v, H q (v^2*x) ∂law q := by
  rw [D,profileSlope,expectation hq,mul_assoc]
  simp_rw [H,show ∀ v : ℝ, v^2*(2*x) = 2*(v^2*x) from fun _ => by ring]

theorem H_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) :
    HasDerivWithinAt (H q) (-(∫ v, H q (v^2*x) ∂law q)) (Ici 0) x := by
  rw [← D_expectation hq]
  have hf := profile_cont hq.1
  have hg := profileSlope_cont hq
  refine within_right (g := fun u => -D q u) (by unfold H; fun_prop)
    (by unfold D; fun_prop) ?_ hx
  intro t ht
  have hd := (profile_deriv hq (mul_pos two_pos ht)).comp t (h := fun u => 2*u)
    ((hasDerivAt_id' t).const_mul 2)
  apply hd.congr_deriv
  dsimp only [D]
  ring





/-- Signed derivatives in §4.3.  The variable of integration is V with S=V². -/
def familyJet (q : ℝ) : ℕ → ℝ → ℝ
  | 0 => H q
  | n+1 => fun x => ∫ v, (v^2)^n * familyJet q n (v^2*x) ∂law q

theorem jet_one (hq : q ∈ Ioo (0:ℝ) (1/2)) : familyJet q 1 = D q := by
  ext x
  rw [D_expectation hq]
  simp [familyJet]

private theorem jet_unit {v a : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (ha : ‖a‖ ≤ 1) (n : ℕ) :
    ‖(v^2)^n * a‖ ≤ 1 := by
  rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (sq_nonneg v) n)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (sq_nonneg v) (pow_le_one₀ hv.1.le hv.2.le))).trans ha

theorem jet_cont_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    Continuous (familyJet q n) ∧ ∀ x, ‖familyJet q n x‖ ≤ 1 := by
  letI := probability hq
  induction n with
  | zero =>
    have hc := profile_cont hq.1
    refine ⟨by unfold familyJet H;fun_prop,fun x => ?_⟩
    rw [Real.norm_eq_abs]
    exact chi_le_one hq.1 _
  | succ n ih =>
    have hc := ih.1
    have hb (x : ℝ) : ∀ᵐ v ∂law q, ‖(v^2)^n * familyJet q n (v^2*x)‖ ≤ 1 :=
      (law_range hq).mono fun _ hv => jet_unit hv (ih.2 _) n
    rw [familyJet]
    constructor
    · exact continuous_of_dominated (fun x => by fun_prop) hb
        (integrable_const (1:ℝ)) (Eventually.of_forall fun v => by fun_prop)
    intro x
    simpa using norm_integral_le_of_norm_le_const (hb x)

theorem jet_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) (x : ℝ) :
    Integrable (fun v => (v^2)^n * familyJet q n (v^2*x)) (law q) := by
  letI := probability hq
  obtain ⟨hc,hb⟩ := jet_cont_bound hq n
  exact (integrable_const (1:ℝ)).mono' (by fun_prop)
    ((law_range hq).mono fun _ hv => jet_unit hv (hb _) n)

theorem jet_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (familyJet q n) (-familyJet q (n+1) x) (Ici 0) x := by
  letI := probability hq
  induction n generalizing x with
  | zero =>
    rw [jet_one hq, D_expectation hq]
    exact H_deriv hq hx
  | succ n ih =>
    obtain ⟨hc,hb⟩ := jet_cont_bound hq n
    obtain ⟨hc',hb'⟩ := jet_cont_bound hq (n+1)
    refine within_right (g := fun t => -familyJet q (n+2) t) hc'
      (jet_cont_bound hq (n+2)).1.neg ?_ hx
    intro t ht
    have e : -familyJet q (n+2) t = ∫ v, -((v^2)^(n+1)*familyJet q (n+1) (v^2*t)) ∂law q := by
      rw [integral_neg, familyJet]
    dsimp only
    rw [e]
    conv => arg 1; rw [familyJet]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t v : ℝ => (v^2)^n * familyJet q n (v^2*t))
      (F' := fun t v : ℝ => -((v^2)^(n+1)*familyJet q (n+1) (v^2*t)))
      (x₀ := t) ht (Eventually.of_forall fun _ => by fun_prop) (jet_int hq n t)
      (by fun_prop) ?_ (integrable_const (1:ℝ)) ?_).2
    · filter_upwards [law_range hq] with v hv
      intro u _
      rw [norm_neg]
      exact jet_unit hv (hb' _) _
    · filter_upwards [law_range hq] with v hv
      intro u hu
      have hu' : 0 < u := by
        rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hu
        linarith [hu.1]
      have hp := mul_pos (pow_pos hv.1 2) hu'
      apply ((((ih hp.le).hasDerivAt (Ici_mem_nhds hp)).comp u
        ((hasDerivAt_id' u).const_mul (v^2))).const_mul ((v^2)^n)).congr_deriv
      ring

theorem jet_strict (hq : q ∈ Ioo (0:ℝ) (1/2)) {b : ℝ} (_hb : 0 < b)
    (hp : ∀ z ∈ Ico 0 b, 0 < D q z) (n : ℕ) {x : ℝ} (hx : x ∈ Ico 0 b) :
    0 < familyJet q (n+1) x := by
  letI := probability hq
  induction n generalizing x with
  | zero => rw [jet_one hq]; exact hp x hx
  | succ n ih =>
    have hv : ∀ᵐ v ∂law q, 0 < (v^2)^(n+1) * familyJet q (n+1) (v^2*x) := by
      filter_upwards [law_range hq] with v hv
      exact mul_pos (pow_pos (pow_pos hv.1 _) _) (ih ⟨mul_nonneg (sq_nonneg _) hx.1,
        (mul_le_of_le_one_left hx.1 (pow_le_one₀ hv.1.le hv.2.le)).trans_lt hx.2⟩)
    rw [familyJet]
    apply (integral_pos_iff_support_of_nonneg_ae (hv.mono fun _ h => h.le) (jet_int hq (n+1) x)).mpr
    exact (show 0 < (law q) Set.univ by simp).trans_le (measure_mono_ae (hv.mono fun _ h _ => h.ne'))


theorem jet_top_strict (hq : q ∈ Ioo (0:ℝ) (1/2)) {b : ℝ} (hb : 0 < b)
    (hp : ∀ z ∈ Ico 0 b, 0 < D q z) (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 b) :
    0 < familyJet q (n+2) x := by
  letI := probability hq
  have hv : ∀ᵐ v ∂law q, 0 < (v^2)^(n+1) * familyJet q (n+1) (v^2*x) := by
    filter_upwards [law_range hq] with v hv
    have h : v^2*x < b :=
      (mul_le_mul_of_nonneg_left hx.2 (sq_nonneg _)).trans_lt
        (mul_lt_of_lt_one_left hb (pow_lt_one₀ hv.1.le hv.2 (by decide)))
    exact mul_pos (pow_pos (pow_pos hv.1 _) _) (jet_strict hq hb hp n ⟨mul_nonneg (sq_nonneg _) hx.1,h⟩)
  rw [familyJet]
  apply (integral_pos_iff_support_of_nonneg_ae (hv.mono fun _ h => h.le) (jet_int hq (n+1) x)).mpr
  exact (show 0 < (law q) Set.univ by simp).trans_le (measure_mono_ae (hv.mono fun _ h _ => h.ne'))

theorem jet_iterated (hq : q ∈ Ioo (0:ℝ) (1/2)) (n m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    iteratedDerivWithin n (familyJet q m) (Ici 0) x = (-1:ℝ)^n * familyJet q (m+n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDerivWithin_succ,derivWithin_congr (show EqOn (iteratedDerivWithin n (familyJet q m) (Ici 0)) (fun t => (-1:ℝ)^n * familyJet q (m+n) t) (Ici 0) from fun _ hy => ih hy) (ih hx),
      ((jet_deriv hq (m+n) hx).const_mul ((-1:ℝ)^n)).derivWithin (uniqueDiffOn_Ici _ _ hx)]
    rw [← Nat.add_assoc,pow_succ]
    ring

/-- The normalized second member of the family. -/
def F5 (q y : ℝ) := D q (y/(1-theta q))

/-- The law of S_{5/2} is the S/μ size-biased law, written on test functions. -/
def weighted5 (q : ℝ) (g : ℝ → ℝ) := ∫ v, v^2 / (1-theta q) * g (v^2) ∂law q

theorem F5_first (hq : q ∈ Ioo (0:ℝ) (1/2)) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (F5 q) (-familyJet q 2 (x/(1-theta q))/(1-theta q)) (Ici 0) x := by
  have hm : 0 < 1-theta q := by linarith [(theta_range hq).2]
  have hd := (jet_deriv hq 1 (div_nonneg hx hm.le)).comp x
    (h := fun t => t/(1-theta q)) ((hasDerivAt_id' x).div_const (1-theta q)).hasDerivWithinAt
    (fun _ ht => div_nonneg ht hm.le)
  rw [jet_one hq] at hd
  apply hd.congr_deriv
  ring

/-- The second normalized dilation equation on the entire nonnegative half-axis. -/
theorem family5_ode (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) :
    HasDerivWithinAt (F5 q) (-weighted5 q (fun s => F5 q (s*x))) (Ici 0) x := by
  apply (F5_first hq hx).congr_deriv
  rw [neg_div,weighted5,show familyJet q 2 = fun y =>
    ∫ v, (v^2)^1 * familyJet q 1 (v^2*y) ∂law q from rfl,jet_one hq,← integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards with v
  rw [pow_one, F5, ← mul_div_assoc]
  ring

theorem F5_second (hq : q ∈ Ioo (0:ℝ) (1/2)) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (derivWithin (F5 q) (Ici 0))
      (familyJet q 3 (x/(1-theta q))/(1-theta q)^2) (Ici 0) x := by
  have hm : 0 < 1-theta q := by linarith [(theta_range hq).2]
  have hd := (jet_deriv hq 2 (div_nonneg hx hm.le)).comp x
    (h := fun t => t/(1-theta q)) ((hasDerivAt_id' x).div_const (1-theta q)).hasDerivWithinAt
    (fun _ ht => div_nonneg ht hm.le)
  have he (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :=
    (F5_first hq (show 0 ≤ t from ht)).derivWithin (uniqueDiffOn_Ici _ _ ht)
  have hi : HasDerivWithinAt (fun t => -familyJet q 2 (t/(1-theta q))/(1-theta q))
      (familyJet q 3 (x/(1-theta q))/(1-theta q)^2) (Ici 0) x := by
    apply (hd.neg.div_const _).congr_deriv
    field_simp
  exact hi.congr he (he x hx)

theorem F5_signs (hq : q ∈ Ioo (0:ℝ) (1/2)) {b : ℝ} (hb : 0 < b)
    (hp : ∀ z ∈ Ico 0 b, 0 < D q z) {x : ℝ} (hx : x ∈ Icc 0 ((1-theta q)*b)) :
    0 < -derivWithin (F5 q) (Ici 0) x ∧
    0 < derivWithin (derivWithin (F5 q) (Ici 0)) (Ici 0) x := by
  have hm : 0 < 1-theta q := by linarith [(theta_range hq).2]
  have hx' : x/(1-theta q) ∈ Icc 0 b :=
    ⟨div_nonneg hx.1 hm.le,(div_le_iff₀ hm).mpr (by rw [mul_comm]; exact hx.2)⟩
  rw [(F5_first hq hx.1).derivWithin (uniqueDiffOn_Ici _ _ hx.1),
    (F5_second hq hx.1).derivWithin (uniqueDiffOn_Ici _ _ hx.1),neg_div,neg_neg]
  exact ⟨div_pos (jet_top_strict hq hb hp 0 hx') hm,
    div_pos (jet_top_strict hq hb hp 1 hx') (sq_pos_of_pos hm)⟩

theorem D_alternating (hq : q ∈ Ioo (0:ℝ) (1/2)) {b : ℝ} (hb : 0 < b)
    (hp : ∀ z ∈ Ico 0 b, 0 < D q z) (j : ℕ) {x : ℝ} (hx : x ∈ Icc 0 b) :
    0 < (-1:ℝ)^(j+1) * iteratedDerivWithin (j+1) (D q) (Ici 0) x := by
  rw [← jet_one hq,jet_iterated hq _ _ hx.1,← mul_assoc,← mul_pow,
    neg_mul_neg,one_mul,one_pow,one_mul,show 1+(j+1)=j+2 by omega]
  have hm : 0 < 1-theta q := by linarith [(theta_range hq).2]
  have hs := F5_signs hq hb hp
    (show (1-theta q)*x ∈ Icc 0 ((1-theta q)*b) from
      ⟨mul_nonneg hm.le hx.1,mul_le_mul_of_nonneg_left hx.2 hm.le⟩)
  rw [(F5_first hq (mul_nonneg hm.le hx.1)).derivWithin (uniqueDiffOn_Ici _ _ (mul_nonneg hm.le hx.1)),
    (F5_second hq (mul_nonneg hm.le hx.1)).derivWithin (uniqueDiffOn_Ici _ _ (mul_nonneg hm.le hx.1)),
    neg_div,neg_neg,mul_div_cancel_left₀ _ hm.ne'] at hs
  rw [lt_div_iff₀ hm,zero_mul,lt_div_iff₀ (sq_pos_of_pos hm),zero_mul] at hs
  match j with
  | 0 => exact hs.1
  | 1 => exact hs.2
  | j+2 => exact jet_top_strict hq hb hp (j+2) hx

end Lp.Arc.Fourier.LobeFamily
end


/-! §4.1. First contact proof of positivity of the second derivative of the
negative logarithmic derivative. J₀=H and J₁=D. The S/μ weighting for D
is represented without rescaling the independent variable. -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier.LobeFamily.FirstContact

variable {q x y R : ℝ} {m : ℕ}

def h (q : ℝ) (m : ℕ) (x : ℝ) := familyJet q (m+1) x / familyJet q m x

def h₁ (q : ℝ) (m : ℕ) (x : ℝ) :=
  h q m x ^ 2 - familyJet q (m+2) x / familyJet q m x

def h₂ (q : ℝ) (m : ℕ) (x : ℝ) :=
  2 * h q m x * h₁ q m x + familyJet q (m+3) x / familyJet q m x -
    h q m x * (familyJet q (m+2) x / familyJet q m x)

theorem first (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) (hp : 0 < familyJet q m x) :
    HasDerivWithinAt (h q m) (h₁ q m x) (Ici 0) x := by
  apply ((jet_deriv hq (m+1) hx).div (jet_deriv hq m hx) hp.ne').congr_deriv
  unfold h₁ h
  field_simp
  ring

theorem second (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) (hp : 0 < familyJet q m x) :
    HasDerivWithinAt (h₁ q m) (h₂ q m x) (Ici 0) x := by
  apply (((first hq hx hp).pow 2).sub
    ((jet_deriv hq (m+2) hx).div (jet_deriv hq m hx) hp.ne')).congr_deriv
  simp only [h₂,h₁,h,Nat.reduceSub,pow_one]
  field_simp
  ring

private theorem h_cont (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hp : ∀ x ∈ Icc 0 R, 0 < familyJet q m x) :
    ContinuousOn (h q m) (Icc 0 R) :=
  (jet_cont_bound hq _).1.continuousOn.div (jet_cont_bound hq _).1.continuousOn
    (fun _ hx => (hp _ hx).ne')

private theorem h₁_cont (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hp : ∀ x ∈ Icc 0 R, 0 < familyJet q m x) :
    ContinuousOn (h₁ q m) (Icc 0 R) :=
  ((h_cont hq hp).pow 2).sub ((jet_cont_bound hq _).1.continuousOn.div
    (jet_cont_bound hq _).1.continuousOn (fun _ hx => (hp _ hx).ne'))

def scaling (q : ℝ) (m : ℕ) := ∫ v, (v^2)^m ∂law q

def scaledHazard (q : ℝ) (m : ℕ) (x : ℝ) := h q m (x/scaling q m) / scaling q m

private theorem scale_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    Integrable (fun v : ℝ => (v^2)^n) (law q) := by
  letI := probability hq
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
  filter_upwards [law_range hq] with v hv
  rw [Real.norm_of_nonneg (pow_nonneg (sq_nonneg v) n)]
  exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hv.1.le hv.2.le)

theorem mass_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (m : ℕ) : 0 < scaling q m := by
  letI := probability hq
  have hv : ∀ᵐ v ∂law q, 0 < (v^2)^m :=
    (law_range hq).mono fun _ h => pow_pos (sq_pos_of_pos h.1) _
  exact (integral_pos_iff_support_of_nonneg_ae (hv.mono fun _ h => h.le) (scale_int hq m)).mpr
    ((show 0 < (law q) Set.univ by simp).trans_le (measure_mono_ae (hv.mono fun _ h _ => h.ne')))

theorem scale_loss (hq : q ∈ Ioo (0:ℝ) (1/2)) (m : ℕ) :
    0 < 1 - ∫ v, (v^2)^m / scaling q m * v^2 ∂law q := by
  letI := probability hq
  have hs := mass_pos hq m
  have hv : ∀ᵐ v ∂law q, 0 < (v^2)^m - (v^2)^(m+1) := by
    filter_upwards [law_range hq] with v hv
    rw [pow_succ,sub_pos]
    exact mul_lt_of_lt_one_right (pow_pos (sq_pos_of_pos hv.1) _)
      (pow_lt_one₀ hv.1.le hv.2 (show (2:ℕ) ≠ 0 by decide))
  have hd : 0 < ∫ v, (v^2)^m - (v^2)^(m+1) ∂law q := by
    apply (integral_pos_iff_support_of_nonneg_ae (hv.mono fun _ h => h.le)
      ((scale_int hq m).sub (scale_int hq (m+1)))).mpr
    exact (show 0 < (law q) Set.univ by simp).trans_le (measure_mono_ae (hv.mono fun _ h _ => h.ne'))
  rw [integral_sub (scale_int hq m) (scale_int hq (m+1)),sub_pos] at hd
  simp only [div_mul_eq_mul_div,← pow_succ,integral_div]
  exact sub_pos.mpr ((div_lt_one hs).mpr hd)

theorem scaled_origin (hq : q ∈ Ioo (0:ℝ) (1/2)) (hp : 0 < familyJet q m 0) :
    HasDerivWithinAt (scaledHazard q m)
      (1 - ∫ v, (v^2)^m / scaling q m * v^2 ∂law q) (Ici 0) 0 := by
  have hs := mass_pos hq m
  have he (n : ℕ) : familyJet q (n+1) 0 = scaling q n * familyJet q n 0 := by
    rw [familyJet]
    simp only [mul_zero,integral_mul_const,scaling]
  have h0 : 0 < familyJet q m (0 / scaling q m) := by rwa [zero_div]
  apply (((first hq (div_nonneg le_rfl hs.le) h0).comp 0
    (h := fun t => t/scaling q m)
    ((hasDerivAt_id' 0).div_const (scaling q m)).hasDerivWithinAt
    (fun _ ht => div_nonneg ht hs.le)).div_const _).congr_deriv
  simp only [h₁,h,zero_div,he (m+1),he m,div_mul_eq_mul_div,← pow_succ,integral_div]
  change _ = 1 - scaling q (m+1) / scaling q m
  field_simp

private theorem h₁_zero (hq : q ∈ Ioo (0:ℝ) (1/2)) (hp : 0 < familyJet q m 0) :
    0 < h₁ q m 0 := by
  have hs := mass_pos hq m
  have h0 : 0 < familyJet q m (0 / scaling q m) := by rwa [zero_div]
  have hd := ((first hq (div_nonneg le_rfl hs.le) h0).comp 0
    (h := fun t => t/scaling q m)
    ((hasDerivAt_id' 0).div_const (scaling q m)).hasDerivWithinAt
    (fun _ ht => div_nonneg ht hs.le)).div_const (scaling q m)
  have he := (hd.derivWithin (uniqueDiffOn_Ici (0:ℝ) 0 left_mem_Ici)).symm.trans
    ((scaled_origin hq hp).derivWithin (uniqueDiffOn_Ici (0:ℝ) 0 left_mem_Ici))
  have hj := scale_loss hq m
  rw [← he,zero_div,lt_div_iff₀ hs,zero_mul] at hj
  exact pos_of_mul_pos_left hj (by positivity)


/-- The second derivative numerator of F(sx)/F(x), with the s^m weighting. -/
def numerator (q : ℝ) (m : ℕ) (x v : ℝ) :=
  (h₁ q m x + h q m x ^ 2) * ((v^2)^m * familyJet q m (v^2*x)) -
    (2*h q m x) * ((v^2)^(m+1) * familyJet q (m+1) (v^2*x)) +
    (v^2)^(m+2) * familyJet q (m+2) (v^2*x)

theorem numerator_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (m : ℕ) (x : ℝ) :
    Integrable (numerator q m x) (law q) :=
  (((jet_int hq m x).const_mul _).sub ((jet_int hq (m+1) x).const_mul _)).add (jet_int hq (m+2) x)

def ratioG (q : ℝ) (m : ℕ) (s x : ℝ) := familyJet q m (s*x) / familyJet q m x

def logRateG (q : ℝ) (m : ℕ) (s x : ℝ) := h q m x - s*h q m (s*x)

theorem h_expectation (q : ℝ) (m : ℕ) (x : ℝ) :
    h q m x = ∫ v, (v^2)^m * ratioG q m (v^2) x ∂law q := by
  simp only [h,ratioG,familyJet,←mul_div_assoc,integral_div]

/-- Logarithmic derivative in the normalized F₅ coordinate. -/
theorem F5_log_expectation (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) :
    -derivWithin (F5 q) (Ici 0) x / F5 q x =
      weighted5 q (fun s => F5 q (s*x) / F5 q x) := by
  rw [(family5_ode hq hx).derivWithin (uniqueDiffOn_Ici _ _ hx),neg_neg,
    weighted5,weighted5,←integral_div]
  simp_rw [mul_div_assoc]

theorem h_expectation_ode (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) (m : ℕ) :
    h q m x = ∫ v, (v^2)^m * ratioG q m (v^2) x ∂law q := by
  by_cases he : m = 1
  · subst m
    have hμ : 0 < 1-theta q := by linarith [(theta_range hq).2]
    have hy := mul_nonneg hμ.le hx
    have hd := congrArg (fun a => (1-theta q)*a) (F5_log_expectation hq hy)
    dsimp only at hd
    rw [(F5_first hq hy).derivWithin (uniqueDiffOn_Ici _ _ hy),weighted5,
      ← integral_const_mul,F5,mul_div_cancel_left₀ _ hμ.ne'] at hd
    refine Eq.trans ?_ (hd.trans ?_)
    · rw [h,jet_one hq,show 1+1=2 by rfl]
      rw [show -(-familyJet q 2 x / (1-theta q)) = familyJet q 2 x / (1-theta q) by ring,
        ← mul_div_assoc, mul_div_cancel₀ _ hμ.ne']
    · apply integral_congr_ae
      filter_upwards with v
      rw [ratioG,jet_one hq,pow_one,F5,←mul_assoc,mul_div_cancel₀ _ hμ.ne',
        mul_left_comm (v^2),mul_div_cancel_left₀ _ hμ.ne']
  exact h_expectation q m x

theorem h₂_eq (hq : q ∈ Ioo (0:ℝ) (1/2)) (hp : 0 < familyJet q m x) :
    (∫ v, numerator q m x v ∂law q) = h₂ q m x * familyJet q m x := by
  have hA := (jet_int hq m x).const_mul (h₁ q m x + h q m x ^ 2)
  have hB := (jet_int hq (m+1) x).const_mul (2*h q m x)
  unfold numerator
  have he := integral_add (hA.sub hB) (jet_int hq (m+2) x)
  simp only [Pi.sub_apply] at he
  rw [he,integral_sub hA hB,integral_const_mul,
    integral_const_mul]
  change (h₁ q m x + h q m x ^ 2) * familyJet q (m+1) x -
    (2*h q m x)*familyJet q (m+2) x + familyJet q (m+3) x = _
  have hG := h_expectation q m x
  simp only [ratioG,← mul_div_assoc, integral_div] at hG
  have hE : familyJet q (m+1) x = h q m x * familyJet q m x :=
    (div_eq_iff hp.ne').mp hG.symm
  rw [hE]
  unfold h₂ h₁
  field_simp
  ring

theorem ratioG_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) {s : ℝ} (hs : 0 ≤ s)
    (hx : 0 ≤ x) (hp : 0 < familyJet q m x) (hz : 0 < familyJet q m (s*x)) :
    HasDerivWithinAt (ratioG q m s) (ratioG q m s x * logRateG q m s x) (Ici 0) x := by
  have hd := (jet_deriv hq m (mul_nonneg hs hx)).comp x (h := fun t => s*t)
    ((hasDerivAt_id' x).const_mul s).hasDerivWithinAt (fun _ ht => mul_nonneg hs ht)
  apply (hd.div (jet_deriv hq m hx) hp.ne').congr_deriv
  simp only [Function.comp_apply,ratioG,logRateG,h]
  field_simp
  ring

theorem logG_first (hq : q ∈ Ioo (0:ℝ) (1/2)) {s : ℝ} (hs : 0 ≤ s)
    (hx : 0 ≤ x) (hp : 0 < familyJet q m x) (hz : 0 < familyJet q m (s*x)) :
    HasDerivWithinAt (fun y => log (ratioG q m s y)) (logRateG q m s x) (Ici 0) x := by
  have h₀ : ratioG q m s x ≠ 0 := (div_pos hz hp).ne'
  apply ((ratioG_deriv hq hs hx hp hz).log h₀).congr_deriv
  rw [mul_div_cancel_left₀ _ h₀]

theorem logG_second (hq : q ∈ Ioo (0:ℝ) (1/2)) {s : ℝ} (hs : 0 ≤ s)
    (hx : 0 ≤ x) (hp : 0 < familyJet q m x) (hz : 0 < familyJet q m (s*x)) :
    HasDerivWithinAt (logRateG q m s) (h₁ q m x - s^2*h₁ q m (s*x)) (Ici 0) x := by
  have hd := (first hq (mul_nonneg hs hx) hz).comp x (h := fun t => s*t)
    ((hasDerivAt_id' x).const_mul s).hasDerivWithinAt (fun _ ht => mul_nonneg hs ht)
  apply ((first hq hx hp).sub (hd.const_mul s)).congr_deriv
  ring

theorem G_second (hq : q ∈ Ioo (0:ℝ) (1/2)) {s : ℝ} (hs : 0 ≤ s)
    (hx : 0 ≤ x) (hp : 0 < familyJet q m x) (hz : 0 < familyJet q m (s*x)) :
    HasDerivWithinAt (fun y => ratioG q m s y * logRateG q m s y)
      (ratioG q m s x * ((derivWithin (fun y => log (ratioG q m s y)) (Ici 0) x)^2 +
        derivWithin (logRateG q m s) (Ici 0) x)) (Ici 0) x := by
  rw [(logG_first hq hs hx hp hz).derivWithin (uniqueDiffOn_Ici _ _ hx),
    (logG_second hq hs hx hp hz).derivWithin (uniqueDiffOn_Ici _ _ hx)]
  apply ((ratioG_deriv hq hs hx hp hz).mul (logG_second hq hs hx hp hz)).congr_deriv
  ring

def weightedG (q : ℝ) (m : ℕ) (x v : ℝ) :=
  (v^2)^m * ratioG q m (v^2) x

def weightedG₁ (q : ℝ) (m : ℕ) (x v : ℝ) :=
  (h q m x * ((v^2)^m * familyJet q m (v^2*x)) -
   (v^2)^(m+1) * familyJet q (m+1) (v^2*x)) / familyJet q m x

def weightedG₂ (q : ℝ) (m : ℕ) (x v : ℝ) := numerator q m x v / familyJet q m x

theorem G_dominated (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hp : ∀ x ∈ Icc 0 R, 0 < familyJet q m x) :
    ∃ C : ℝ, ∀ x ∈ Icc 0 R, ∀ v ∈ Icc (0:ℝ) 1,
      ‖weightedG₁ q m x v‖ ≤ C ∧ ‖weightedG₂ q m x v‖ ≤ C := by
  let S := Icc (0:ℝ) R ×ˢ Icc (0:ℝ) 1
  have hk : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hf : MapsTo Prod.fst S (Icc (0:ℝ) R) := fun _ hx => hx.1
  have hc := (h_cont hq hp).comp continuous_fst.continuousOn hf
  have hd := (h₁_cont hq hp).comp continuous_fst.continuousOn hf
  have hm := (jet_cont_bound hq m).1
  have hn := (jet_cont_bound hq (m+1)).1
  have ho := (jet_cont_bound hq (m+2)).1
  have hden (z : ℝ × ℝ) (hz : z ∈ S) : familyJet q m z.1 ≠ 0 := (hp _ hz.1).ne'
  have hi : ContinuousOn (fun z : ℝ × ℝ => weightedG₁ q m z.1 z.2) S := by
    unfold weightedG₁
    exact ((hc.mul (by fun_prop)).sub (by fun_prop)).div (by fun_prop) hden
  have hj : ContinuousOn (fun z : ℝ × ℝ => weightedG₂ q m z.1 z.2) S := by
    unfold weightedG₂ numerator
    exact ((((hd.add (hc.pow 2)).mul (by fun_prop)).sub
      ((continuousOn_const.mul hc).mul (by fun_prop))).add (by fun_prop)).div (by fun_prop) hden
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn hi
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hj
  exact ⟨max A B,fun x hx v hv => ⟨(hA (x,v) ⟨hx,hv⟩).trans (le_max_left _ _),
    (hB (x,v) ⟨hx,hv⟩).trans (le_max_right _ _)⟩⟩

theorem weightedG_derivatives (hq : q ∈ Ioo (0:ℝ) (1/2)) {v : ℝ}
    (hx : 0 ≤ x) (hp : 0 < familyJet q m x) (hv : 0 < familyJet q m (v^2*x)) :
    HasDerivWithinAt (fun z => weightedG q m z v) (weightedG₁ q m x v) (Ici 0) x ∧
    HasDerivWithinAt (fun z => weightedG₁ q m z v) (weightedG₂ q m x v) (Ici 0) x := by
  constructor
  · apply ((ratioG_deriv hq (sq_nonneg v) hx hp hv).const_mul ((v^2)^m)).congr_deriv
    unfold weightedG₁ ratioG logRateG h
    rw [pow_succ (v^2) m]
    field_simp
  have dj (n : ℕ) := ((jet_deriv hq n (mul_nonneg (sq_nonneg v) hx)).comp x
    (h := fun t => v^2*t) ((hasDerivAt_id' x).const_mul (v^2)).hasDerivWithinAt
    (fun _ ht => mul_nonneg (sq_nonneg v) ht)).const_mul ((v^2)^n)
  apply ((((first hq hx hp).mul (dj m)).sub (dj (m+1))).div (jet_deriv hq m hx) hp.ne').congr_deriv
  simp only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply,weightedG₂,numerator]
  rw [show familyJet q (m+1) x = h q m x * familyJet q m x by
    rw [h,div_mul_cancel₀ _ hp.ne'],pow_succ (v^2) (m+1),pow_succ (v^2) m]
  field_simp
  ring

theorem h₂_integral (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x)
    (hp : ∀ z ∈ Icc 0 x, 0 < familyJet q m z) :
    (∫ v, numerator q m x v ∂law q) = h₂ q m x * familyJet q m x := by
  letI := probability hq
  have hx' := hp _ (right_mem_Icc.mpr hx)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp
    ((jet_cont_bound hq m).1.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx'))
  let R := x+δ/2
  have hR : x < R := by unfold R;linarith
  have hp' : ∀ z ∈ Icc 0 R, 0 < familyJet q m z := by
    intro z hz
    rcases le_total z x with h|h
    · exact hp z ⟨hz.1,h⟩
    apply hδ'
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    unfold R at hz
    linarith [hz.2]
  obtain ⟨C,hC⟩ := G_dominated hq hp'
  have hd {z v : ℝ} (hz : z ∈ Icc 0 R) (hv : v ∈ Ioo (0:ℝ) 1) :=
    weightedG_derivatives hq hz.1 (hp' _ hz) (hp' (v^2*z)
      ⟨mul_nonneg (sq_nonneg v) hz.1,
        (mul_le_of_le_one_left hz.1 (pow_le_one₀ hv.1.le hv.2.le)).trans hz.2⟩)
  have hg {z : ℝ} (hz : z ∈ Ico 0 R) :
      h₁ q m z = ∫ v, weightedG₁ q m z v ∂law q := by
    have he := right_expectation (F := weightedG q m) (G := weightedG₁ q m)
      (μ := law q) hz.2 (b := fun _ => C)
    have di : HasDerivWithinAt (h q m) (∫ v, weightedG₁ q m z v ∂law q) (Ici z) z := by
      have hbase : HasDerivWithinAt (fun t => ∫ v, weightedG q m t v ∂law q)
          (∫ v, weightedG₁ q m z v ∂law q) (Ici z) z := by
        refine he (fun y _ => ?_) (integrable_const C) ?_
        · unfold weightedG ratioG
          simpa only [← mul_div_assoc] using
            (jet_int hq m y).div_const (familyJet q m y)
        filter_upwards [law_range hq] with v hv
        intro t ht
        have ht' : t ∈ Icc 0 R := ⟨hz.1.trans ht.1,ht.2⟩
        exact ⟨(hd ht' hv).1.mono (Ici_subset_Ici.mpr hz.1),
          (hC _ ht' _ (Ioo_subset_Icc_self hv)).1⟩
      exact hbase.congr (fun _ ht => h_expectation_ode hq (hz.1.trans ht) m)
        (h_expectation_ode hq hz.1 m)
    exact ((first hq hz.1 (hp' _ (Ico_subset_Icc_self hz))).mono
      (Ici_subset_Ici.mpr hz.1) |>.derivWithin (uniqueDiffOn_Ici z z left_mem_Ici)).symm.trans
      (di.derivWithin (uniqueDiffOn_Ici z z left_mem_Ici))
  have dj : HasDerivWithinAt (h₁ q m) (∫ v, weightedG₂ q m x v ∂law q) (Ici x) x := by
    have di := right_expectation (F := weightedG₁ q m) (G := weightedG₂ q m)
      (μ := law q) hR (b := fun _ => C)
    have hi (t : ℝ) (_ : t ∈ Icc x R) : Integrable (weightedG₁ q m t) (law q) :=
      (((jet_int hq m t).const_mul (h q m t)).sub (jet_int hq (m+1) t)).div_const _
    have dg := di hi (integrable_const C) (by
      filter_upwards [law_range hq] with v hv
      intro t ht
      have ht' : t ∈ Icc 0 R := ⟨hx.trans ht.1,ht.2⟩
      exact ⟨(hd ht' hv).2.mono (Ici_subset_Ici.mpr hx),
        (hC _ ht' _ (Ioo_subset_Icc_self hv)).2⟩)
    apply dg.congr_of_eventuallyEq _ (hg ⟨hx,hR⟩)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)]
      with t ht ht' using hg ⟨hx.trans ht,ht'⟩
  have he := (dj.derivWithin (uniqueDiffOn_Ici x x left_mem_Ici)).symm.trans
    (((second hq hx hx').mono (Ici_subset_Ici.mpr hx)).derivWithin
      (uniqueDiffOn_Ici x x left_mem_Ici))
  simp only [weightedG₂,integral_div] at he
  exact (div_eq_iff hx'.ne').mp he

theorem positive_integrand (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x)
    (hp₀ : 0 < familyJet q m x) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1)
    (hp : 0 < familyJet q m (v^2*x)) (hd : 0 < h₁ q m x)
    (hm : h₁ q m (v^2*x) ≤ h₁ q m x) : 0 < numerator q m x v := by
  have hs := mul_le_mul_of_nonneg_left hm (sq_nonneg (v^2))
  have ht := hs.trans_lt (mul_lt_of_lt_one_left hd
    (pow_lt_one₀ (sq_nonneg v) (pow_lt_one₀ hv.1.le hv.2 (by decide)) (by decide)))
  have he : numerator q m x v = (v^2)^m * familyJet q m (v^2*x) *
      ((h q m x - v^2*h q m (v^2*x))^2 + (h₁ q m x - (v^2)^2*h₁ q m (v^2*x))) := by
    unfold numerator
    have he₁ : h₁ q m (v^2*x) = h q m (v^2*x)^2 -
        familyJet q (m+2) (v^2*x) / familyJet q m (v^2*x) := rfl
    have he₂ : h q m (v^2*x) = familyJet q (m+1) (v^2*x) / familyJet q m (v^2*x) := rfl
    rw [pow_add (v^2) m 2,pow_succ (v^2) m,he₁,he₂]
    field_simp
    ring
  let G' := fun y => ratioG q m (v^2) y * logRateG q m (v^2) y
  have h₀ : 0 < derivWithin G' (Ici 0) x := by
    rw [(G_second hq (sq_nonneg v) hx hp₀ hp).derivWithin (uniqueDiffOn_Ici _ _ hx),
      (logG_second hq (sq_nonneg v) hx hp₀ hp).derivWithin (uniqueDiffOn_Ici _ _ hx)]
    exact mul_pos (div_pos hp hp₀) (add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr ht))
  have hG : numerator q m x v =
      (v^2)^m * familyJet q m x * derivWithin G' (Ici 0) x := by
    rw [he,(G_second hq (sq_nonneg v) hx hp₀ hp).derivWithin (uniqueDiffOn_Ici _ _ hx),
      (logG_first hq (sq_nonneg v) hx hp₀ hp).derivWithin (uniqueDiffOn_Ici _ _ hx),
      (logG_second hq (sq_nonneg v) hx hp₀ hp).derivWithin (uniqueDiffOn_Ici _ _ hx)]
    unfold ratioG logRateG
    field_simp
  rw [hG]
  exact mul_pos (mul_pos (pow_pos (sq_pos_of_pos hv.1) _) hp₀) h₀

private theorem first_positive (hq : q ∈ Ioo (0:ℝ) (1/2)) (hR : 0 ≤ R)
    (hp : ∀ x ∈ Icc 0 R, 0 < familyJet q m x)
    (hbefore : ∀ x ∈ Ioo 0 R, 0 < h₂ q m x) :
    StrictMonoOn (h₁ q m) (Icc 0 R) ∧ 0 < h₁ q m R := by
  have hm : StrictMonoOn (h₁ q m) (Icc 0 R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (h₁_cont hq hp)
    intro t ht
    rw [interior_Icc] at ht
    rw [((second hq ht.1.le (hp _ (Ioo_subset_Icc_self ht))).hasDerivAt (Ici_mem_nhds ht.1)).deriv]
    exact hbefore t ht
  exact ⟨hm,(h₁_zero hq (hp _ (left_mem_Icc.mpr hR))).trans_le
    (hm.monotoneOn (left_mem_Icc.mpr hR) (right_mem_Icc.mpr hR) hR)⟩

theorem h₂_positive (hq : q ∈ Ioo (0:ℝ) (1/2)) (hR : 0 ≤ R)
    (hp : ∀ x ∈ Icc 0 R, 0 < familyJet q m x) : 0 < h₂ q m R := by
  letI := probability hq
  by_contra! hn
  let C := fun t => 2 * (familyJet q (m+1) t)^3 + familyJet q (m+3) t * (familyJet q m t)^2
    - 3 * familyJet q (m+1) t * familyJet q (m+2) t * familyJet q m t
  have hc : Continuous C := by
    have hc₀ := (jet_cont_bound hq m).1
    have hc₁ := (jet_cont_bound hq (m+1)).1
    have hc₂ := (jet_cont_bound hq (m+2)).1
    have hc₃ := (jet_cont_bound hq (m+3)).1
    unfold C
    fun_prop
  have he (x : ℝ) (hx : x ∈ Icc 0 R) : C x ≤ 0 ↔ h₂ q m x ≤ 0 := by
    have hp' := hp x hx
    have hh : C x = h₂ q m x * familyJet q m x ^ 3 := by
      unfold C h₂ h₁ h
      field_simp
      ring
    rw [hh]
    exact ⟨fun h => nonpos_of_mul_nonpos_left h (by positivity),
      fun h => mul_nonpos_of_nonpos_of_nonneg h (by positivity)⟩
  let S := Icc 0 R ∩ {x | C x ≤ 0}
  have hs : S.Nonempty := ⟨R,right_mem_Icc.mpr hR,(he _ (right_mem_Icc.mpr hR)).mpr hn⟩
  have hk : IsCompact S := isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  obtain ⟨a,ha,hm⟩ := hk.exists_isMinOn hs (continuousOn_id' S)
  have hsub : Icc 0 a ⊆ Icc 0 R := Icc_subset_Icc_right ha.1.2
  have hb : ∀ x ∈ Ioo 0 a, 0 < h₂ q m x := by
    intro x hx
    by_contra! h'
    have hm' := hsub (Ioo_subset_Icc_self hx)
    exact hx.2.not_ge (show a ≤ x from hm ⟨hm',(he _ hm').mpr h'⟩)
  obtain ⟨hmono,hpos⟩ := first_positive hq ha.1.1 (fun _ hx => hp _ (hsub hx)) hb
  have ha' := right_mem_Icc.mpr ha.1.1
  have hv : ∀ᵐ v ∂law q, 0 < numerator q m a v := by
    filter_upwards [law_range hq] with v hv
    have hs' : v^2*a ∈ Icc 0 a := ⟨mul_nonneg (sq_nonneg _) ha.1.1,
      mul_le_of_le_one_left ha.1.1 (pow_le_one₀ hv.1.le hv.2.le)⟩
    exact positive_integrand hq ha.1.1 (hp a ha.1) hv (hp _ (hsub hs')) hpos (hmono.monotoneOn hs' ha' hs'.2)
  have hh : 0 < ∫ v, numerator q m a v ∂law q := by
    apply (integral_pos_iff_support_of_nonneg_ae (hv.mono fun _ h => h.le)
      (numerator_int hq _ _)).mpr
    exact (show 0 < (law q) Set.univ by simp).trans_le (measure_mono_ae (hv.mono fun _ h _ => h.ne'))
  rw [h₂_integral hq ha.1.1 (fun _ hx => hp _ (hsub hx))] at hh
  exact hh.not_ge (mul_nonpos_of_nonpos_of_nonneg ((he _ ha.1).mp ha.2) (hp a ha.1).le)

theorem on_first_lobe (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hp : ∀ x ∈ Ico 0 R, 0 < familyJet q m x) :
    (∀ x ∈ Ico 0 R, 0 < h₁ q m x ∧ 0 < h₂ q m x) ∧
    StrictMonoOn (h q m) (Ico 0 R) ∧ StrictConvexOn ℝ (Ico 0 R) (h q m) := by
  have hpos (x : ℝ) (hx : x ∈ Ico 0 R) : 0 < h₁ q m x ∧ 0 < h₂ q m x := by
    have hp' (y : ℝ) (hy : y ∈ Icc 0 x) := hp y ⟨hy.1,hy.2.trans_lt hx.2⟩
    refine ⟨(first_positive hq hx.1 hp' ?_).2,h₂_positive hq hx.1 hp'⟩
    intro y hy
    exact h₂_positive hq hy.1.le (fun _ ht => hp' _ ⟨ht.1,ht.2.trans hy.2.le⟩)
  have hc : ContinuousOn (h q m) (Ico 0 R) :=
    (jet_cont_bound hq _).1.continuousOn.div (jet_cont_bound hq _).1.continuousOn
      (fun _ hx => (hp _ hx).ne')
  have hd (t : ℝ) (ht : t ∈ Ioo 0 R) :
      deriv (h q m) t = h₁ q m t :=
    ((first hq ht.1.le (hp _ ⟨ht.1.le,ht.2⟩)).hasDerivAt (Ici_mem_nhds ht.1)).deriv
  refine ⟨hpos, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ico _ _) hc
    intro t ht
    rw [interior_Ico] at ht
    rw [hd t ht]
    exact (hpos t ⟨ht.1.le,ht.2⟩).1
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ico _ _) hc
  rw [interior_Ico]
  intro t ht u hu htu
  rw [hd t ht,hd u hu]
  have hp' (x : ℝ) (hx : x ∈ Icc 0 u) := hp x ⟨hx.1,hx.2.trans_lt hu.2⟩
  have hmono := (first_positive hq hu.1.le hp' (fun _ hx =>
    (hpos _ ⟨hx.1.le,hx.2.trans hu.2⟩).2)).1
  exact hmono ⟨ht.1.le,htu.le⟩ (right_mem_Icc.mpr hu.1.le) htu


theorem D_strict (hq : q ∈ Ioo (0:ℝ) (1/2)) (hp : ∀ x ∈ Ico 0 R, 0 < D q x) :
    StrictMonoOn (h q 1) (Ico 0 R) ∧ StrictConvexOn ℝ (Ico 0 R) (h q 1) := by
  rw [← jet_one hq] at hp
  exact (on_first_lobe hq hp).2


/-- This is h_F = −(log F)' including the one-sided derivative at zero. -/
theorem h_log (hq : q ∈ Ioo (0:ℝ) (1/2)) (hx : 0 ≤ x) (hp : 0 < familyJet q m x) :
    h q m x = -derivWithin (fun y => log (familyJet q m y)) (Ici 0) x := by
  rw [((jet_deriv hq m hx).log hp.ne').derivWithin (uniqueDiffOn_Ici _ _ hx)]
  unfold h
  ring

theorem h_H (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    h q 0 x = D q x / H q x := by rw [h,jet_one hq];rfl

theorem h_D (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    h q 1 x = (∫ v, v^2 * D q (v^2*x) ∂law q) / D q x := by
  rw [h,show 1+1 = 2 by norm_num]
  have he : familyJet q 2 x = (∫ v, v^2 * D q (v^2*x) ∂law q) := by
    rw [familyJet]
    simp_rw [jet_one hq,pow_one]
  rw [he,jet_one hq]

end Lp.Arc.Fourier.LobeFamily.FirstContact
end
