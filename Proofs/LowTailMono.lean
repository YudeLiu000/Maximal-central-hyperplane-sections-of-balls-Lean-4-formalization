import ExponentialRadii
import LowThree

/-! The monotonicity in q=1/p of the three-dimensional relative tail.
Work under the same independent unit exponentials at every parameter.
Compare E₁ by the increasing ratio of the two weights. -/
noncomputable section
open Set MeasureTheory Filter Real
namespace Lp.Low
open Overlap (J)
variable {p q x y : ℝ} {f : ℝ → ℝ}

def residual (p x : ℝ) := move p (-1) (move p (-1) (cut 2)) x

theorem residual_int (hp : 2 < p) : Integrable (residual p) (radii p) := by
  simpa [residual,signed] using tail_int hp 2 2 (by decide) 1

def tilt (p x : ℝ) := (x^(1/p))^2

def payoff (p x s t : ℝ) := cut 2 (1-(s/x)^(1/p)-(t/x)^(1/p))

def conditional (p x : ℝ) := ∫ s, ∫ t, payoff p x s t ∂exponential ∂exponential

theorem payoff_norm (p : ℝ) (hx : 0 < x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ‖payoff p x s t‖ ≤ 1 := by
  rw [payoff,cut,Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_one₀ (le_max_right _ _)
  exact max_le (by linarith [Real.rpow_nonneg (div_pos hs hx).le (1/p),
    Real.rpow_nonneg (div_pos ht hx).le (1/p)]) zero_le_one

theorem conditional_mono (hp : 2 < p) (hq : 2 < q) (h : q ≤ p)
    (hx : 0 < x) (hxy : x ≤ y) : conditional p x ≤ conditional q y := by
  have hy := hx.trans_le hxy
  have hm (p x : ℝ) : Measurable (Function.uncurry (payoff p x)) := by
    unfold Function.uncurry payoff cut
    fun_prop
  have hi (p : ℝ) {x : ℝ} (hx : 0 < x) {s : ℝ} (hs : 0 < s) :
      Integrable (payoff p x s) exponential := by
    refine (integrable_const (1:ℝ)).mono' ?_ (exponential_pos.mono fun t ht =>
      payoff_norm p hx hs ht)
    apply Measurable.aestronglyMeasurable
    unfold payoff cut
    fun_prop
  have hI (p : ℝ) {x : ℝ} (hx : 0 < x) :
      Integrable (fun s => ∫ t, payoff p x s t ∂exponential) exponential := by
    have hF : Integrable (Function.uncurry (payoff p x)) (exponential.prod exponential) := by
      refine (integrable_const (1:ℝ)).mono' (hm p x).aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae exponential_pos,
        Measure.quasiMeasurePreserving_snd.ae exponential_pos] with z hz hz'
      exact payoff_norm p hx hz hz'
    exact hF.integral_prod_left
  refine integral_mono_ae (hI p hx) (hI q hy) ?_
  filter_upwards [exponential_pos] with s hs
  refine integral_mono_ae (hi p hx hs) (hi q hy hs) ?_
  filter_upwards [exponential_pos] with t ht
  unfold payoff cut
  apply pow_le_pow_left₀ (le_max_right _ _)
  apply max_le _ (le_max_right _ _)
  by_cases hst : 1-(s/x)^(1/p)-(t/x)^(1/p) ≤ 0
  · exact hst.trans (le_max_right _ _)
  have hp' : 0 < p := by linarith
  have hq' : 0 < q := by linarith
  have hm' {a : ℝ} (ha : 0 < a) (hb : (a/x)^(1/p) ≤ 1) :
      (a/y)^(1/q) ≤ (a/x)^(1/p) := by
    have hax : a/x ≤ 1 := by
      by_contra! hh
      exact (Real.one_lt_rpow hh (by positivity : 0 < 1/p)).not_ge hb
    refine (Real.rpow_le_rpow (by positivity : 0 ≤ a/y)
      (div_le_div_of_nonneg_left ha.le hx hxy) (by positivity : 0 ≤ 1/q)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hax (one_div_le_one_div_of_le hq' h)
  have h₁ := hm' hs (by linarith [Real.rpow_nonneg (div_pos ht hx).le (1/p)])
  have h₂ := hm' ht (by linarith [Real.rpow_nonneg (div_pos hs hx).le (1/p)])
  exact le_max_of_le_left (by linarith)

theorem residual_exponential (hp : 2 < p) (hx : 0 < x) :
    residual p (x^(1/p)) = tilt p x * conditional p x := by
  have hX : 0 < x^(1/p) := by positivity
  rw [residual,move,exponential_radii hp,conditional,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [exponential_pos] with s hs
  rw [move,exponential_radii hp,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [exponential_pos] with t ht
  rw [payoff,cut,tilt,cut,← mul_pow,mul_max_of_nonneg _ _ hX.le,mul_zero,
    Real.div_rpow hs.le hx.le,Real.div_rpow ht.le hx.le]
  congr 2
  field_simp
  ring

theorem tilt_ratio (p q : ℝ) (hx : 0 < x) :
    tilt q x / tilt p x = x^(2*(1/q-1/p)) := by
  rw [tilt,tilt,← div_pow,← Real.rpow_sub hx,← Real.rpow_two,← Real.rpow_mul hx.le,mul_comm]

theorem tilt_ratio_strict (hq : 2 < q) (h : q < p) :
    StrictMonoOn (fun x => tilt q x / tilt p x) (Ioi (0:ℝ)) := by
  intro x hx y hy hxy
  dsimp only
  rw [tilt_ratio p q hx,tilt_ratio p q hy]
  exact Real.rpow_lt_rpow (le_of_lt hx) hxy
    (mul_pos two_pos (sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) h)))

theorem tilt_ratio_mono (_hp : 2 < p) (hq : 2 < q) (h : q ≤ p) :
    MonotoneOn (fun x => tilt q x / tilt p x) (Ioi (0:ℝ)) := by
  rcases h.eq_or_lt with he|hlt
  · subst p
    intro x hx y hy _
    dsimp only
    rw [tilt_ratio q q hx,tilt_ratio q q hy]
    simp
  exact (tilt_ratio_strict hq hlt).monotoneOn

theorem likelihood_order (hp : 2 < p) (hq : 2 < q) (h : q ≤ p)
    (hx : 0 < x) (hy : 0 < y) :
    tilt p x * conditional p x * tilt q y + tilt p y * conditional p y * tilt q x ≤
      tilt q x * conditional q x * tilt p y + tilt q y * conditional q y * tilt p x := by
  have hx' : 0 < tilt p x := by unfold tilt; positivity
  have hy' : 0 < tilt p y := by unfold tilt; positivity
  have hl : 0 ≤ (conditional p y - conditional p x) *
      (tilt q y * tilt p x - tilt q x * tilt p y) := by
    rcases le_total x y with he|he
    · exact mul_nonneg (sub_nonneg.mpr (conditional_mono hp hp le_rfl hx he))
        (sub_nonneg.mpr ((div_le_div_iff₀ hx' hy').mp (tilt_ratio_mono hp hq h hx hy he)))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (conditional_mono hp hp le_rfl hy he))
      (sub_nonpos.mpr ((div_le_div_iff₀ hy' hx').mp (tilt_ratio_mono hp hq h hy hx he)))
  have hxq : 0 < tilt q x := by unfold tilt; positivity
  have hyq : 0 < tilt q y := by unfold tilt; positivity
  linarith only [hl,mul_le_mul_of_nonneg_left (conditional_mono hp hq h hx le_rfl)
    (mul_pos hxq hy').le,mul_le_mul_of_nonneg_left (conditional_mono hp hq h hy le_rfl)
    (mul_pos hyq hx').le]

theorem compare_integrals {A B C D : ℝ → ℝ} {μ : Measure ℝ}
    (ha : Integrable A μ) (hb : Integrable B μ) (hc : Integrable C μ) (hd : Integrable D μ)
    (he : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, A x*D y + A y*D x ≤ C x*B y + C y*B x) :
    (∫ x, A x ∂μ) * (∫ y, D y ∂μ) ≤ (∫ x, C x ∂μ) * (∫ y, B y ∂μ) := by
  have hinner : ∀ᵐ x ∂μ, A x*(∫ y, D y ∂μ) + (∫ y, A y ∂μ)*D x ≤
      C x*(∫ y, B y ∂μ) + (∫ y, C y ∂μ)*B x := by
    filter_upwards [he] with x hx
    have hh := integral_mono_ae ((hd.const_mul (A x)).add (ha.mul_const (D x)))
      ((hb.const_mul (C x)).add (hc.mul_const (B x))) hx
    simp only [Pi.add_apply] at hh
    rw [integral_add (hd.const_mul _) (ha.mul_const _),
      integral_add (hb.const_mul _) (hc.mul_const _)] at hh
    simpa only [integral_const_mul,integral_mul_const] using hh
  have hh := integral_mono_ae ((ha.mul_const _).add (hd.const_mul _))
    ((hc.mul_const _).add (hb.const_mul _)) hinner
  simp only [Pi.add_apply] at hh
  rw [integral_add (ha.mul_const _) (hd.const_mul _),
    integral_add (hc.mul_const _) (hb.const_mul _)] at hh
  simp only [integral_const_mul,integral_mul_const] at hh
  linarith

theorem tail_ratio (hp : 2 < p) :
    L p 3 1 / m p 2 = (∫ x, residual p x ∂radii p) / (∫ x, x^2 ∂radii p) := by
  rw [L_one p 2,moment hp 2,div_div,mul_comm (J p^2)]
  simp [signed,residual]

theorem exp_comp (hp : 2 < p) (hf : Integrable f (radii p)) :
    Integrable (fun e => f (e^(1/p))) exponential := by
  rw [← exp_power_map hp] at hf
  exact (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mp hf

theorem weighted_mean (hp : 2 < p) :
    L p 3 1 / m p 2 = ∫ x, tilt p x / (∫ z, tilt p z ∂exponential) *
      conditional p x ∂exponential := by
  rw [tail_ratio hp,exponential_radii hp,exponential_radii hp,← integral_div]
  apply integral_congr_ae
  filter_upwards [exponential_pos] with x hx
  rw [residual_exponential hp hx,div_mul_eq_mul_div]
  rfl

theorem weighted_int (hp : 2 < p) :
    Integrable (fun x => tilt p x * conditional p x) exponential := by
  apply (exp_comp hp (residual_int hp)).congr
  filter_upwards [exponential_pos] with x hx
  exact residual_exponential hp hx

theorem L3_mono : AntitoneOn (fun p => L p 3 1 / m p 2) (Ioi (2:ℝ)) := by
  intro q hq p hp h
  change 2 < p at hp
  change 2 < q at hq
  change L p 3 1 / m p 2 ≤ L q 3 1 / m q 2
  have hi {r : ℝ} (hr : 2 < r) : 0 < ∫ x, tilt r x ∂exponential := by
    unfold tilt
    rw [← exponential_radii hr (fun x => x^2),moment hr]
    exact mul_pos (m_pos hr _) (pow_pos (Jpos hr) _)
  rw [weighted_mean hp,weighted_mean hq]
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div,integral_div,div_le_div_iff₀ (hi hp) (hi hq)]
  apply compare_integrals (weighted_int hp) (exp_comp hp (power_int hp 2))
    (weighted_int hq) (exp_comp hq (power_int hq 2))
  filter_upwards [exponential_pos] with x hx
  filter_upwards [exponential_pos] with y hy
  exact likelihood_order hp hq h hx hy

end Lp.Low
end
#print axioms Lp.Low.L3_mono
