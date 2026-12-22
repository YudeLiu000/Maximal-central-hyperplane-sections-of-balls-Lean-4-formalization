import ExponentialRadii
import OffsetBoxes

/-! Appendix, 1832–1839. Start from the half-line indicator and
expand a translated interval as the difference of two translates.
The index j in rayPower j means j+1 convolution factors. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Low.AllDim
open Layers
variable {p w : ℝ} {f : ℝ → ℝ}

def ray (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

theorem ray_indicator : ray = (Ici (0:ℝ)).indicator (fun _ => (1:ℝ)) := by
  ext x
  simp [ray,Set.indicator]

def rayPower : ℕ → ℝ → ℝ
  | 0 => ray
  | j+1 => fun x => ∫ y : ℝ, ray (x-y) * rayPower j y

theorem ray_integrand {j : ℕ}
    (hh : ∀ y : ℝ, rayPower j y = if 0 ≤ y then y^j / j.factorial else 0) (x : ℝ) :
    (fun y : ℝ => ray (x-y) * rayPower j y) =
      (Icc 0 x).indicator (fun y => y^j / (j.factorial:ℝ)) := by
  funext y
  simp [ray,hh,Set.indicator,Set.mem_Icc,sub_nonneg]
  split_ifs <;> simp_all

theorem ray_power_value (j : ℕ) (x : ℝ) :
    rayPower j x = if 0 ≤ x then x^j / j.factorial else 0 := by
  induction j generalizing x with
  | zero => simp [rayPower,ray]
  | succ j ih =>
    simp only [rayPower]
    rw [ray_integrand ih x,integral_indicator measurableSet_Icc]
    split
    next hx =>
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx,
        intervalIntegral.integral_div,integral_pow,zero_pow (by omega),sub_zero,
        Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    next hx =>
      rw [Icc_eq_empty_of_lt (lt_of_not_ge hx)]
      simp

theorem ray_convolution (j : ℕ) (hj : 1 ≤ j) :
    rayPower j = (1/(j.factorial:ℝ)) • cut j := by
  ext x
  rw [ray_power_value,Pi.smul_apply,smul_eq_mul,cut]
  split
  next hx => rw [max_eq_left hx]; ring
  next hx => rw [max_eq_right (le_of_not_ge hx),zero_pow (by omega),mul_zero]

theorem ray_power_int (j : ℕ) (x : ℝ) :
    Integrable (fun y : ℝ => ray (x-y) * rayPower j y) := by
  rw [ray_integrand (ray_power_value j)]
  exact (Continuous.integrableOn_Icc (by fun_prop :
    Continuous (fun y : ℝ => y^j / (j.factorial:ℝ)))).integrable_indicator measurableSet_Icc

theorem translated_interval (hw : 0 ≤ w) (x : ℝ) :
    (Ico (0:ℝ) (2*w)).indicator (fun _ => (1:ℝ)) (x+w) = ray (x+w)-ray (x-w) := by
  simp only [ray,Set.indicator,mem_Ico]
  split_ifs <;> norm_num <;> grind

theorem translated_closed (hw : 0 ≤ w) :
    ∀ᵐ x : ℝ, (Icc (0:ℝ) (2*w)).indicator (fun _ => (1:ℝ)) (x+w) =
      ray (x+w)-ray (x-w) := by
  have hn : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ w := by simp [ae_iff,measure_singleton]
  filter_upwards [hn] with x hx
  rw [← translated_interval hw]
  have hne : x+w ≠ 2*w := by intro he; apply hx; linarith
  simp only [Set.indicator,mem_Icc,mem_Ico,le_iff_lt_or_eq,hne,or_false]

theorem ray_box (hw : 0 ≤ w) (j : ℕ) (x : ℝ) :
    Width.box w (rayPower j) x = rayPower (j+1) (x+w) - rayPower (j+1) (x-w) := by
  have he : (fun y : ℝ => ray (x+w-y) * rayPower j y - ray (x-w-y) * rayPower j y) =ᵐ[volume]
      (Icc (x-w) (x+w)).indicator (rayPower j) := by
    have hae := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae
      (translated_closed hw)
    filter_upwards [hae] with y hy
    change (Icc (0:ℝ) (2*w)).indicator (fun _ => (1:ℝ)) (x-y+w) =
      ray (x-y+w)-ray (x-y-w) at hy
    rw [← sub_mul,show x+w-y = (x-y)+w by ring,show x-w-y = (x-y)-w by ring,← hy]
    have hh : x-y+w ∈ Icc (0:ℝ) (2*w) ↔ y ∈ Icc (x-w) (x+w) := by
      simp only [mem_Icc]; constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
    simp [Set.indicator,hh]
  rw [rayPower,← integral_sub (ray_power_int j _) (ray_power_int j _),
    integral_congr_ae he,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    Width.box,intervalIntegral.integral_of_le (by linarith)]

theorem ray_meas : Measurable ray :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem ray_bound (z : ℝ) : ‖ray z‖ ≤ 1 := by
  unfold ray; split <;> simp

theorem ray_int (hp : 2 < p) (x a : ℝ) :
    Integrable (fun r => ray (x+a*r)) (radii p) := by
  letI := prob hp
  have hm := ray_meas.comp (by fun_prop : Measurable (fun r => x+a*r))
  exact (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun _ => ray_bound _)

/-- A single random box, with the possible endpoint discrepancy removed
by the Lebesgue density of the radius. -/
theorem first_box (hp : 2 < p) (x : ℝ) :
    Layers.f p 1 x = Layers.c p * step p ray x := by
  rw [box_mixture hp,step,Pi.sub_apply,move,move,
    ← integral_sub (ray_int hp _ _) (ray_int hp _ _)]
  congr 1
  rw [radii_eq hp,radii_eq hp]
  apply integral_congr_ae
  have hn : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ |x| := by simp [ae_iff,measure_singleton]
  filter_upwards [ae_restrict_of_ae hn,ae_restrict_mem (μ := volume)
    (measurableSet_Ioi (a := (0:ℝ)))] with r hne hr
  have hr₀ : 0 < r := hr
  have hh : -r ≠ x := by intro h; rw [← h,abs_neg,abs_of_pos hr₀] at hne; exact hne rfl
  have he : |x| < r ↔ x+r ∈ Ico (0:ℝ) (2*r) := by
    rw [abs_lt,mem_Ico]
    constructor
    · rintro ⟨ha,hb⟩; constructor <;> linarith
    rintro ⟨ha,hb⟩
    exact ⟨lt_of_le_of_ne (by linarith) hh,by linarith⟩
  have hiff : |x| ≤ r ↔ |x| < r := ⟨fun h => lt_of_le_of_ne h (Ne.symm hne),le_of_lt⟩
  simp only [one_mul,neg_one_mul,← sub_eq_add_neg,← translated_interval hr₀.le,
    Set.indicator,mem_Ici,hiff,he]

def BoxFubini (p : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x w a : ℝ, 0 ≤ w → Integrable (Function.uncurry (fun y r => f (y+a*r)))
    ((volume.restrict (Ioc (x-w) (x+w))).prod (radii p))

theorem ray_fubini (hp : 2 < p) : BoxFubini p ray := by
  intro x w a _
  letI := prob hp
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc (x-w) (x+w)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hm := ray_meas.comp (show Measurable (fun z : ℝ × ℝ => z.1+a*z.2) by fun_prop)
  exact (hi.integrable.mul_prod (integrable_const (1:ℝ) (μ := radii p))).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun z => by
      simpa only [one_mul] using (ray_bound (z.1+a*z.2)))

theorem box_step (hp : 2 < p) (hf : BoxFubini p f) (hw : 0 ≤ w) :
    Width.box w (step p f) = step p (Width.box w f) := by
  letI := prob hp
  funext x
  have he (a : ℝ) : (∫ y in Ioc (x-w) (x+w), move p a f y) =
      move p a (Width.box w f) x := by
    unfold move
    rw [integral_integral_swap (hf x w a hw)]
    apply integral_congr_ae
    filter_upwards with r
    rw [← intervalIntegral.integral_of_le (by linarith : x-w ≤ x+w),
      intervalIntegral.integral_comp_add_right,Width.box,
      show x-w+a*r=x+a*r-w by ring,show x+w+a*r=x+a*r+w by ring]
  have h₁ : IntegrableOn (move p 1 f) (Ioc (x-w) (x+w)) := (hf x w 1 hw).integral_prod_left
  have h₂ : IntegrableOn (move p (-1) f) (Ioc (x-w) (x+w)) := (hf x w (-1) hw).integral_prod_left
  change (∫ y in x-w..x+w, move p 1 f y - move p (-1) f y) = _
  rw [intervalIntegral.integral_of_le (by linarith : x-w ≤ x+w),
    integral_sub h₁.integrable h₂.integrable,he,he]
  rfl

end Lp.Low.AllDim
end

#print axioms Lp.Low.AllDim.ray_convolution
#print axioms Lp.Low.AllDim.ray_box
#print axioms Lp.Low.AllDim.first_box
#print axioms Lp.Low.AllDim.box_step
