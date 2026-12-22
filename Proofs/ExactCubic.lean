import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import CubicBounds
import LowJensen

/-! Appendix 1896–1910. Cauchy–Schwarz for the signed sums, then the
truncated L³ and L² comparison and the two conditional averages. -/
noncomputable section
open Real Set
namespace Lp.Low.Cubic
open Overlap (J)
variable {p t u : ℝ}

theorem cs_real {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ s t : ℝ, 2*s*t*b ≤ s^2*a+t^2*c) : b^2 ≤ a*c := by
  rcases ha.eq_or_lt with he|hp
  · subst a
    rw [zero_mul]
    rcases hc.eq_or_lt with hv|hq
    · subst c; linarith only [h b 1]
    apply le_of_mul_le_mul_left _ hq
    have hh := h c b
    linarith only [hh]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h b a]

theorem signed_cs (hp : 2 < p) {a b c : ℝ → ℝ} (ha : Growth a)
    (hb : Growth b) (hc : Growth c) (ha₀ : ∀ x, 0 ≤ a x) (hc₀ : ∀ x, 0 ≤ c x)
    (hsq : ∀ s t x : ℝ, 2*s*t*b x ≤ s^2*a x + t^2*c x) (n : ℕ) :
    signed p n n b 0 ^ 2 ≤ signed p n n a 0 * signed p n n c 0 := by
  apply cs_real (signed_nonneg ha₀ _ _ _ _) (signed_nonneg hc₀ _ _ _ _)
  intro s t
  have hle : (2*s*t) • b ≤ s^2 • a + t^2 • c := fun x => hsq s t x
  have hh := signed_le hp (hb.scale (2*s*t)) ((ha.scale (s^2)).add (hc.scale (t^2))) hle n n 0
  rw [signed_scalar,signed_add hp (ha.scale _) (hc.scale _),signed_scalar,signed_scalar] at hh
  exact hh

theorem v_nonneg (hp : 2 < p) : 0 ≤ v p := by
  have h := signed_nonneg (fun x => sq_nonneg x) p 1 1 0
  rw [signed_11_2 hp] at h
  have hj := Jpos hp
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left h (sq_pos_of_pos hj)) two_pos

theorem cubic_upper (hp : 2 < p) :
    V3 p ≤ √(4*v p*(4*d p+36*(v p)^2)) := by
  have h := signed_cs hp (pow_growth 2 (by decide)) cube_growth (pow_growth 4 (by decide))
    (fun x => sq_nonneg _) (fun x => by positivity)
    (by
      intro s t x
      have hh := sq_nonneg (s*|x|-t*x^2)
      rw [show |x|^3 = |x| * x^2 from (pow_succ' |x| 2).trans (by rw [sq_abs])]
      nlinarith only [hh,congrArg (fun u => s^2*u) (sq_abs x)]) 2
  rw [signed_22_2 hp,signed_22_4 hp] at h
  apply Real.le_sqrt_of_sq_le
  have hj := Jpos hp
  rw [V3,div_pow,div_le_iff₀ (by positivity)]
  change (signed p 2 2 (fun x => |x|^3) 0)^2 ≤ _
  linarith only [h]

def tail (t x : ℝ) := max (|x|-t) 0

theorem tail_growth (ht : 0 ≤ t) (i : ℕ) (hi : i ≤ 4) :
    Growth (fun x => tail t x ^ i) := by
  refine ⟨by unfold tail; fun_prop,1,zero_le_one,fun x => ?_⟩
  have h : tail t x ≤ |x| := max_le (sub_le_self _ ht) (abs_nonneg _)
  have ht' : 0 ≤ tail t x := le_max_right _ _
  rw [Real.norm_of_nonneg (pow_nonneg ht' _),one_mul]
  exact (pow_le_pow_left₀ ht' (h.trans (by linarith)) i).trans
    (pow_le_pow_right₀ (by linarith [abs_nonneg x]) hi)

def rms (p t : ℝ) := √(signed p 1 1 (fun x => tail t x^2) 0)

theorem rms_sq (p t : ℝ) :
    rms p t^2 = signed p 1 1 (fun x => tail t x^2) 0 :=
  Real.sq_sqrt (signed_nonneg (fun _ => sq_nonneg _) _ _ _ _)

open MeasureTheory Filter
open scoped ENNReal

abbrev pairs (p : ℝ) := (radii p).prod (radii p)

def delta (z : ℝ × ℝ) := z.1-z.2

theorem signed_pair (hp : 2 < p) {f : ℝ → ℝ} (hf : Growth f) :
    Integrable (fun z => f (delta z)) (pairs p) ∧
    (∫ z, f (delta z) ∂pairs p) = signed p 1 1 f 0 := by
  letI := prob hp
  obtain ⟨C,_,h⟩ := hf.translate (-1)
  have hi : Integrable (fun z => f (delta z)) (pairs p) := by
    apply (((fourth_int hp).const_mul C).mul_prod (fourth_int hp)).mono'
    · have := hf.cont
      unfold delta
      fun_prop
    filter_upwards with z
    simpa only [delta,neg_one_mul,← sub_eq_add_neg] using h z.1 z.2
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp [signed,move,delta,sub_eq_add_neg]

theorem norm_power (hp : 2 < p) {f : ℝ → ℝ} (k : ℕ) (hk : 0 < k)
    (hf : Growth (fun x => |f x|^k)) :
    eLpNorm (fun z => f (delta z)) (k : ℝ≥0∞) (pairs p) ^ k =
      ENNReal.ofReal (signed p 1 1 (fun x => |f x|^k) 0) := by
  obtain ⟨hi,he⟩ := signed_pair hp hf
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [← he,ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => pow_nonneg (abs_nonneg _) _),
    eLpNorm_eq_lintegral_rpow_enorm (by positivity) (by simp),ENNReal.toReal_natCast,
    ← ENNReal.rpow_mul_natCast,one_div_mul_cancel hk',ENNReal.rpow_one]
  apply lintegral_congr
  intro z
  rw [ENNReal.rpow_natCast,← ofReal_norm_eq_enorm,Real.norm_eq_abs,
    ENNReal.ofReal_pow (abs_nonneg _) _]

theorem l2_pair (hp : 2 < p) {f : ℝ → ℝ} (hf : Growth (fun x => f x^2)) {w : ℝ}
    (hw : w^2 = signed p 1 1 (fun x => f x^2) 0) :
    eLpNorm (fun z => f (delta z)) 2 (pairs p) = ENNReal.ofReal |w| := by
  have h := norm_power hp (f := f) 2 (by decide) (by simpa only [sq_abs] using hf)
  simp only [sq_abs,Nat.cast_ofNat] at h
  apply ENNReal.rpow_left_injective (by norm_num : ((2:ℕ):ℝ) ≠ 0)
  simp only [ENNReal.rpow_natCast]
  rw [h,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,hw]

theorem l2_tail (hp : 2 < p) (ht : 0 ≤ t) :
    eLpNorm (fun z => tail t (delta z)) 2 (pairs p) = ENNReal.ofReal (rms p t) := by
  rw [l2_pair hp (tail_growth ht 2 (by decide)) (rms_sq p t),
    abs_of_nonneg (show 0 ≤ rms p t from Real.sqrt_nonneg _)]

theorem L3_ge_L2 (hp : 2 < p) (ht : 0 ≤ t) :
    rms p t ^ 3 ≤ signed p 1 1 (fun x => tail t x ^ 3) 0 := by
  letI := prob hp
  have htail (x : ℝ) : 0 ≤ tail t x := le_max_right _ _
  have he := norm_power hp (f := tail t) 3 (by decide)
    (by simpa only [abs_of_nonneg (htail _)] using tail_growth ht 3 (by decide))
  simp only [abs_of_nonneg (htail _),Nat.cast_ofNat] at he
  have hf : Continuous (fun z => tail t (delta z)) := by unfold tail delta; fun_prop
  have h := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2:ℝ≥0∞) ≤ 3)
    (hf.aestronglyMeasurable (μ := pairs p))
  have hr : 0 ≤ rms p t := Real.sqrt_nonneg _
  have h₃ := pow_le_pow_left₀ (zero_le _) h 3
  rw [l2_tail hp ht,he,← ENNReal.ofReal_pow hr] at h₃
  exact (ENNReal.ofReal_le_ofReal_iff (signed_nonneg (fun x => pow_nonneg (htail x) _) p 1 1 0)).mp h₃

theorem L2_triangle (hp : 2 < p) (ht : 0 ≤ t)
    (he : u^2 = 2*v p * J p^2) : max (u-t) 0 ≤ rms p t := by
  letI := prob hp
  have hf : Continuous (fun z => tail t (delta z)) := by unfold tail delta; fun_prop
  have hr : 0 ≤ rms p t := Real.sqrt_nonneg _
  have h : eLpNorm (fun z => delta z) 2 (pairs p) ≤
      eLpNorm ((fun z => tail t (delta z)) + (fun _ => t)) 2 (pairs p) := by
    apply eLpNorm_mono_ae
    filter_upwards with z
    rw [Real.norm_eq_abs,Pi.add_apply,Real.norm_eq_abs]
    exact (sub_le_iff_le_add.mp (le_max_left _ _ : |delta z|-t ≤ tail t (delta z))).trans
      (le_abs_self _)
  have hi := h.trans (eLpNorm_add_le hf.aestronglyMeasurable
    aestronglyMeasurable_const (by norm_num))
  have hu : u^2 = signed p 1 1 (fun x => x^2) 0 := by rw [signed_11_2 hp, he]
  rw [l2_pair hp (f := fun x => x) (pow_growth 2 (by decide)) hu,l2_tail hp ht,
    eLpNorm_const _ (by norm_num) (by intro hn; have hu' : pairs p univ = 1 := measure_univ; simp [hn] at hu'),
    measure_univ,ENNReal.one_rpow,mul_one,← ofReal_norm_eq_enorm,
    Real.norm_eq_abs,abs_of_nonneg ht,← ENNReal.ofReal_add hr ht] at hi
  have hu' := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hr ht)).mp hi
  exact max_le (sub_le_iff_le_add.mpr ((le_abs_self _).trans hu')) hr

theorem avg_truncated {x : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    avg x t = t^3+3*t*x^2+(max (x-t) 0)^3 := by
  rcases le_total x t with h|h
  · rw [avg_comm,avg_high hx h,max_eq_right (sub_nonpos.mpr h)]
    ring
  rw [avg_high ht h,max_eq_left (sub_nonneg.mpr h)]
  ring

theorem symmetric_shift (hp : 2 < p) (ht : 0 ≤ t) :
    signed p 1 1 cube t = t^3 + 3*t*(2*v p * J p^2) +
      signed p 1 1 (fun x => tail t x^3) 0 := by
  let F := fun x => cube (t+x)
  have hf : Growth F := shift_growth cube_growth t
  have h₂ := (pow_growth 2 (by decide)).scale (3*t)
  have h₃ := tail_growth ht 3 (by decide)
  have he : F + (fun x => F (-x)) = (2:ℝ) •
      ((fun _ => t^3) + (3*t) • (fun x : ℝ => x^2) + (fun x => tail t x^3)) := by
    ext x
    have hh := avg_truncated (abs_nonneg x) ht
    rw [sq_abs,show avg |x| t = avg t x by simpa [abs_of_nonneg ht] using (avg_abs x t).trans (avg_comm x t),avg] at hh
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,F,cube,tail,← sub_eq_add_neg]
    linarith only [hh]
  have h := congrArg (fun g => signed p 1 1 g 0) he
  dsimp only at h
  rw [signed_add hp hf hf.flip,signed_flip hp hf,Pi.add_apply,neg_zero,
    show signed p 1 1 F 0 = signed p 1 1 cube t from signed_shift p cube t,
    signed_scalar,signed_add hp ((const_growth _).add h₂) h₃,
    signed_add hp (const_growth _) h₂,signed_scalar,signed_const hp] at h
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,signed_11_2 hp] at h
  linarith only [h]

theorem truncated_shift (hp : 2 < p) (hu : 0 ≤ u) (he : u^2 = 2*v p*J p^2) (x : ℝ) :
    avg u x ≤ signed p 1 1 cube x := by
  have hsym : signed p 1 1 cube |x| = signed p 1 1 cube x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    have hf : Growth cube := cube_growth
    have heven : (fun t => cube (-t)) = cube := by ext t; simp [cube]
    have hh := signed_flip hp hf 1 1
    rw [heven] at hh
    simpa using (congrFun hh x).symm
  rw [← hsym,symmetric_shift hp (abs_nonneg _),← he]
  have h : avg u x = avg u |x| := by
    simpa [abs_of_nonneg hu] using (avg_abs u x).symm
  rw [h,avg_truncated hu (abs_nonneg _)]
  exact add_le_add le_rfl ((pow_le_pow_left₀ (le_max_right _ _)
    (L2_triangle hp (abs_nonneg _) he) 3).trans (L3_ge_L2 hp (abs_nonneg _)))

theorem rms_lower (hp : 2 < p) (hu : 0 ≤ u) (he : u^2 = 2*v p) :
    4*u^3 ≤ V3 p := by
  have hj := Jpos hp
  let t := u*J p
  have ht : 0 ≤ t := mul_nonneg hu hj.le
  have ht' : t^2 = 2*v p * J p^2 := by
    rw [show t^2 = u^2*J p^2 by unfold t;ring]
    rw [he]
  let F := fun x => cube (t+x)
  have hf : Growth F := shift_growth cube_growth t
  have hle : F + (fun x => F (-x)) ≤ (2:ℝ) • signed p 1 1 cube := by
    intro x
    have hh := truncated_shift hp ht ht' x
    rw [avg] at hh
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,F,cube,← sub_eq_add_neg]
    exact (div_le_iff₀' two_pos).mp hh
  have h := signed_le hp (hf.add hf.flip) ((signed_growth hp (show Growth cube from cube_growth) 1 1).scale 2) hle 1 1 0
  have hs : signed p 1 1 (signed p 1 1 cube) = signed p 2 2 cube := by
    change move p 1 (move p (-1) (signed p 1 1 cube)) = _
    rw [move_neg hp (show Growth cube from cube_growth),move_pos]
  rw [signed_add hp hf hf.flip,signed_flip hp hf,Pi.add_apply,neg_zero,
    show signed p 1 1 F 0 = signed p 1 1 cube t from signed_shift p cube t,signed_scalar,Pi.smul_apply,smul_eq_mul,hs] at h
  have hh := truncated_shift hp ht ht' t
  rw [avg_high ht le_rfl] at hh
  rw [V3,le_div_iff₀ (by positivity)]
  change _ ≤ signed p 2 2 cube 0
  unfold t at hh h
  linarith only [hh,h]
theorem root_lower (hp : 2 < p) : 4 * (√(2*v p))^3 ≤ V3 p :=
  rms_lower hp (Real.sqrt_nonneg _) (Real.sq_sqrt (mul_nonneg two_pos.le (v_nonneg hp)))

theorem root_bounds (hp : 2 < p) : √2 * (4*v p)^((3:ℝ)/2) ≤ V3 p ∧
    V3 p ≤ √(4*v p*(4*d p+36*(v p)^2)) := by
  have hv := v_nonneg hp
  have he : (4*v p)^((3:ℝ)/2) = (√(4*v p))^3 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num
  refine ⟨?_,cubic_upper hp⟩
  rw [he,show 4*v p = 2*(2*v p) by ring,Real.sqrt_mul (by positivity),mul_pow]
  have hs : √2 * √2^3 = 4 := by
    rw [show √2 * √2^3 = (√2^2)^2 by ring,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [← mul_assoc,hs]
  exact root_lower hp


theorem lower_eval (hp : 2 < p) {a : ℝ} (ha : 0 < a) (he : a^2 ≤ 2*v p) :
    4*a^3 ≤ V3 p :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le
    (Real.le_sqrt_of_sq_le he) 3) (by norm_num : (0:ℝ) ≤ 4)).trans (root_lower hp)

theorem upper_eval (hp : 2 < p) {s : ℝ} (hs : 0 < s) :
    2*s*V3 p ≤ 4*v p*s^2 + 4*d p + 36*(v p)^2 := by
  let A := 4*v p
  let C := 4*d p+36*(v p)^2
  have ha : 0 ≤ A := mul_nonneg (by norm_num) (v_nonneg hp)
  have hc : 0 ≤ C := by
    have hh := signed_nonneg (fun x : ℝ => show 0 ≤ x^4 by positivity) p 2 2 0
    rw [signed_22_4 hp] at hh
    exact nonneg_of_mul_nonneg_left hh (pow_pos (Jpos hp) _)
  have h : V3 p ≤ √A*√C := by rw [← Real.sqrt_mul ha]; exact (root_bounds hp).2
  have he := sq_nonneg (s * √A - √C)
  have hh : 2*s*V3 p ≤ A*s^2 + C := by
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*s),he,
      Real.sq_sqrt hc,congrArg (fun u => s^2*u) (Real.sq_sqrt ha)]
  unfold A C at hh
  linarith only [hh]

end Lp.Low.Cubic
end
#print axioms Lp.Low.Cubic.root_bounds
