import ChordRate

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}


/-! The arguments apply both to the profile and to its negative derivative,
where the dilation is weighted by an extra square. -/

namespace LobeFamily

variable {F H W : ℝ → ℝ} {R C D T s : ℝ}

structure Law (q R : ℝ) (F H W : ℝ → ℝ) : Prop where
  fc : Continuous F
  hc : ContinuousOn H (Icc 0 R)
  fp : ∀ x ∈ Icc 0 R, 0 < F x
  hp : ∀ x ∈ Icc 0 R, 0 < H x
  wp : ∀ u ∈ Ioo (0:ℝ) 1, 0 < W u
  fd : ∀ x ∈ Ioo (0:ℝ) R, HasDerivAt F (-(H x * F x)) x
  hi : ∀ x, Integrable (fun v => W v * (F (v^2*x) / F x)) (mix (1/q))
  eq : ∀ x, H x = intensity q * ∫ v, W v * (F (v^2*x) / F x) ∂mix (1/q)

private theorem stable (hx : x ∈ Icc 0 R) (hu : u ∈ Icc (0:ℝ) 1) :
    u*x ∈ Icc (0:ℝ) R :=
  ⟨mul_nonneg hu.1 hx.1, (mul_le_of_le_one_left hx.1 hu.2).trans hx.2⟩

theorem Law.log_int (h : Law q R F H W) (hx : x ∈ Icc 0 R) (hs : s ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun u => H (u*x)) volume s 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hs.2]
  exact h.hc.comp (continuous_id'.mul continuous_const).continuousOn
    fun _ hu => stable hx ⟨hs.1.trans hu.1,hu.2⟩

theorem Law.log_identity (h : Law q R F H W) (hx : x ∈ Icc 0 R)
    (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ u in s..1, x * H (u*x)) = log (F (s*x) / F x) := by
  rcases hx.1.eq_or_lt with he|he
  · have hf := (h.fp x hx).ne'
    subst x
    simp [div_self hf]
  have hmem (u : ℝ) (hu : u ∈ Icc s 1) : u*x ∈ Icc (0:ℝ) R :=
    stable hx ⟨hs.1.trans hu.1,hu.2⟩
  have hc : ContinuousOn (fun u => -log (F (u*x))) (Icc s 1) :=
    ((h.fc.comp (continuous_id'.mul continuous_const)).continuousOn.log
      fun u hu => (h.fp _ (hmem u hu)).ne').neg
  have hd (u : ℝ) (hu : u ∈ Ioo s 1) : HasDerivAt (fun u => -log (F (u*x)))
      (x * H (u*x)) u := by
    have hz : u*x ∈ Ioo (0:ℝ) R := ⟨mul_pos (hs.1.trans_lt hu.1) he,
      (mul_lt_of_lt_one_left he hu.2).trans_le hx.2⟩
    have h₁ := (h.fd _ hz).comp u ((hasDerivAt_id' u).mul_const x)
    have h₂ : (F ∘ (fun t => t*x)) u ≠ 0 := (h.fp _ (Ioo_subset_Icc_self hz)).ne'
    apply (h₁.log h₂).neg.congr_deriv
    have h₃ := (h.fp _ (Ioo_subset_Icc_self hz)).ne'
    simp only [Function.comp_apply]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 hc hd
    ((h.log_int hx hs).const_mul x), one_mul,
    Real.log_div (h.fp _ (stable hx hs)).ne' (h.fp _ hx).ne']
  ring

private def Deficit (H : ℝ → ℝ) (R C D : ℝ) : Prop :=
  ∀ ⦃x y z a b T : ℝ⦄, x ∈ Icc 0 R → y ∈ Icc 0 R → z ∈ Icc 0 R →
    0 ≤ a → 0 ≤ b → a+b = 1 → z ≤ a*x + b*y → x ≤ T → y ≤ T →
      H z ≤ a * H x + b * H y + D * exp (2*C*T)

private theorem weighted_sq (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (x y : ℝ) :
    (a*x+b*y)^2 ≤ a*x^2+b*y^2 := by
  have h : (a*x+b*y)^2 + a*b*(x-y)^2 = (a+b)*(a*x^2+b*y^2) := by ring
  rw [hab, one_mul] at h
  exact le_of_le_of_eq (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))) h

private theorem scaled_deficit (_hq : q ∈ Ioo (0 : ℝ) (1/2))
    (hl : Law q R F H W) (hD : 0 ≤ D) (hd : Deficit H R C D)
    (hx : x ∈ Icc 0 R) (hy : y ∈ Icc 0 R) (hz : z ∈ Icc 0 R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (hz' : z ≤ a*x + b*y)
    (h₁ : x ≤ T) (h₂ : y ≤ T) (hu : u ∈ Icc (0:ℝ) 1) :
    z * H (u*z) ≤ a * (x * H (u*x)) + b * (y * H (u*y))
      + T * D * exp (2*C*(u*T)) := by
  let m := a*x+b*y
  have hm : m ≤ T := by
    calc
      m ≤ a*T + b*T := add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
        (mul_le_mul_of_nonneg_left h₂ hb)
      _ = T := by rw [← add_mul, hab, one_mul]
  have hT := hx.1.trans h₁
  have hnn := (hl.hp _ (stable hz hu)).le
  apply le_trans (mul_le_mul_of_nonneg_right hz' hnn)
  rcases (hz.1.trans hz').eq_or_lt with he | hp
  · rw [← he, zero_mul]
    have hnx := (hl.hp _ (stable hx hu)).le
    have hny := (hl.hp _ (stable hy hu)).le
    have hx₀ := hx.1
    have hy₀ := hy.1
    positivity
  have hp' : 0 < m := hp
  have hav := div_nonneg (mul_nonneg ha hx.1) hp'.le
  have hbv := div_nonneg (mul_nonneg hb hy.1) hp'.le
  have hsv : a*x/m + b*y/m = 1 := by rw [← add_div]; exact div_self hp'.ne'
  have hzv : u*z ≤ a*x/m * (u*x) + b*y/m * (u*y) := by
    calc
      _ ≤ u*m := mul_le_mul_of_nonneg_left hz' hu.1
      _ ≤ u * ((a*x^2+b*y^2)/m) := by
        apply mul_le_mul_of_nonneg_left _ hu.1
        rw [le_div_iff₀ hp', ← sq]
        exact weighted_sq ha hb hab x y
      _ = _ := by ring
  have hh := hd (stable hx hu) (stable hy hu) (stable hz hu) hav hbv hsv hzv
    (mul_le_mul_of_nonneg_left h₁ hu.1) (mul_le_mul_of_nonneg_left h₂ hu.1)
  refine (mul_le_mul_of_nonneg_left hh hp'.le).trans ?_
  rw [mul_add, mul_add, ← mul_assoc m (a*x/m), ← mul_assoc m (b*y/m),
    mul_div_cancel₀ _ hp'.ne', mul_div_cancel₀ _ hp'.ne']
  linarith only [mul_le_mul_of_nonneg_right hm
    (mul_nonneg hD (Real.exp_pos (2*C*(u*T))).le)]

private theorem integrate_error (hC : 0 < C) (hD : 0 ≤ D) (T s : ℝ) :
    (∫ u in s..1, T * D * exp (2*C*(u*T))) ≤ D / (2*C) * exp (2*C*T) := by
  have hd (u : ℝ) (_ : u ∈ uIcc s 1) :
      HasDerivAt (fun u => D / (2*C) * exp (2*C*(u*T))) (T * D * exp (2*C*(u*T))) u := by
    convert ((((hasDerivAt_id' u).mul_const T).const_mul (2*C)).exp.const_mul
      (D / (2*C))) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun u => T * D * exp (2*C*(u*T)))).intervalIntegrable _ _),
    one_mul]
  exact sub_le_self _ (by positivity)

private theorem integrated_deficit (hq : q ∈ Ioo (0 : ℝ) (1/2))
    (hl : Law q R F H W) (hC : 0 < C) (hD : 0 ≤ D) (hd : Deficit H R C D)
    (hx : x ∈ Icc 0 R) (hy : y ∈ Icc 0 R) (hz : z ∈ Icc 0 R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (hz' : z ≤ a*x + b*y)
    (h₁ : x ≤ T) (h₂ : y ≤ T) (hs : s ∈ Icc (0:ℝ) 1) :
    log (F (s*z) / F z) ≤
      a * log (F (s*x) / F x) + b * log (F (s*y) / F y) +
      D / (2*C) * exp (2*C*T) := by
  have hi₁ := ((hl.log_int (hx) hs).const_mul x).const_mul a
  have hi₂ := ((hl.log_int (hy) hs).const_mul y).const_mul b
  have hi₃ : IntervalIntegrable (fun u => T * D * exp (2*C*(u*T))) volume s 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi₀ := (hl.log_int (hz) hs).const_mul z
  have h := intervalIntegral.integral_mono_on hs.2 hi₀ ((hi₁.add hi₂).add hi₃)
    (fun u hu => scaled_deficit hq hl hD hd hx hy hz ha hb hab hz' h₁ h₂
      (show u ∈ Icc (0:ℝ) 1 from ⟨hs.1.trans hu.1,hu.2⟩))
  rw [intervalIntegral.integral_add (hi₁.add hi₂) hi₃, intervalIntegral.integral_add hi₁ hi₂,
    intervalIntegral.integral_const_mul a, intervalIntegral.integral_const_mul b,
    hl.log_identity (hx) hs, hl.log_identity (hy) hs,
    hl.log_identity (hz) hs] at h
  exact h.trans (add_le_add le_rfl (integrate_error hC hD T s))

private theorem exp_deficit {X Y Z E : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (h : log Z ≤ a * log X + b * log Y + E) :
    Z ≤ a * X + b * Y + E * Z := by
  have ht (v : ℝ) (hv : 0 < v) : log v - log Z ≤ v / Z - 1 := by
    rw [← Real.log_div hv.ne' hZ.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hv hZ)
  have hh : 1 ≤ a * (X/Z) + b * (Y/Z) + E := by
    linarith only [mul_le_mul_of_nonneg_left (ht X hX) ha,
      mul_le_mul_of_nonneg_left (ht Y hY) hb, h, hab,
      congrArg (fun v => v * log Z) hab]
  field_simp at hh
  linarith

private theorem improve (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hl : Law q R F H W)
    (hC : 0 < C) (hbound : ∀ z ∈ Icc 0 R, H z ≤ C)
    (hD : 0 ≤ D) (hd : Deficit H R C D) : Deficit H R C (D / 2) := by
  intro x y z a b T hx hy hz ha hb hab hz' h₁ h₂
  let E := D / (2*C) * exp (2*C*T)
  let G := fun w v => W v * (F (v^2*w) / F w)
  have hi (w : ℝ) : Integrable (G w) (mix (1/q)) :=
    hl.hi w
  have hh : (∫ v, G z v ∂mix (1/q)) ≤
      ∫ v, a * G x v + b * G y v + E * G z v ∂mix (1/q) := by
    refine integral_mono_ae (hi z) ((((hi x).const_mul a).add
      ((hi y).const_mul b)).add ((hi z).const_mul E)) ?_
    filter_upwards [mix_range (q_domain hq)] with v hv
    have hs : v^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,pow_le_one₀ hv.1.le hv.2.le⟩
    have hp (w : ℝ) (hw : w ∈ Icc 0 R) : 0 < F (v^2*w) / F w :=
      div_pos (hl.fp _ (stable hw hs)) (hl.fp _ hw)
    have hh := mul_le_mul_of_nonneg_left (exp_deficit (hp x hx) (hp y hy) (hp z hz) ha hb hab
      (integrated_deficit hq hl hC hD hd hx hy hz ha hb hab hz' h₁ h₂ hs)) (hl.wp v hv).le
    unfold G
    linarith only [hh]
  have hs := integral_add (((hi x).const_mul a).add ((hi y).const_mul b)) ((hi z).const_mul E)
  simp only [Pi.add_apply] at hs
  rw [hs, integral_add ((hi x).const_mul a) ((hi y).const_mul b), integral_const_mul,
    integral_const_mul, integral_const_mul] at hh
  have he : H z ≤ a * H x + b * H y + E * H z := by
    have hh' := mul_le_mul_of_nonneg_left hh (intensity_pos hq).le
    rw [hl.eq z, hl.eq x, hl.eq y]
    unfold G at hh'
    linarith only [hh']
  apply he.trans
  apply add_le_add le_rfl
  have hE : 0 ≤ E := by unfold E; positivity
  refine (mul_le_mul_of_nonneg_left (hbound z hz) hE).trans_eq ?_
  unfold E
  field_simp

private theorem no_deficit (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hR₀ : 0 ≤ R)
    (hl : Law q R F H W) : Deficit H R 1 0 := by
  obtain ⟨w,hw,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR₀)
    hl.hc
  let C := H w + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos ((hl.hp _ (hw)).le) one_pos
  have hb (z : ℝ) (hz : z ∈ Icc 0 R) : H z ≤ C :=
    (hmax hz).trans (le_add_of_nonneg_right zero_le_one)
  have h (n : ℕ) : Deficit H R C (C * (1/2)^n) := by
    induction n with
    | zero =>
      intro x y z a b T hx hy hz ha hb' _ _ h₁ _
      have hT := hx.1.trans h₁
      have hu := Real.one_le_exp_iff.mpr (show 0 ≤ 2*C*T by positivity)
      rw [pow_zero, mul_one]
      exact (hb z hz).trans ((le_mul_of_one_le_right hC.le hu).trans
        (le_add_of_nonneg_left (add_nonneg
          (mul_nonneg ha ((hl.hp _ (hx)).le))
          (mul_nonneg hb' ((hl.hp _ (hy)).le)))))
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ← div_eq_mul_one_div]
      exact improve hq hl hC hb (by positivity) ih
  intro x y z a b T hx hy hz ha hb' hab hz' h₁ h₂
  rw [zero_mul, add_zero]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  have lim := tendsto_const_nhds (x := a * H x + b * H y)
    |>.add ((ht.const_mul C).mul_const (exp (2*C*T)))
  simp only [mul_zero, zero_mul, add_zero] at lim
  exact ge_of_tendsto lim (Eventually.of_forall fun n =>
    h n hx hy hz ha hb' hab hz' h₁ h₂)


theorem Law.mono (hl : Law q R F H W) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    MonotoneOn H (Icc 0 R) := by
  intro x hx y hy hxy
  have h := no_deficit hq (hy.1.trans hy.2) hl hy hy hx zero_le_one (le_refl (0:ℝ))
    (by norm_num) (by simpa using hxy) hy.2 hy.2
  simpa using h

theorem Law.ratio_mono (hl : Law q R F H W) (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hs : s ∈ Ioo (0:ℝ) 1) :
    StrictMonoOn (fun x => log (F (s*x) / F x)) (Icc 0 R) := by
  have hs' := Ioo_subset_Icc_self hs
  have hc : ContinuousOn (fun x => F (s*x)/F x) (Icc 0 R) :=
    (hl.fc.comp (continuous_const.mul continuous_id')).continuousOn.div hl.fc.continuousOn
      (fun _ hx => (hl.fp _ hx).ne')
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hc.log fun x hx => (div_pos (hl.fp _ (stable hx hs')) (hl.fp _ hx)).ne')
  intro x hx
  rw [interior_Icc] at hx
  have hx' := Ioo_subset_Icc_self hx
  have hu : s*x ∈ Ioo (0:ℝ) R :=
    ⟨mul_pos hs.1 hx.1,(mul_lt_of_lt_one_left hx.1 hs.2).trans hx.2⟩
  have hu' := Ioo_subset_Icc_self hu
  have h₁ := hl.fp _ hx'
  have h₂ := hl.fp _ hu'
  have hd : HasDerivAt (fun x => log (F (s*x) / F x)) (H x - s*H (s*x)) x := by
    apply ((((hl.fd _ hu).comp x ((hasDerivAt_id' x).const_mul s)).fun_div
      (hl.fd _ hx) h₁.ne').log (div_pos h₂ h₁).ne').congr_deriv
    simp only [Function.comp_apply]
    field_simp
    ring
  rw [hd.deriv]
  exact sub_pos.mpr ((mul_lt_of_lt_one_left (hl.hp _ hu') hs.2).trans_le
    (hl.mono hq hu' hx' (mul_le_of_le_one_left hx.1.le hs.2.le)))

theorem Law.ratio_strict (hl : Law q R F H W) (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hs : s ∈ Ioo (0:ℝ) 1) :
    StrictConvexOn ℝ (Icc 0 R) (fun x => F (s*x) / F x) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hr := hx.1.trans hx.2
  have hz : a*x+b*y ∈ Icc 0 R := (convex_Icc (0:ℝ) R) hx hy ha.le hb.le hab
  have hs' := Ioo_subset_Icc_self hs
  have hh := integrated_deficit hq hl one_pos (le_refl (0:ℝ)) (no_deficit hq hr hl)
    hx hy hz ha.le hb.le hab le_rfl hx.2 hy.2 hs'
  simp only [zero_div,zero_mul,add_zero] at hh
  have he := show log (F (s*x)/F x) ≠ log (F (s*y)/F y) from
    fun he => hxy ((hl.ratio_mono hq hs).injOn hx hy he)
  have hh' := (strictConvexOn_exp.2 (mem_univ _) (mem_univ _) he ha hb hab)
  simp only [smul_eq_mul] at hh' ⊢
  have h := (Real.exp_le_exp.mpr hh).trans_lt hh'
  rw [Real.exp_log (div_pos (hl.fp _ (stable hz hs')) (hl.fp _ hz)),
    Real.exp_log (div_pos (hl.fp _ (stable hx hs')) (hl.fp _ hx)),
    Real.exp_log (div_pos (hl.fp _ (stable hy hs')) (hl.fp _ hy))] at h
  exact h

theorem Law.strict (hl : Law q R F H W) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictConvexOn ℝ (Icc 0 R) H := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [smul_eq_mul]
  let G := fun t u => W u * (F (u^2*t)/F t)
  have hi (t : ℝ) : Integrable (G t) (mix (1/q)) := hl.hi t
  have hi' : Integrable (fun u => a*G x u + b*G y u) (mix (1/q)) :=
    ((hi x).const_mul a).add ((hi y).const_mul b)
  have hp (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : 0 < a*G x u + b*G y u - G (a*x+b*y) u := by
    have hs : u^2 ∈ Ioo (0:ℝ) 1 :=
      ⟨sq_pos_of_pos hu.1,pow_lt_one₀ hu.1.le hu.2 (by decide)⟩
    have hh := (hl.ratio_strict hq hs).2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at hh
    unfold G
    linarith only [mul_lt_mul_of_pos_left hh (hl.wp u hu)]
  have hj : Integrable (fun u => a*G x u + b*G y u - G (a*x+b*y) u) (mix (1/q)) :=
    hi'.sub (hi _)
  have hn : 0 ≤ᵐ[mix (1/q)] (fun u => a*G x u + b*G y u - G (a*x+b*y) u) :=
    (mix_range (q_domain hq)).mono (fun _ hu => (hp _ hu).le)
  have h : 0 < ∫ u, a*G x u + b*G y u - G (a*x+b*y) u ∂mix (1/q) := by
    apply (integral_pos_iff_support_of_nonneg_ae hn hj).mpr
    exact (mix_mass (q_domain hq)).trans_le (measure_mono fun u hu => (hp u hu).ne')
  rw [integral_sub hi' (hi _),integral_add ((hi x).const_mul a) ((hi y).const_mul b),
    integral_const_mul,integral_const_mul] at h
  rw [hl.eq (a*x+b*y),hl.eq x,hl.eq y]
  unfold G at h
  linarith only [mul_pos (intensity_pos hq) h]

theorem Law.strictMono (hl : Law q R F H W) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    StrictMonoOn H (Icc 0 R) := by
  intro x hx y hy hxy
  let z := (1/2:ℝ) • x + (1/2:ℝ) • y
  have hz : z ∈ Icc 0 R := (convex_Icc (0:ℝ) R) hx hy (by norm_num) (by norm_num)
    (by norm_num)
  have he : x ≤ z := by simp only [z,smul_eq_mul]; linarith
  have hh := hl.mono hq hx hz he
  have ht : H z < (1/2:ℝ) • H x + (1/2:ℝ) • H y :=
    (hl.strict hq).2 hx hy hxy.ne (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at ht
  linarith only [hh,ht]

end LobeFamily

end Lp.Arc.Fourier
end

#print axioms Lp.Arc.Fourier.LobeFamily.Law.strict

