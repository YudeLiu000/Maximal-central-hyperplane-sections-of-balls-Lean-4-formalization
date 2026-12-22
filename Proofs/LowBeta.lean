import LowGrowth

/-! Polynomial moments on the simplices used to estimate the tails. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Low

def coeff (i h : ℕ) : ℝ := (i.factorial:ℝ) * h.factorial / (i+h+1).factorial
def triCoeff (i j h : ℕ) := coeff j h * coeff i (j+h+1)
def tetCoeff (i j k h : ℕ) := coeff k h * triCoeff i j (k+h+1)

theorem beta (i h : ℕ) (t : ℝ) :
    (∫ x in (0:ℝ)..t, x^i*(t-x)^h) = coeff i h * t^(i+h+1) := by
  induction i generalizing h with
  | zero =>
    simp only [pow_zero,one_mul,Nat.zero_add]
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^h),sub_self,sub_zero,
      integral_pow]
    unfold coeff
    simp only [Nat.zero_add,Nat.factorial_zero,Nat.factorial_succ,Nat.cast_one,one_mul,
      Nat.cast_mul,Nat.cast_add,zero_pow (Nat.succ_ne_zero _),sub_zero]
    have hf : (h.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos h).ne'
    field_simp
  | succ i ih =>
    let F := fun x : ℝ => x^(i+1)*(t-x)^(h+1)
    let f := fun x : ℝ => ((i:ℝ)+1) * (x^i*(t-x)^(h+1))
    let g := fun x : ℝ => ((h:ℝ)+1) * (x^(i+1)*(t-x)^h)
    have hd (x : ℝ) : HasDerivAt F (f x - g x) x := by
      convert (((hasDerivAt_id' x).pow (i+1)).mul
        (((hasDerivAt_id' x).const_sub t).pow (h+1))) using 1
      simp only [f,g,Pi.pow_apply,Nat.cast_succ,Nat.add_sub_cancel]
      ring
    have hf : Continuous f := by unfold f; fun_prop
    have hg : Continuous g := by unfold g; fun_prop
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun x _ => hd x) ((hf.sub hg).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)] at he
    unfold f g F at he
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,ih] at he
    simp only [sub_self,zero_pow (Nat.succ_ne_zero _),mul_zero,zero_mul,sub_zero] at he
    have heq : i+1+h = i+(h+1) := by omega
    rw [heq]
    apply mul_left_cancel₀ (show (h:ℝ)+1 ≠ 0 by positivity)
    rw [← sub_eq_zero.mp he]
    unfold coeff
    rw [Nat.factorial_succ h,Nat.factorial_succ i,heq]
    push_cast
    ring

def slab (t : ℝ) : Measure ℝ := volume.restrict (Icc 0 t)

theorem slab_pos (t : ℝ) : ∀ᵐ x ∂slab t, 0 ≤ x := by
  unfold slab
  exact (ae_restrict_mem measurableSet_Icc).mono fun _ h => h.1

theorem slab_int {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) : Integrable g (slab t) :=
  hg.integrableOn_Icc

theorem slab_shrink {t u : ℝ} (hu : u ≤ t) {g : ℝ → ℝ}
    (hz : ∀ x, u ≤ x → g x = 0) :
    (∫ x, g x ∂slab t) = ∫ x, g x ∂slab u := by
  unfold slab
  rw [← integral_indicator (s := Icc 0 t) measurableSet_Icc,
    ← integral_indicator (s := Icc 0 u) measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  rcases le_total u x with h|h
  · simp [Set.indicator,hz x h]
  simp [Set.indicator,h,h.trans hu]

theorem slab_beta {t u : ℝ} (hu : u ≤ t) (i h : ℕ) (hh : h ≠ 0) :
    (∫ x, x^i * cut h (u-x) ∂slab t) = coeff i h * cut (i+h+1) u := by
  rw [slab_shrink hu (fun x hx => by rw [cut,max_eq_right (by linarith),zero_pow hh,mul_zero])]
  rcases le_total 0 u with h₀|h₀
  · unfold slab
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h₀,
      show cut (i+h+1) u = u^(i+h+1) by rw [cut,max_eq_left h₀],← beta,intervalIntegral.integral_of_le h₀,
      intervalIntegral.integral_of_le h₀]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp [cut,max_eq_left (sub_nonneg.mpr hx.2)]
  have he : (∫ x, x^i * cut h (u-x) ∂slab u) = ∫ _x, (0:ℝ) ∂slab u := by
    apply integral_congr_ae
    filter_upwards [slab_pos u] with x hx
    rw [cut,max_eq_right (by linarith),zero_pow hh,mul_zero]
  rw [he,cut,max_eq_right h₀,zero_pow (Nat.succ_ne_zero _),mul_zero,integral_zero]

theorem tri_beta {t u : ℝ} (hu : u ≤ t) (i j h : ℕ) (hh : h ≠ 0) :
    (∫ x, ∫ y, x^i*y^j*cut h (u-x-y) ∂slab t ∂slab t) =
      triCoeff i j h * cut (i+(j+h+1)+1) u := by
  rw [triCoeff,mul_assoc,← slab_beta hu i _ (Nat.succ_ne_zero _),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [slab_pos t] with x hx
  simp_rw [mul_assoc]
  rw [integral_const_mul,slab_beta (show u-x ≤ t by linarith) j h hh]
  ring

theorem tet_beta {t u : ℝ} (hu : u ≤ t) (i j k h : ℕ) (hh : h ≠ 0) :
    (∫ x, ∫ y, ∫ z, x^i*y^j*z^k*cut h (u-x-y-z) ∂slab t ∂slab t ∂slab t) =
      tetCoeff i j k h * cut (i+(j+(k+h+1)+1)+1) u := by
  rw [tetCoeff,mul_assoc,← tri_beta hu i j _ (Nat.succ_ne_zero _),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [slab_pos t] with x hx
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [slab_pos t] with y hy
  simp_rw [mul_assoc]
  rw [integral_const_mul,integral_const_mul,
    slab_beta (show u-x-y ≤ t by linarith) k h hh]
  ring

def plane (t : ℝ) : Measure (ℝ × ℝ) := (slab t).prod (slab t)
def cube (t : ℝ) : Measure (ℝ × ℝ × ℝ) := (slab t).prod (plane t)

instance (t : ℝ) : IsFiniteMeasure (slab t) := by
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp (slab_int continuous_const _)

instance (t : ℝ) : IsFiniteMeasure (plane t) := by unfold plane; infer_instance

theorem plane_pos (t : ℝ) : ∀ᵐ x ∂plane t, 0 ≤ x.1 ∧ 0 ≤ x.2 :=
  by
  unfold plane slab
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with x hx
  exact ⟨hx.1.1,hx.2.1⟩

theorem plane_int {g : ℝ × ℝ → ℝ} (hg : Continuous g) (t : ℝ) : Integrable g (plane t) := by
  unfold plane slab
  rw [Measure.prod_restrict]
  exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem cube_int {g : ℝ × ℝ × ℝ → ℝ} (hg : Continuous g) (t : ℝ) : Integrable g (cube t) := by
  unfold cube plane slab
  rw [Measure.prod_restrict,Measure.prod_restrict]
  exact hg.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

theorem cube_pos (t : ℝ) : ∀ᵐ x ∂cube t, 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2 := by
  unfold cube plane slab
  rw [Measure.prod_restrict,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod
    (measurableSet_Icc.prod measurableSet_Icc))] with x hx
  exact ⟨hx.1.1,hx.2.1.1,hx.2.2.1⟩

end Lp.Low
end
