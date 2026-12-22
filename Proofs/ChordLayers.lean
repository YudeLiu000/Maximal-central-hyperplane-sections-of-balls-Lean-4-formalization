import ChordLens

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers

variable {q x y z u v t a b : ℝ}


/-! Layer representation of the majorant. -/

def lensKernel (q y u t : ℝ) :=
  (Iio (√(invLobe q (y*u)))).indicator (fun _ => exp (-u)) t

theorem lensKernel_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (y : ℝ) :
    Integrable (Function.uncurry (lensKernel q y))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (0:ℝ) (rho q)))) := by
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo (0:ℝ) (rho q)) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have he : Function.uncurry (lensKernel q y) =
      {p : ℝ × ℝ | p.2 < √(invLobe q (y*p.1))}.indicator (fun p => exp (-p.1)*1) := by
    ext p
    simp [Function.uncurry,lensKernel,Set.indicator]
  rw [he]
  have hc := invLobe_cont hq
  exact ((integrableOn_exp_neg_Ioi 0).integrable.mul_prod hi.integrable).indicator
    (measurableSet_lt (by fun_prop) (by fun_prop))

theorem layer_at_u (hq : q ∈ Ioo (0:ℝ) (1/2)) (y u : ℝ) :
    (∫ t in Ioo (0:ℝ) (rho q), lensKernel q y u t) =
      exp (-u) * √(invLobe q (y*u)) := by
  have hh := invLobe_range hq (y*u)
  have hb : √(invLobe q (y*u)) ≤ rho q :=
    (sqrt_le_sqrt hh.2.le).trans_eq (sqrt_sq (first_zero hq).1.le)
  have he : Iio (√(invLobe q (y*u))) ∩ Ioo (0:ℝ) (rho q) =
      Ioo 0 (√(invLobe q (y*u))) := by
    ext t
    simp only [mem_inter_iff,mem_Iio,mem_Ioo]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_le hb⟩⟩
  unfold lensKernel
  rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    he,setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioo,sub_zero,
    ENNReal.toReal_ofReal (sqrt_nonneg _),mul_comm]

theorem layer_condition (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y)
    (ht : t ∈ Ioo (0:ℝ) (rho q)) (hu : 0 < u) :
    t < √(invLobe q (y*u)) ↔ -log (chi q t)/y < u := by
  have ht' : t^2 ∈ Icc (0:ℝ) (rho q ^ 2) := ⟨sq_nonneg _,pow_le_pow_left₀ ht.1.le ht.2.le _⟩
  have hc := (first_zero hq).2.2 t ht
  rw [lt_sqrt ht.1.le,← (profile_strictAnti hq).lt_iff_gt (invLobe_spec hq (y*u)).1 ht',
    (invLobe_spec hq _).2,profile,sqrt_sq ht.1.le,max_eq_right (mul_pos hy hu).le,
    ← Real.lt_log_iff_exp_lt hc,div_lt_iff₀ hy,neg_lt, mul_comm u]

theorem layer_at_t (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y)
    (ht : t ∈ Ioo (0:ℝ) (rho q)) :
    (∫ u in Ioi (0:ℝ), lensKernel q y u t) = chi q t ^ (1/y) := by
  have hc := (first_zero hq).2.2 t ht
  have ht' := (standard_density hq.1).strict ht.1
  have ha : 0 ≤ -log (chi q t)/y := div_nonneg (neg_nonneg.mpr
    (Real.log_nonpos hc.le ((le_abs_self _).trans ht'.le))) hy.le
  have he : (∫ u in Ioi (0:ℝ), lensKernel q y u t) =
      ∫ u in Ioi (0:ℝ), (Ioi (-log (chi q t)/y)).indicator (fun x => exp (-x)) u := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp only [lensKernel,Set.indicator,mem_Iio,mem_Ioi,layer_condition hq hy ht
      (show 0 < u from hu)]
  rw [he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi ha),integral_exp_neg_Ioi,Real.rpow_def_of_pos hc]
  congr 1
  ring

theorem comparison_layer (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) :
    √2 * comparison q (rho q) y = ∫ u in Ioi (0:ℝ), exp (-u)*lens q y u := by
  have he := integral_integral_swap (f := lensKernel q y) (lensKernel_int hq y)
  have ht : (∫ t in Ioo (0:ℝ) (rho q), ∫ u in Ioi (0:ℝ), lensKernel q y u t) =
      ∫ t in Ioo (0:ℝ) (rho q), chi q t ^ (1/y) :=
    setIntegral_congr_fun measurableSet_Ioo fun _ => layer_at_t hq hy
  rw [ht] at he
  rw [comparison,integral_Ioc_eq_integral_Ioo,← he,← mul_assoc,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [layer_at_u hq,lens,sqrt_div (invLobe_range hq _).1,sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have h₁ := sqrt_pos.mpr hy
  have h₂ := sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
  field_simp

/-! Positive supporting integral at a fixed interpolation point. -/

def kernelJ (q v r : ℝ) := ∫ s in Ioi (0:ℝ), exp (-s) / lens q v (r+s)
def tailJ (q v r : ℝ) := phiLobe q (v*r) * kernelJ q v r
def minorKernel (q v y r : ℝ) := exp (-r) * tailJ q v r * phiLobe q (y*r)
def minor (q v y : ℝ) := ∫ r in Ioi (0:ℝ), minorKernel q v y r

variable {r : ℝ}

theorem kernelJ_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) (hr : 0 < r) :
    IntegrableOn (fun s => exp (-s) / lens q v (r+s)) (Ioi 0) := by
  have hc := lens_cont hq v
  apply ((integrableOn_exp_neg_Ioi 0).integrable.div_const (lens q v r)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  have hup := add_pos hr hs'
  rw [Real.norm_of_nonneg (div_pos (exp_pos _) (lens_pos hq hv hup)).le]
  apply div_le_div_of_nonneg_left (exp_pos _).le (lens_pos hq hv hr)
  exact (lens_mono hq hv hr hup (lt_add_of_pos_right _ hs')).le

theorem integral_pos_Ioi {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hf : ∀ t : ℝ, 0 < t → 0 < f t) : 0 < ∫ t in Ioi (0:ℝ), f t := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hf t ht).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn hi]
  exact (isOpen_Ioi.measure_pos volume (show (Ioi (0:ℝ)).Nonempty from nonempty_Ioi)).trans_le
    (measure_mono fun t ht => ⟨(hf t ht).ne',ht⟩)

theorem kernelJ_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) (hr : 0 < r) :
    0 < kernelJ q v r := by
  exact integral_pos_Ioi (kernelJ_int hq hv hr) fun s hs =>
    div_pos (exp_pos _) (lens_pos hq hv (add_pos hr hs))

theorem kernelJ_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) (hr : 0 < r) :
    kernelJ q v r ≤ 1 / lens q v r := by
  have h := setIntegral_mono_on (kernelJ_int hq hv hr)
    ((integrableOn_exp_neg_Ioi 0).integrable.div_const (lens q v r)) measurableSet_Ioi
    (fun s hs => div_le_div_of_nonneg_left (exp_pos _).le (lens_pos hq hv hr)
      (lens_mono hq hv hr (add_pos hr hs) (lt_add_of_pos_right r hs)).le)
  rwa [integral_div,integral_exp_neg_Ioi_zero] at h

theorem kernelJ_anti (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) :
    AntitoneOn (kernelJ q v) (Ioi 0) := by
  intro r hr t ht h
  apply setIntegral_mono_on (kernelJ_int hq hv ht) (kernelJ_int hq hv hr) measurableSet_Ioi
  intro s hs
  apply div_le_div_of_nonneg_left (exp_pos _).le (lens_pos hq hv (add_pos hr hs))
  change 0 < r at hr
  change 0 < t at ht
  change 0 < s at hs
  exact (lens_mono hq hv).monotoneOn (mem_Ioi.mpr (add_pos hr hs)) (mem_Ioi.mpr (add_pos ht hs)) (add_le_add_right h _)

theorem tailJ_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) (hr : 0 < r) :
    0 < tailJ q v r := mul_pos (phiLobe_pos hq _) (kernelJ_pos hq hv hr)

theorem tailJ_anti (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) :
    StrictAntiOn (tailJ q v) (Ioi 0) := by
  intro r hr t ht h
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
    (phiLobe_anti hq (mul_pos hv hr).le (mul_pos hv ht).le (mul_lt_mul_of_pos_left h hv))
    (kernelJ_anti hq hv hr ht h.le) (phiLobe_pos hq _).le (kernelJ_pos hq hv hr)

theorem tailJ_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) (hr : 0 < r) :
    tailJ q v r ≤ r^(-(1/2:ℝ)) := by
  have h := phiLobe_pos hq (v*r)
  rw [tailJ,Real.rpow_neg hr.le,← Real.sqrt_eq_rpow,← one_div]
  apply le_trans (mul_le_mul_of_nonneg_left (kernelJ_bound hq hv hr) h.le)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (lens_pos hq hv hr) (sqrt_pos.mpr hr),
    one_mul,mul_comm]
  exact lens_lower hq hv hr

theorem tailJ_meas (hq : q ∈ Ioo (0:ℝ) (1/2)) (v : ℝ) : Measurable (tailJ q v) := by
  have hc := lens_cont hq v
  have hp := phiLobe_cont hq
  have hm : Measurable (Function.uncurry (fun r s : ℝ => exp (-s) / lens q v (r+s))) :=
    by unfold Function.uncurry; fun_prop
  have hk : Measurable (kernelJ q v) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))).measurable
  unfold tailJ
  fun_prop

theorem minorKernel_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (hv : 0 < v) (y : ℝ) :
    IntegrableOn (minorKernel q v y) (Ioi 0) := by
  have ht := tailJ_meas hq v
  have hc := phiLobe_cont hq
  have hm : Measurable (minorKernel q v y) := by unfold minorKernel; fun_prop
  apply ((Mixing.gamma_int (by norm_num : (0:ℝ) < 1/2)).integrable.mul_const 2).mono'
    hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have h := tailJ_pos hq hv (show 0 < r from hr)
  rw [minorKernel,Real.norm_of_nonneg (mul_pos (mul_pos (exp_pos _) h) (phiLobe_pos hq _)).le]
  dsimp only [Mixing.gammaWeight]
  rw [show (1:ℝ)/2-1 = -(1/2) by norm_num]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (tailJ_bound hq hv hr) (exp_pos _).le)
    (phiLobe_bound hq _) (phiLobe_pos hq _).le
      (mul_nonneg (exp_pos _).le (Real.rpow_nonneg (le_of_lt hr) _))

theorem kernelJ_shift (q v r : ℝ) :
    (∫ u in Ioi r, exp (-u) / lens q v u) = exp (-r)*kernelJ q v r := by
  let f := fun x : ℝ => r+x
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt f 1 (Ioi 0) x :=
    fun x _ => ((hasDerivAt_id' x).const_add r).hasDerivWithinAt
  have hi : InjOn f (Ioi (0:ℝ)) := fun _ _ _ _ he => add_left_cancel he
  have he : f '' Ioi (0:ℝ) = Ioi r := by
    apply Subset.antisymm
    · rintro t ⟨x,hx,rfl⟩
      exact mem_Ioi.mpr (lt_add_of_pos_right r (show 0 < x from hx))
    exact fun z hz => ⟨z-r,mem_Ioi.mpr (sub_pos.mpr (show r < z from hz)),by dsimp [f]; ring⟩
  have h := integral_image_eq_integral_abs_deriv_smul (f' := fun _ => 1)
    measurableSet_Ioi hd hi (fun u => exp (-u)/lens q v u)
  rw [he] at h
  rw [h,kernelJ,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  simp only [f,abs_one,one_smul,neg_add,exp_add,mul_div_assoc]

end Lp.Arc.Fourier
end

