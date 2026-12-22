import MaximalSections
import CurvModel
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.FinCases

/-! ### The area element of the symmetric parametrization of the plane -/
open Set Real MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Lp.Curv

def radius (t : ℝ) := √(1 + t^2/2)
theorem radius_pos (t : ℝ) : 0 < radius t := by unfold radius; positivity
theorem radius_sq (t : ℝ) : radius t ^ 2 = 1 + t^2/2 := Real.sq_sqrt (by positivity)

def U (p t : ℝ) (a : ℝ × ℝ) := B p t a + |a.2|^p
def level (p t : ℝ) := {a : ℝ × ℝ | U p t a ≤ 1}

theorem U_abs (p t : ℝ) (a : ℝ × ℝ) : U p |t| a = U p t a := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · unfold U B
    rw [abs_of_nonpos ht, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg, add_comm (|a.1 - t * (a.2/2)| ^ p)]

theorem arc_plane (t : ℝ) (y : E 3) :
    y ∈ plane (arc 3 (t^2)) ↔ y 0 + y 1 + |t| * y 2 = 0 := by
  change ⟪arc 3 (t^2), y⟫ = 0 ↔ _
  have h : 0 < √(2+t^2) := by positivity
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  norm_num [arc, RCLike.inner_apply, Real.sqrt_sq_eq_abs]
  constructor <;> intro he <;> field_simp at * <;> linarith

def param (t : ℝ) (x : E 2) : E 3 := WithLp.toLp 2
  ![x 0 / √2 + |t| * (x 1 / radius t / 2),
    -(x 0 / √2) + |t| * (x 1 / radius t / 2), -(x 1 / radius t)]

theorem param_plane (t : ℝ) (x : E 2) : param t x ∈ plane (arc 3 (t^2)) := by
  rw [arc_plane]
  simp [param]
  ring

theorem param_norm (t : ℝ) (x : E 2) : ‖param t x‖ = ‖x‖ := by
  have hr := radius_pos t
  have he : ‖param t x‖^2 = ‖x‖^2 := by
    rw [Lp.norm_sq, Lp.norm_sq, Fin.sum_univ_three, Fin.sum_univ_two]
    have id (a b : ℝ) : (a + |t| * (b/2))^2 + (-a + |t| * (b/2))^2 + (-b)^2 =
        2*a^2 + radius t^2*b^2 := by
      rw [radius_sq, ← sq_abs t]
      ring
    change (x 0/√2 + |t| * (x 1/radius t/2))^2 +
      (-(x 0/√2) + |t| * (x 1/radius t/2))^2 + (-(x 1/radius t))^2 = _
    rw [id, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  nlinarith [norm_nonneg x, norm_nonneg (param t x)]

def iso (t : ℝ) : E 2 ≃ₗᵢ[ℝ] plane (arc 3 (t^2)) where
  toFun x := ⟨param t x, param_plane t x⟩
  invFun y := WithLp.toLp 2 ![
    (((y : E 3) 0 - (y : E 3) 1)/2)*√2, -((y : E 3) 2)*radius t]
  left_inv x := by
    have hr := radius_pos t
    ext i
    fin_cases i <;> simp [param]
    field_simp
  right_inv y := by
    have hr := radius_pos t
    have hy := (arc_plane _ _).mp y.property
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [param, neg_div, hr.ne'] <;> linarith
  map_add' x y := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [param] <;> ring
  map_smul' c x := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [param] <;> ring
  norm_map' x := param_norm t x

def shrink (t : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  Matrix.toLin' (Matrix.diagonal ![(√2)⁻¹, (radius t)⁻¹])

theorem shrink_det (t : ℝ) : LinearMap.det (shrink t) = (√2 * radius t)⁻¹ := by
  simp [shrink, LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_two, mul_comm]

theorem param_condition (t p : ℝ) (x : E 2) :
    param t x ∈ ballP 3 p ↔
      MeasurableEquiv.finTwoArrow (shrink t (WithLp.ofLp x)) ∈ level p t := by
  change (∑ i : Fin 3, |param t x i| ^ p) ≤ 1 ↔
    U p t (shrink t (WithLp.ofLp x) 0, shrink t (WithLp.ofLp x) 1) ≤ 1
  rw [← U_abs, Fin.sum_univ_three]
  change |x 0/√2 + |t| * (x 1/radius t/2)|^p +
    |-(x 0/√2) + |t| * (x 1/radius t/2)|^p + |-(x 1 / radius t)|^p ≤ 1 ↔ _
  simp only [U, B, shrink, Matrix.toLin'_apply, Matrix.mulVec_diagonal,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [inv_mul_eq_div, inv_mul_eq_div, abs_neg,
    show -(x 0 / √2) + |t| * (x 1 / radius t / 2) =
      -(x 0 / √2 - |t| * (x 1 / radius t / 2)) by ring, abs_neg]
  rfl

theorem area (p t : ℝ) :
    sectionVol p (arc 3 (t^2)) = √2 * radius t * (volume (level p t)).toReal := by
  let e := EuclideanSpace.measurableEquiv (Fin 2)
  have he : MeasurePreserving e := EuclideanSpace.volume_preserving_measurableEquiv _
  let f := (iso t).toMeasurableEquiv
  have hf : MeasurePreserving f := (iso t).measurePreserving
  let g : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  have hg : MeasurePreserving g := volume_preserving_finTwoArrow ℝ
  let T := {x : plane (arc 3 (t^2)) | (x : E 3) ∈ ballP 3 p}
  have hset : f ⁻¹' T = e ⁻¹' (shrink t ⁻¹' (g ⁻¹' level p t)) := by
    ext x
    exact param_condition t p x
  have hr := radius_pos t
  have hdet : LinearMap.det (shrink t) ≠ 0 := by rw [shrink_det]; positivity
  change (volume T).toReal = _
  rw [← measure_change f hf T, hset, measure_change e he,
    Measure.addHaar_preimage_linearMap volume hdet, measure_change g hg, shrink_det,
    inv_inv, abs_of_pos (by positivity : 0 < √2 * radius t), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

end Lp.Curv
end

/-! ### Passage between the section area and the exponential integral -/
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Lp.Curv

theorem U_symm₁ (p t x z : ℝ) : U p t (-x,z) = U p t (x,z) := by
  simp only [U, B]
  rw [show -x+t*(z/2) = -(x-t*(z/2)) by ring,
    show -x-t*(z/2) = -(x+t*(z/2)) by ring, abs_neg, abs_neg, add_comm (|x-t*(z/2)|^p)]

theorem U_symm₂ (p t x z : ℝ) : U p t (x,-z) = U p t (x,z) := by
  simp only [U, B]
  rw [show x+t*(-z/2) = x-t*(z/2) by ring,
    show x-t*(-z/2) = x+t*(z/2) by ring, abs_neg, add_comm (|x-t*(z/2)|^p)]

theorem level_meas (p t : ℝ) : MeasurableSet (level p t) := by
  exact measurableSet_le (by unfold U B; fun_prop) measurable_const

private theorem vol_split :
    (volume : Measure ℝ) = posVol + posVol.map Neg.neg := by
  have he : (Neg.neg : ℝ → ℝ) ⁻¹' Iio 0 = Ioi 0 := by ext x; simp
  have h := Measure.restrict_map (μ := (volume : Measure ℝ))
    (measurable_neg : Measurable (Neg.neg : ℝ → ℝ)) (measurableSet_Iio (a := 0))
  rw [Measure.map_neg_eq_self, he, restrict_Iio_eq_restrict_Iic] at h
  rw [posVol, ← h, ← compl_Ioi, Measure.restrict_add_restrict_compl measurableSet_Ioi]

private theorem refl_eq (p t : ℝ) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ x z : ℝ, U p t (f x,g z) = U p t (x,z)) :
    ((posVol.map f).prod (posVol.map g)) (level p t) = quad (level p t) := by
  rw [Measure.map_prod_map posVol posVol hf hg, Measure.map_apply (hf.prodMap hg)
    (level_meas p t), quad]
  congr 1
  ext a
  change U p t (f a.1, g a.2) ≤ 1 ↔ U p t a ≤ 1
  rw [he]

theorem four_quadrants (p t : ℝ) :
    volume (level p t) = 4 * quad (level p t) := by
  have h₁ := refl_eq p t measurable_neg measurable_id (U_symm₁ p t)
  have h₂ := refl_eq p t measurable_id measurable_neg (U_symm₂ p t)
  have h₃ := refl_eq p t measurable_neg measurable_neg
    (fun x z => (U_symm₁ p t x (-z)).trans (U_symm₂ p t x z))
  rw [Measure.map_id] at h₁ h₂
  rw [Measure.volume_eq_prod, vol_split, Measure.add_prod, Measure.prod_add, Measure.prod_add]
  simp only [Measure.add_apply, h₁, h₂, h₃, quad]
  ring

theorem U_smul (p t : ℝ) (a : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    U p t (r • a) = r^p * U p t a := by
  change |r*a.1+t*(r*a.2/2)|^p + |r*a.1-t*(r*a.2/2)|^p + |r*a.2|^p = _
  rw [show r*a.1+t*(r*a.2/2) = r*(a.1+t*(a.2/2)) by ring,
    show r*a.1-t*(r*a.2/2) = r*(a.1-t*(a.2/2)) by ring]
  simp only [U, B, abs_mul r, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _)]
  ring

def dil (p y : ℝ) := ((-Real.log y) ^ (1/p))⁻¹

def sizeFactor (p y : ℝ) : ℝ≥0∞ :=
  if y < 1 then ENNReal.ofReal |((dil p y) ^ Module.finrank ℝ (ℝ × ℝ))⁻¹| else 0

theorem quad_apply (s : Set (ℝ × ℝ)) :
    quad s = volume (s ∩ (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ))) := by
  rw [quad, posVol, Measure.prod_restrict,
    Measure.restrict_apply' (measurableSet_Ioi.prod measurableSet_Ioi)]
  rfl

theorem superlevel {p y : ℝ} (hp : 0 < p) (hy : 0 < y) (hy' : y < 1) (t : ℝ) :
    quad {a | y ≤ K p t a} = sizeFactor p y * quad (level p t) := by
  have hl : 0 < -Real.log y := neg_pos.mpr (Real.log_neg hy hy')
  have hr : 0 < dil p y := by unfold dil; positivity
  have hpow : (dil p y)^p = (-Real.log y)⁻¹ := by
    rw [dil, Real.inv_rpow (by positivity : 0 ≤ (-Real.log y)^(1/p)),
      ← Real.rpow_mul hl.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hs : {a | y ≤ K p t a} ∩ (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) =
      (dil p y • ·) ⁻¹' (level p t ∩ (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ))) := by
    ext a
    change (y ≤ K p t a ∧ (0 < a.1 ∧ 0 < a.2)) ↔
      (U p t (dil p y • a) ≤ 1 ∧ (0 < dil p y * a.1 ∧ 0 < dil p y * a.2))
    rw [mul_pos_iff_of_pos_left hr, mul_pos_iff_of_pos_left hr]
    apply and_congr_left
    intro ha
    rw [U_smul p t a hr, hpow, inv_mul_le_iff₀ hl, mul_one, K, ← Real.exp_add,
      ← Real.log_le_log_iff hy (Real.exp_pos _), Real.log_exp, U, abs_of_pos ha.2]
    constructor <;> intro hh <;> linarith
  rw [quad_apply, hs, sizeFactor, if_pos hy', quad_apply,
    Measure.addHaar_preimage_smul volume hr.ne']

theorem above_one (p t : ℝ) {y : ℝ} (hy : 1 < y) :
    quad {a | y ≤ K p t a} = sizeFactor p y * quad (level p t) := by
  rw [sizeFactor, if_neg hy.not_gt, zero_mul, quad_apply]
  have he : {a | y ≤ K p t a} ∩ (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro a ha
    have hz : 0 < a.2 := ha.2.2
    have h : K p t a ≤ 1 := by
      rw [K, ← Real.exp_add, Real.exp_le_one_iff]
      have hb : 0 ≤ B p t a := by unfold B; positivity
      linarith [Real.rpow_pos_of_pos hz p]
    exact hy.not_ge (le_trans ha.1 h)
  rw [he, measure_empty]

theorem Z_area {p : ℝ} (hp : 0 < p) :
    ∃ c : ℝ, ∀ t : ℝ, Z p t = c * (quad (level p t)).toReal := by
  refine ⟨(∫⁻ y in Ioi (0 : ℝ), sizeFactor p y).toReal, ?_⟩
  intro t
  have hn : 0 ≤ᵐ[quad] K p t := Eventually.of_forall (fun a => by
    change 0 ≤ K p t a
    unfold K
    positivity)
  have hm : Measurable (sizeFactor p) := by
    unfold sizeFactor dil
    exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
  rw [Z, integral_eq_lintegral_of_nonneg_ae hn (K_meas p t),
    lintegral_eq_lintegral_meas_le quad hn (K_meas p t).aemeasurable,
    ← ENNReal.toReal_mul, ← lintegral_mul_const _ hm]
  congr 1
  apply lintegral_congr_ae
  have he : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 1 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ))),
    ae_restrict_of_ae he] with y hy hne
  rcases hne.lt_or_gt with h | h
  · exact superlevel hp hy h t
  · exact above_one p t h

end Lp.Curv
end
