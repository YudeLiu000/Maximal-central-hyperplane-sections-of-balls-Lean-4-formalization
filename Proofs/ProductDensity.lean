import ScoreBound

/-! Differentiation of the product density on an arbitrary Euclidean plane. -/
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Lp.Density
open Diagonal

variable {n m : ℕ} {q : ℝ} (L : E n →ₗᵢ[ℝ] E m)

def prodG (q : ℝ) (x : E n) := ∏ i, g q (L x i)
def dotG (i : Fin m) (q : ℝ) (x : E n) := factorScore q (L x i) * prodG L q x

theorem prodG_eq (hq : 0 < q) (x : E n) :
    prodG L q x = exp (logNormal q)^m * K L q (sigma q • x) := by
  unfold prodG g powerCoord
  simp_rw [Real.sqrt_sq_eq_abs, sub_eq_add_neg, Real.exp_add]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    K, A, map_smul, ← Finset.sum_neg_distrib, Real.exp_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change exp _ = exp (-|sigma q * L x i| ^ (1/q))
  rw [abs_mul, abs_of_pos (sigma_pos hq)]

theorem prodG_int (hq : q ∈ Ioo (0:ℝ) (1/2)) : Integrable (prodG L q) := by
  rw [funext (prodG_eq L hq.1)]
  exact ((K_int L hq).comp_smul (sigma_pos hq.1).ne').const_mul _

theorem score_meas (q : ℝ) : Measurable (factorScore q) := by
  unfold factorScore score powerCoord
  fun_prop

theorem dotG_meas (hq : q ∈ Ioo (0:ℝ) (1/2)) (i : Fin m) :
    AEStronglyMeasurable (dotG L i q) volume := by
  have hm : Measurable (fun x => L x i) :=
    ((EuclideanSpace.proj i).continuous.comp L.continuous).measurable
  exact ((score_meas q).comp hm).aestronglyMeasurable.mul (prodG_int L hq).aestronglyMeasurable

theorem prodG_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : E n) :
    HasDerivAt (fun r => prodG L r x) (∑ i, dotG L i q x) q := by
  have hs (i : Fin m) :
      HasDerivAt (fun r => logNormal r - powerCoord r ((L x i)^2)) (factorScore q (L x i)) q := by
    convert (normal_derivative hq).sub (power_derivative hq.1 (sq_nonneg (L x i))) using 1
    have h := hq.1
    unfold factorScore score
    field_simp
    ring
  have hd := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hs i)).exp
  unfold dotG prodG g
  rw [← Finset.sum_mul, mul_comm]
  simp_rw [← Real.exp_sum]
  exact hd

def envelope (m : ℕ) (b B q : ℝ) (x : E n) :=
  (B * 17 / (q/2) * B^m * exp ((m:ℝ)/2)) * exp (-(‖b • x‖^2 / 2))

theorem envelope_int (m n : ℕ) {b : ℝ} (hb : 0 < b) (B q : ℝ) :
    Integrable (envelope (n := n) m b B q) :=
  ((gaussian_int n).comp_smul hb.ne').const_mul _

theorem dotG_bound {b B r : ℝ} (hb : 0 < b) (hB : 0 < B) (hq : 0 < q)
    (hr : r ∈ Ioo (0:ℝ) (1/2)) (hs : b ≤ sigma r) (h₂ : q/2 ≤ r)
    (h₁ : 1 + |slopeSigma r| + |r * slopeC r| ≤ B)
    (h₃ : exp (logNormal r) ≤ B) (i : Fin m) (x : E n) :
    ‖dotG L i r x‖ ≤ envelope m b B q x := by
  let y := sigma r • x
  have he : powerCoord r ((L x i)^2) = |L y i| ^ (1/r) := by
    rw [powerCoord, Real.sqrt_sq_eq_abs, show L y = sigma r • L x by exact map_smul _ _ _]
    change _ = |sigma r * L x i| ^ (1/r)
    rw [abs_mul, abs_of_pos (sigma_pos hr.1)]
  have hn : ∀ j ∈ Finset.univ, 0 ≤ |L y j| ^ (1/r) :=
    fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have hle : |L y i| ^ (1/r) ≤ A L r y := Finset.single_le_sum hn (Finset.mem_univ _)
  have hw : |factorScore r (L x i)| ≤ B * (17 * exp (A L r y / 2)) / (q/2) := by
    rw [factorScore, abs_div, abs_of_pos hr.1, he]
    refine div_le_div₀ (by positivity) ?_ (half_pos hq) h₂
    exact (score_bound (hn i (Finset.mem_univ _)) hle).trans
      (mul_le_mul h₁ (quadratic_bound (A_nonneg L r y)) (by positivity) hB.le)
  have hk : 0 < K L r y := Real.exp_pos _
  have hK : 0 < prodG L r x := by rw [prodG_eq L hr.1]; exact mul_pos (by positivity) hk
  have hσ := sigma_pos hr.1
  have hy : ‖b • x‖ ≤ ‖y‖ := by
    unfold y
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hb, abs_of_pos hσ]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  have hv : exp (A L r y / 2) * K L r y ≤ exp ((m:ℝ)/2) * exp (-(‖b • x‖^2 / 2)) := by
    refine (decay_bound L hr y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Real.exp_le_exp]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hy 2]
  rw [dotG, Real.norm_eq_abs, abs_mul, abs_of_pos hK]
  calc
    _ ≤ B * (17 * exp (A L r y / 2)) / (q/2) * (B^m * K L r y) := by
      refine mul_le_mul hw ?_ hK.le (by positivity)
      rw [prodG_eq L hr.1]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₃ m) hk.le
    _ = (B * 17 / (q/2) * B^m) * (exp (A L r y / 2) * K L r y) := by ring
    _ ≤ _ := by
      rw [envelope, mul_assoc (B * 17 / (q/2) * B^m)]
      exact mul_le_mul_of_nonneg_left hv (by positivity)

theorem prodG_integral (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    (∀ i, Integrable (dotG L i q)) ∧ HasDerivAt (fun r => ∫ x, prodG L r x)
      (∑ i, ∫ x, dotG L i q x) q := by
  obtain ⟨b, B, hb, hB, hu⟩ := local_bounds hq
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hu
  have hi := envelope_int m n hb B q
  have hp (i : Fin m) : Integrable (dotG L i q) := by
    have hf := hu.self_of_nhds
    exact hi.mono' (dotG_meas L hq i) (Eventually.of_forall
      (dotG_bound L hb hB hq.1 hq hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2 i))
  refine ⟨hp, ?_⟩
  rw [← integral_finset_sum _ (f := fun i x => dotG L i q x) (fun i _ => hp i)]
  have hm : ∀ᶠ r in 𝓝 q, AEStronglyMeasurable (prodG L r) volume := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with r hr
    exact (prodG_int L hr).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun x => ∑ i, dotG L i q x) volume :=
    (integrable_finset_sum _ (fun i _ => hp i)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := prodG L)
    (F' := fun r x => ∑ i, dotG L i r x) hε hm (prodG_int L hq) hm' ?_
    (hi.const_mul (m:ℝ)) ?_).2
  · refine Eventually.of_forall fun x r hr => ?_
    obtain ⟨hr', hs, h₂, h₁, h₃⟩ := he hr
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ (fun i => ‖dotG L i r x‖)
        (envelope m b B q x) (fun i _ => dotG_bound L hb hB hq.1 hr' hs h₂ h₁ h₃ i x)
  · exact Eventually.of_forall fun x _ hr => prodG_deriv L (he hr).1 x

theorem normalized_sum_deriv {a : E (n+1)} (e : E n ≃ₗᵢ[ℝ] plane a)
    (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (normalized a)
      (√(2 * Real.pi) * ∑ i, ∫ x, dotG (embed e) i q x) q := by
  apply ((prodG_integral (embed e) hq).2.const_mul (√(2 * Real.pi))).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hq.1 hq.2] with r hr
  rw [normalized_product e hr]
  unfold prodG
  rw [standard_eq hr]
  rfl

end Lp.Density
end
