import LowJoint

/-! Appendix, Step 2. The integral on the open simplex is first written
on the full coordinate space, then evaluated as nested integrals. -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Low.AllDim
variable {p u a M : ℝ} {h r : ℕ}
set_option maxHeartbeats 800000

def ratio_simplex (p u : ℝ) (h : ℕ) (M : ℝ) (r : ℕ) : ℝ :=
  ∫ x in orthant r ∩ {x | ∑ i, x i < u},
    (u-∑ i, x i)^h * (∏ i, x i)^(p-1) / (1+∑ i, x i^p)^M

theorem finite_simplex (hh : h ≠ 0) :
    (∫ x in orthant r, simplex_density p 0 u h M x) = ratio_simplex p u h M r := by
  have hm : MeasurableSet {x : Fin r → ℝ | ∑ i, x i < u} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [ratio_simplex,inter_comm,← Measure.restrict_restrict hm,← integral_indicator hm]
  apply setIntegral_congr_fun (orthant_meas r)
  intro x hx
  by_cases hu : ∑ i, x i < u
  · rw [indicator_of_mem (show x ∈ {x : Fin r → ℝ | ∑ i, x i < u} from hu),simplex_density,cut,max_eq_left (sub_nonneg.mpr hu.le),
      xprod,Real.finset_prod_rpow _ _ (fun i _ => (orthant_pos hx i).le),powers,zero_add]
    ring
  rw [indicator_of_notMem (show x ∉ {x : Fin r → ℝ | ∑ i, x i < u} from hu),simplex_density,cut,max_eq_right (sub_nonpos.mpr (le_of_not_gt hu)),
    zero_pow hh,zero_div,mul_zero]

theorem density_integrable (hp : 2 < p) (hh : h ≠ 0) (ha : 0 ≤ a) (hM : 0 ≤ M) (u : ℝ) :
    IntegrableOn (simplex_density (r := r) p a u h M) (orthant r) := by
  apply simplex_integrable (u := u)
  · have hc : Continuous (fun x : Fin r → ℝ => cut h (u-∑ i, x i)) := by
      unfold cut; fun_prop
    have hd : Continuous (fun x : Fin r → ℝ => (1+(a+powers p x))^M) :=
      (continuous_rpow_const hM).comp
        (continuous_const.add (continuous_const.add (powers_cont hp)))
    exact (xprod_cont hp).continuousOn.mul (hc.continuousOn.div hd.continuousOn
      fun x hx => (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos (add_nonneg ha
        (powers_nonneg p (fun i => (Set.mem_univ_pi.mp hx i).1)))) M).ne')
  intro x _ hx
  rw [simplex_density,cut,max_eq_right (sub_nonpos.mpr hx),zero_pow hh,zero_div,mul_zero]

theorem orthant_cons {F : (Fin (r+1) → ℝ) → ℝ} (hi : IntegrableOn F (orthant (r+1))) :
    (∫ x in orthant (r+1), F x) =
      ∫ y in Ioi (0:ℝ), ∫ x in orthant r, F (Fin.cons y x) := by
  rw [IntegrableOn,orthant,volume_pi,Measure.restrict_pi_pi] at hi
  simp only [orthant,volume_pi,Measure.restrict_pi_pi]
  let μ := fun _ : Fin (r+1) => Curv.posVol
  let T := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) => ℝ) 0).symm
  have hm : MeasurePreserving T (Curv.posVol.prod (Measure.pi (fun _ : Fin r => Curv.posVol)))
      (Measure.pi μ) := (measurePreserving_piFinSuccAbove μ 0).symm
  have hg := (hm.integrable_comp_emb T.measurableEmbedding (g := F)).mpr hi
  refine (hm.integral_comp' F).symm.trans ?_
  change (∫ z, (F ∘ T) z ∂(Curv.posVol.prod (Measure.pi (fun _ : Fin r => Curv.posVol)))) = _
  rw [integral_prod _ hg]
  simp only [T,Function.comp_apply,MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_zero,Fin.zero_succAbove,cast_eq]

/-! The open simplex, with one integration variable for each radius ratio.
At step k the variable u is j minus the sum of ratios already integrated. -/
def openSimplex (p : ℝ) (h : ℕ) (M : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, u => u^h / (1+a)^M
  | k+1, a, u => ∫ x in Ioo 0 u, x^(p-1) * openSimplex p h M k (a+x^p) (u-x)

theorem density_cons (p a u : ℝ) (h : ℕ) (M y : ℝ) (x : Fin r → ℝ) :
    simplex_density p a u h M (Fin.cons y x) =
      y^(p-1) * simplex_density p (a+y^p) (u-y) h M x := by
  simp only [simplex_density,xprod,powers,Fin.sum_univ_succ,Fin.prod_univ_succ,
    Fin.cons_zero,Fin.cons_succ,sub_add_eq_sub_sub,add_assoc,mul_assoc]

theorem nested_simplex (hp : 2 < p) (hh : h ≠ 0) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hM : 0 ≤ M) (r : ℕ) :
    (∫ x in orthant r, simplex_density p a u h M x) = openSimplex p h M r a u := by
  induction r generalizing a u with
  | zero =>
    simp [orthant,volume_pi,Measure.restrict_pi_pi,simplex_density,xprod,powers,cut,
      max_eq_left hu,openSimplex,measureReal_def]
  | succ r ih =>
    rw [orthant_cons (density_integrable hp hh ha hM u),openSimplex,
      ← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : 0 < y
    · rw [indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy)]
      by_cases hlt : y < u
      · rw [indicator_of_mem (show y ∈ Ioo 0 u from ⟨hy,hlt⟩),
          ← ih (add_nonneg ha (Real.rpow_nonneg hy.le p)) (sub_nonneg.mpr hlt.le),
          ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall (density_cons p a u h M y))
      rw [indicator_of_notMem (show y ∉ Ioo 0 u from fun he => hlt he.2)]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (orthant_meas r)] with x hx
      have hs : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => (orthant_pos hx i).le
      rw [density_cons,simplex_density,cut,max_eq_right (by linarith),zero_pow hh,zero_div,
        mul_zero,mul_zero]
      rfl
    simp [indicator,hy]

end Lp.Low.AllDim
end

#print axioms Lp.Low.AllDim.finite_simplex
#print axioms Lp.Low.AllDim.nested_simplex
