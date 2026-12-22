import CitedMixtures
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace
namespace Lp.Cited.Slab
open Density
variable {n : ℕ} {d K : ℝ}

theorem gi (n : ℕ) (hd : 0 < d) :
    Integrable (fun z : E n => exp (-d*‖z‖^2)) := by
  have hi := (gaussian_int n).comp_smul (by positivity : √(2*d) ≠ 0)
  apply hi.congr
  filter_upwards with z
  change exp (-(‖√(2*d) • z‖^2 / 2)) = exp (-d*‖z‖^2)
  rw [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt (by positivity)]
  congr 1
  ring

def weight (K d : ℝ) (a z : E n) :=
  exp (-K*⟪a,z⟫^2) * exp (-d*‖z‖^2)

def mass (K d : ℝ) (a : E n) (F : E n → ℝ) := ∫ z, weight K d a z * F z

def Bound (F : E n → ℝ) := Measurable F ∧ ∃ C : ℝ, ∀ z, ‖F z‖ ≤ C

theorem weight_bound (a z : E n) (hK : 0 ≤ K) (d : ℝ) :
    ‖weight K d a z‖ ≤ exp (-d*‖z‖^2) := by
  rw [weight,norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_of_le_one_left (exp_pos _).le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) (sq_nonneg _)))

theorem integrable (a : E n) (hK : 0 ≤ K) (hd : 0 < d) {F : E n → ℝ} (hF : Bound F) :
    Integrable (fun z => weight K d a z * F z) := by
  obtain ⟨hm,C,hC⟩ := hF
  apply ((gi n hd).mul_const C).mono'
  · apply Measurable.aestronglyMeasurable
    unfold weight
    fun_prop
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_mul (weight_bound a z hK d) (hC z) (norm_nonneg _) (exp_pos _).le

def Good (K d : ℝ) (a : E n) (F : E n → ℝ) :=
  mass K d a F ≤ ∑ i, (a i)^2 * mass K d (EuclideanSpace.single i (1:ℝ)) F

theorem mass_lim (a : E n) (hK : 0 ≤ K) (hd : 0 < d)
    {g : ℕ → E n → ℝ} {F : E n → ℝ} (C : ℝ) (hg : ∀ k, Measurable (g k))
    (hb : ∀ k z, ‖g k z‖ ≤ C) (ht : ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (F z))) :
    Tendsto (fun k => mass K d a (g k)) atTop (𝓝 (mass K d a F)) := by
  unfold mass
  refine tendsto_integral_of_dominated_convergence (fun z => exp (-d*‖z‖^2)*C)
    (fun k => (integrable a hK hd ⟨hg k,C,hb k⟩).aestronglyMeasurable)
    ((gi n hd).mul_const C) (fun k => Eventually.of_forall fun z => ?_)
    (Eventually.of_forall fun z => (ht z).const_mul _)
  rw [norm_mul]
  exact mul_le_mul (weight_bound a z hK d) (hb k z) (norm_nonneg _) (exp_pos _).le

theorem good_limit (a : E n) (hK : 0 ≤ K) (hd : 0 < d)
    {g : ℕ → E n → ℝ} {F : E n → ℝ} (C : ℝ) (hg : ∀ k, Measurable (g k))
    (hb : ∀ k z, ‖g k z‖ ≤ C) (ht : ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (F z)))
    (h : ∀ k, Good K d a (g k)) : Good K d a F :=
  le_of_tendsto_of_tendsto (mass_lim a hK hd C hg hb ht)
    (tendsto_finset_sum _ fun i _ => (mass_lim (EuclideanSpace.single i (1:ℝ))
      hK hd C hg hb ht).const_mul ((a i)^2)) (Eventually.of_forall h)

theorem adjust (a : E n) (hK : 0 ≤ K) (hd : 0 < d) (i : Fin n)
    {F : E n → ℝ} (hF : Bound F)
    (h : ∀ r : ℝ, 0 ≤ r → Good K d a (fun z => exp (-r*(z i)^2) * F z))
    {f : ℝ → ℝ} (hf : Mix f) : Good K d a (fun z => f (z i) * F z) := by
  have hm : Measurable (fun z : E n => z i) := (EuclideanSpace.proj i).continuous.measurable
  have hfun {g : ℝ → ℝ} (hg : Mix g) : Bound (fun z => g (z i) * F z) := by
    obtain ⟨B,hB⟩ := hF.2
    obtain ⟨hg',C,hC⟩ := hg.regular
    refine ⟨(hg'.comp hm).mul hF.1,C*B,fun z => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hC _) (hB z) (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
  induction hf with
  | base r hr => exact h r hr
  | @add f g hf hg ih ig =>
    have he (b : E n) : mass K d b (fun z => (f (z i)+g (z i))*F z) =
        mass K d b (fun z => f (z i)*F z) + mass K d b (fun z => g (z i)*F z) := by
      simp only [mass,add_mul,mul_add]
      exact integral_add (integrable b hK hd (hfun hf)) (integrable b hK hd (hfun hg))
    simp only [Good,he,mul_add,Finset.sum_add_distrib]
    exact add_le_add ih ig
  | @scale c hc f _ ih =>
    have he (b : E n) : mass K d b (fun z => c*f (z i)*F z) =
        c * mass K d b (fun z => f (z i)*F z) := by
      rw [mass,mass,← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    simp only [Good,he]
    refine (mul_le_mul_of_nonneg_left ih hc).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  | lim f g C hg hb ht ih =>
    obtain ⟨B,hB⟩ := hF.2
    refine good_limit a hK hd (C*B) (fun k => (hfun (hg k)).1) (fun k z => ?_)
      (fun z => (ht (z i)).mul_const _) ih
    rw [norm_mul]
    exact mul_le_mul (hb _ _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hb 0 0))

theorem products (a : E n) (hK : 0 ≤ K) (hd : 0 < d)
    (h : ∀ r : Fin n → ℝ, (∀ i, 0 ≤ r i) →
      Good K d a (fun z => ∏ i, exp (-r i * (z i)^2)))
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, Mix (f i)) :
    Good K d a (fun z => ∏ i, f i (z i)) := by
  classical
  suffices hs : ∀ S : Finset (Fin n), ∀ r : Fin n → ℝ, (∀ i, 0 ≤ r i) →
      Good K d a (fun z => ∏ i, if i ∈ S then f i (z i) else exp (-r i*(z i)^2)) by
    simpa using hs Finset.univ (fun _ => 0) (fun _ => le_rfl)
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert i S hi ih =>
    intro r hr
    let g := fun j => if j ∈ S then f j else fun x : ℝ => exp (-r j*x^2)
    let F := fun z : E n => ∏ j ∈ Finset.univ.erase i, g j (z j)
    have hg (j : Fin n) : Mix (g j) := by
      unfold g
      split
      · exact hf _
      exact Mix.base _ (hr _)
    have hF : Bound F := by
      choose B hB using fun j => (hg j).regular.2
      constructor
      · unfold F
        apply Finset.measurable_prod
        intro j _
        exact (hg j).regular.1.comp (EuclideanSpace.proj j).continuous.measurable
      refine ⟨∏ j ∈ Finset.univ.erase i, B j,fun z => ?_⟩
      unfold F
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => hB _ _)
    have he : (fun z : E n => ∏ j, if j ∈ insert i S then f j (z j) else exp (-r j*(z j)^2)) =
        fun z => f i (z i) * F z := by
      ext z
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),if_pos (Finset.mem_insert_self _ _)]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji := (Finset.mem_erase.mp hj).1
      simp only [Finset.mem_insert,hji,false_or,g,ite_apply]
    rw [he]
    refine adjust a hK hd i hF (fun b hb => ?_) (hf i)
    have hr' (j : Fin n) : 0 ≤ Function.update r i b j := by
      by_cases hh : j = i
      · subst j
        rw [Function.update_self]
        exact hb
      rw [Function.update_of_ne hh]
      exact hr _
    convert ih _ hr' using 1
    ext z
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),if_neg hi,Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [g,ite_apply,Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem gaussian_mass (a : E n) (K d : ℝ) (r : Fin n → ℝ) :
    mass K d a (fun z => ∏ i, exp (-r i * (z i)^2)) =
     ∫ z : E n, exp (-K * ⟪a,z⟫^2) * ∏ i, exp (-(r i+d)*(z i)^2) := by
  apply integral_congr_ae
  filter_upwards with z
  rw [weight,mul_assoc,← exp_sum,← exp_add,← exp_sum,Lp.norm_sq,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by ring

end Lp.Cited.Slab
end
