import MarginalLaw

/-! Bounded approximations from below to the square marginal. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
namespace RadialMarginal
open Ramps
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {G : ℝ → ℝ}
    {m : ℕ} {p a b c₀ r : ℝ} {v : Fin m → ℝ}

def approx (G : ℝ → ℝ) (i : ℕ) (x : ℝ) := G (x^2+mesh i)

omit [IsProbabilityMeasure ν] in
theorem approx_cont (h : RadialMarginal ν G) (i : ℕ) :
    Continuous (approx G i) := by
  have := mesh_pos i
  exact continuous_iff_continuousAt.mpr fun x =>
    (h.cont (show 0 < x^2+mesh i by positivity)).comp (f := fun y => y^2+mesh i) (by fun_prop)

omit [IsProbabilityMeasure ν] in
theorem approx_bound (h : RadialMarginal ν G) (i : ℕ) (x : ℝ) :
    ‖approx G i x‖ ≤ G (mesh i) := by
  have hi := mesh_pos i
  have hx : 0 < x^2+mesh i := by positivity
  rw [approx,Real.norm_of_nonneg (h.nonneg _ hx)]
  exact h.anti hi hx (le_add_of_nonneg_left (sq_nonneg _))

omit [IsProbabilityMeasure ν] in
theorem approx_mono (h : RadialMarginal ν G) (i : ℕ) :
    ∀ᵐ x : ℝ, ‖approx G i x‖ ≤ G (x^2) := by
  have hi := mesh_pos i
  filter_upwards [away 0] with x hx
  have hu := sq_pos_of_ne_zero hx
  have hv := add_pos hu hi
  rw [approx,Real.norm_of_nonneg (h.nonneg _ hv)]
  exact h.anti hu hv (le_add_of_nonneg_right hi.le)

omit [IsProbabilityMeasure ν] in
theorem approx_int (h : RadialMarginal ν G) (i : ℕ) : Integrable (approx G i) :=
  h.integ.mono' (h.approx_cont i).aestronglyMeasurable (h.approx_mono i)

theorem approx_prepared (h : RadialMarginal ν G) (hp : 2 < p) (hr : 0 < r)
    (hv : ∀ j, 0 ≤ v j ∧ v j ≤ c₀) (i : ℕ) :
    Prepared p c₀ r (remainder p v) (approx G i) := by
  let F := fun y : ℝ => G (max y 0 + mesh i)
  have hi := mesh_pos i
  have he : approx G i = fun x => F (x^2) := by
    ext1 x; simp [approx,F,max_eq_left (sq_nonneg x)]
  rw [he]
  refine prepared_square hp hr hv ?_ ?_ ?_ ?_ ?_
  · apply continuous_iff_continuousAt.mpr
    intro x
    exact (h.cont (show 0 < max x 0 + mesh i by positivity)).comp
      (f := fun x => max x 0 + mesh i) (by fun_prop)
  · intro y _ z _ hy
    exact h.anti (show 0 < max y 0+mesh i by positivity)
      (show 0 < max z 0+mesh i by positivity) (add_le_add (max_le_max hy le_rfl) le_rfl)
  · refine ⟨convex_Ici _,?_⟩
    intro y hy z hz a b ha hb hab
    have hy' : 0 ≤ y := hy
    have hz' : 0 ≤ z := hz
    have hc := h.convex.2 (show 0 < y+mesh i by positivity)
      (show 0 < z+mesh i by positivity) ha hb hab
    simp only [F,smul_eq_mul,max_eq_left hy',max_eq_left hz',
      max_eq_left (show 0 ≤ a*y+b*z by positivity)]
    simp only [smul_eq_mul] at hc
    rwa [show a*(y+mesh i)+b*(z+mesh i) = a*y+b*z+mesh i by
      nlinarith [congrArg (· * mesh i) hab]] at hc
  · intro y _
    exact h.nonneg _ (by positivity : 0 < max y 0 + mesh i)
  have ht : Tendsto (fun x : ℝ => max x 0+mesh i) atTop atTop :=
    tendsto_atTop_mono (fun x => (le_max_left x 0).trans
      (le_add_of_nonneg_right hi.le)) tendsto_id
  exact h.vanish.comp ht

omit [IsProbabilityMeasure ν] in
theorem approx_limit (h : RadialMarginal ν G) :
    ∀ᵐ x : ℝ, Tendsto (fun i => approx G i x) atTop (𝓝 (G (x^2))) := by
  filter_upwards [away 0] with x hx
  have ht : Tendsto (fun i => x^2+mesh i) atTop (𝓝 (x^2)) := by
    simpa [mesh] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (x^2)
  exact (h.cont (sq_pos_of_ne_zero hx)).tendsto.comp ht

theorem signed_limit (h : RadialMarginal ν G) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : 2 < p) (ha : 0 < a) (z : ℝ) :
    Tendsto (fun i => signed p a (offset μ (approx G i)) z) atTop
      (𝓝 (offset (addLaw ν μ) (d p a) z)) ∧
    ∀ i, ‖signed p a (offset μ (approx G i)) z‖ ≤ c p / a^2 * p := by
  have hc : TestControl (d p a) := ⟨d_cont hp a,_,d_norm hp a⟩
  have hg := offset_cont μ (d_cont hp a) (d_norm hp a)
  have hb := offset_bound μ (d_norm hp a)
  have he (i : ℕ) := signed_move μ hp ha (h.approx_int i) (h.approx_cont i).measurable
    (h.approx_bound i) z
  simp_rw [he,h.offset_law μ hc]
  have hi := h.integ.mul_const (c p / a^2 * p)
  have hm (i : ℕ) : ∀ᵐ y : ℝ,
      ‖approx G i y * offset μ (d p a) (z-y)‖ ≤ G (y^2) * (c p / a^2 * p) := by
    filter_upwards [h.approx_mono i,h.marginal_nn] with y hy hy'
    rw [norm_mul]
    exact mul_le_mul hy (hb _) (norm_nonneg _) hy'
  constructor
  · apply tendsto_integral_of_dominated_convergence (fun y => G (y^2) * (c p / a^2 * p))
    · intro i
      exact ((h.approx_cont i).mul
        (hg.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · exact hi
    · exact hm
    filter_upwards [h.approx_limit] with y hy
    exact hy.mul_const _
  intro i
  apply (norm_integral_le_of_norm_le hi (hm i)).trans
  rw [integral_mul_const,h.mass,one_mul]

theorem generated (h : RadialMarginal ν G) (hp : 2 < p) (hr : 0 < r)
    (hv : ∀ j, 0 ≤ v j ∧ v j ≤ c₀) :
    Width.Generated p c₀ r (PairKernel.ray (K p (addLaw ν (remainder p v))) r) := by
  let μ := remainder p v
  letI : IsProbabilityMeasure μ := remainder_prob hp v
  have hf (i : ℕ) := h.approx_prepared hp hr hv i
  refine .limit (fs := fun i => PairKernel.ray (inserted p μ (approx G i)) r)
    (fun i => (hf i).ray) ?_
  intro a ha
  have hb := div_pos hr ha
  unfold PairKernel.ray inserted
  rw [K_swap _ hp ha hb]
  unfold K
  apply tendsto_integral_of_dominated_convergence
    (fun z => ‖d p (r/a) z‖ * (c p / a^2 * p))
  · intro i
    exact ((((hf i).nice.shifted μ).sign hp ha).weighted hp hb).aestronglyMeasurable
  · exact (d_int hp hb).norm.mul_const _
  · intro i
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((h.signed_limit μ hp ha z).2 i) (norm_nonneg _)
  exact Eventually.of_forall fun z => ((h.signed_limit μ hp ha z).1.const_mul _)

end RadialMarginal
end Lp.Layers
end
