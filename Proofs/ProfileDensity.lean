import InsertedCone
import BallLimit
import RampLimit
import SmallScales

/-!
Convex decreasing square profiles are limits of finite mixtures of
ball marginals. Hence the physical kernel of any such remainder
admits the paired comparison, uniformly over all smaller scales.
-/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
open Width Ramps
variable {p r c₀ h : ℝ} {m n : ℕ} {v : Fin m → ℝ} {w : Fin n → ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {G : ℝ → ℝ}

theorem prepared_radial (hp : 2 < p) (hr : 0 < r) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ c₀)
    {R C : ℝ} {k : ℕ} (hR : 0 < R) (hC : 0 < C) (hk : 2 ≤ k) (he : Even k) :
    Prepared p c₀ r (remainder p v) (radialMarginal R C k) := by
  obtain ⟨M,h⟩ := radial_bounded hR hC hk he
  obtain ⟨l,u,hu,heq⟩ := erase_zero_scales hp hv
  refine ⟨⟨h.smooth.cont,M,h.val⟩,?_⟩
  have h₁ : inserted p (remainder p v) (radialMarginal R C k) =
      inserted p (remainder p u) (radialMarginal R C k) := by
    funext a b
    rw [inserted,inserted,heq _ h.smooth.cont M h.val]
  rw [h₁]
  exact inserted_generated hp hr hu hR hC hk he

theorem prepared_ramp (hp : 2 < p) (hr : 0 < r) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ c₀)
    {s : ℝ} (hs : 0 < s) :
    Prepared p c₀ r (remainder p v) (fun x => ramp s (x^2)) := by
  letI := remainder_prob hp v
  have hR := sqrt_pos.mpr hs
  have hf (j : ℕ) := prepared_radial hp hr hv hR two_pos (exponent_ge j) (exponent_even j)
  refine Prepared.limit hf hp hr ?_ (Ramps.ball_bound hR)
    (fun x => by simpa only [sq_sqrt hs.le] using Ramps.ball_limit hR x)
  refine ⟨by unfold ramp; fun_prop,s,fun x => ?_⟩
  rw [ramp,Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (sq_nonneg _)) hs.le

theorem Prepared.sum {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ i, Prepared p c₀ r ν (f i))
    (hg : Prepared p c₀ r ν g) (hp : 2 < p) (hr : 0 < r) (N : ℕ) :
    Prepared p c₀ r ν (fun x => (∑ i ∈ Finset.range N, f i x) + g x) := by
  induction N with
  | zero => simpa using hg
  | succ N ih =>
    simp_rw [Finset.sum_range_succ, add_right_comm _ (f N _)]
    exact ih.add (hf N) hp hr

theorem prepared_poly (hp : 2 < p) (hr : 0 < r) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ c₀)
    (ha : AntitoneOn G (Ici 0)) (hcv : ConvexOn ℝ (Ici 0) G)
    (hh : 0 < h) (N : ℕ) :
    Prepared p c₀ r (remainder p v) (fun x => poly G h (N+1) (x^2)) := by
  letI := remainder_prob hp v
  have h₀ (i : ℕ) := prepared_ramp hp hr hv (show 0 < ((i:ℝ)+1)*h by positivity)
  have hf (i : ℕ) := (h₀ i).scale (sub_nonneg.mpr (change_anti hcv hh i))
  have hg := (h₀ N).scale (change_nonneg ha hh N)
  simp_rw [poly_ramps G h N (sq_nonneg _)]
  exact Prepared.sum hf hg hp hr N

theorem prepared_square (hp : 2 < p) (hr : 0 < r) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ c₀)
    (hc : Continuous G) (ha : AntitoneOn G (Ici 0)) (hcv : ConvexOn ℝ (Ici 0) G)
    (hn : ∀ y, 0 ≤ y → 0 ≤ G y) (ht : Tendsto G atTop (𝓝 0)) :
    Prepared p c₀ r (remainder p v) (fun x => G (x^2)) := by
  letI := remainder_prob hp v
  have hf (j : ℕ) : Prepared p c₀ r (remainder p v)
      (fun x => poly G (mesh j) (count j) (x^2)) := by
    have hj : 0 < count j := by unfold count; positivity
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [hk]
    exact prepared_poly hp hr hv ha hcv (mesh_pos j) k
  refine Prepared.limit hf hp hr ⟨by fun_prop,G 0,fun x => ?_⟩
    (fun j x => poly_bound ha hn (mesh_pos j) (count j) (sq_nonneg x))
    (fun x => poly_limit ha hc ht (sq_nonneg x))
  rw [Real.norm_of_nonneg (hn _ (sq_nonneg _))]
  exact ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr (sq_nonneg _)) (sq_nonneg _)

theorem blocks_generated (hp : 2 < p) (hr : 0 < r) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ c₀)
    (hc : Continuous G) (ha : AntitoneOn G (Ici 0)) (hcv : ConvexOn ℝ (Ici 0) G)
    (hn : ∀ y, 0 ≤ y → 0 ≤ G y) (ht : Tendsto G atTop (𝓝 0))
    (hi : Integrable (fun x : ℝ => G (x^2)))
    (he : ∀ H : ℝ → ℝ, Continuous H → ∀ B : ℝ, (∀ x, ‖H x‖ ≤ B) →
      ∀ x, offset (remainder p w) H x = ∫ y, G (y^2) * offset (remainder p v) H (x-y)) :
    Generated p c₀ r (PairKernel.ray (K p (remainder p w)) r) := by
  letI := remainder_prob hp v
  letI := remainder_prob hp w
  have h := prepared_square hp hr hv hc ha hcv hn ht
  obtain ⟨C,hC⟩ := h.nice.bounded
  refine .limit (fs := fun _ => _) (fun _ => h.ray) ?_
  intro x hx
  have h₁ (z : ℝ) : signed p x (offset (remainder p v) (fun y => G (y^2))) z =
      offset (remainder p w) (d p x) z :=
    (signed_move _ hp hx hi h.nice.cont.measurable hC z).trans
      (he _ (d_cont hp x) _ (d_norm hp x) z).symm
  unfold PairKernel.ray
  rw [K_swap _ hp hx (div_pos hr hx)]
  unfold inserted K
  simp_rw [h₁]
  exact tendsto_const_nhds

end Lp.Layers
end
#print axioms Lp.Layers.blocks_generated
