import ShapeDerivative
import Mathlib.MeasureTheory.Integral.Pi

/-! Bounds for smooth radial marginals, and the first absolute moments
of the positive width laws. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Width

theorem radial_bounded {R c : ℝ} {k : ℕ}
    (hR : 0 < R) (hc : 0 < c) (hk : 2 ≤ k) (he : Even k) :
    ∃ M, BoundedShape (radialMarginal R c k) M := by
  have h : DecreasingProfile (radialMarginal R c k) :=
    radial_profile (ts := []) hR hc hk he (by simp)
  let F := radialMarginal R c k
  let a := (R^k)⁻¹
  have ha : 0 < a := by unfold a; positivity
  refine ⟨max (F 0) (c * (1+a⁻¹)), radial_smooth hR hk he c, ?_, ?_, ?_, ?_⟩
  · intro x; simp [radialMarginal]
  · exact le_max_of_le_right (by positivity)
  · intro x
    rw [Real.norm_of_nonneg (h.positive x).le, ← h.abs_eq x]
    exact le_max_of_le_left (h.strict.antitoneOn (mem_Ici.mpr le_rfl) (show |x| ∈ Ici (0:ℝ) from abs_nonneg x) (abs_nonneg x))
  intro x
  apply le_max_of_le_right
  rw [marginal_eq, initial_deriv ha hk he, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hc,
    integrand, decay, abs_mul, abs_of_pos (exp_pos _), ← he.pow_abs]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [neg_mul,exp_neg, ← div_eq_mul_inv]
  have hv : |x| ≤ 1 + |x|^k := by
    rcases le_total |x| 1 with h₀|h₀
    · exact h₀.trans (le_add_of_nonneg_right (by positivity))
    have h₁ := pow_le_pow_right₀ h₀ (show 1 ≤ k by omega)
    rw [pow_one] at h₁
    linarith
  rw [div_le_iff₀ (exp_pos _)]
  have h₁ : 1 ≤ exp (a * |x| ^ k) := one_le_exp_iff.mpr (by positivity)
  have h₂ : |x| ^ k ≤ a⁻¹ * exp (a * |x| ^ k) := by
    rw [le_inv_mul_iff₀ ha]
    linarith [add_one_le_exp (a*|x|^k)]
  linarith

variable {p a b : ℝ} {m : ℕ}

/-- All nonnegative moments are finite, more generally any order strictly above −p. -/
theorem law_moments (hp : 2 < p) (ha : 0 < a) {r : ℝ} (hr : -p < r) :
    Integrable (fun x => |x|^r) (law p a) := by
  have hp₀ : 0 < p := by linarith
  rw [Layers.width_int_iff hp ha]
  have hi := Curv.wt_int hp₀ (Real.rpow_pos_of_pos ha (-p)) (by linarith : -1 < p-1+r)
  apply (hi.const_mul (p*Layers.c p*a^(-(p+1)))).congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  have hx₀ : 0 < x := hx
  rw [Curv.wt, Layers.d_power hp ha hx₀, abs_of_pos hx₀, Real.rpow_add hx₀]
  ring

theorem law_moment (hp : 2 < p) (ha : 0 < a) :
    Integrable (fun x => |x|) (law p a) := by
  simpa only [Real.rpow_one] using law_moments hp ha (by linarith : -p < 1)

def bodyLaw (p : ℝ) (d : Fin m → ℝ) := Measure.pi (fun i => law p (d i))

theorem body_finite (hp : 2 < p) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) :
    IsFiniteMeasure (bodyLaw p d) := by
  letI : ∀ i, IsFiniteMeasure (law p (d i)) := fun i => Layers.width_finite hp (hd i)
  unfold bodyLaw
  infer_instance

theorem lengths_int (hp : 2 < p) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) :
    Integrable (lengths Finset.univ) (bodyLaw p d) := by
  letI : ∀ i, IsFiniteMeasure (law p (d i)) := fun i => Layers.width_finite hp (hd i)
  exact Integrable.fintype_prod (μ := fun i => law p (d i)) (f := fun _ x => 2*|x|)
    (fun i => (law_moment hp (hd i)).const_mul _)

def assembly (m : ℕ) : ((Fin m → ℝ) × ℝ) ≃ᵐ (Option (Fin m) → ℝ) :=
  (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin m) => ℝ)).symm

theorem assembly_preserving (hp : 2 < p) (ha : 0 < a) (m : ℕ) :
    MeasurePreserving (assembly m)
      ((bodyLaw p (fun _ : Fin m => a)).prod (law p a)) (productLaw m p a) := by
  letI := Layers.width_finite hp ha
  exact ⟨(assembly m).measurable, Measure.pi_map_piOptionEquivProd
    (β := fun _ : Option (Fin m) => ℝ) (fun _ => law p a)⟩

theorem assembly_apply (x : (Fin m → ℝ) × ℝ) :
    assembly m x none = x.2 ∧ tailY (assembly m x) = x.1 := ⟨rfl,rfl⟩

theorem product_lengths (hp : 2 < p) (ha : 0 < a) (m : ℕ) (z : ℝ) :
    Integrable (fun x => (|z| + |x none|) * lengths Finset.univ (tailY x)) (productLaw m p a) := by
  letI := Layers.width_finite hp ha
  letI := body_finite hp (d := fun _ : Fin m => a) (fun _ => ha)
  rw [← (assembly_preserving hp ha m).integrable_comp_emb (assembly _).measurableEmbedding]
  have hi := (lengths_int hp (d := fun _ : Fin m => a) (fun _ => ha)).mul_prod
    ((integrable_const |z|).add (law_moment hp ha))
  refine hi.congr (Eventually.of_forall fun x => ?_)
  exact mul_comm _ _

end Lp.Width
end
