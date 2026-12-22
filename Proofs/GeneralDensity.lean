import DensityLayer
import DensityKernel
import LogDerivative

/-!
## A rotated integral and a q-derivative for the Euclidean section volume

Any orthonormal coordinates on a hyperplane give the same normalization.
Use the exponential moments Z and Z₁ for the logarithmic derivative.
-/
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace
namespace Lp.Density


variable {m n : ℕ} {q : ℝ} (L : E n →ₗᵢ[ℝ] E m)

def Z (q : ℝ) := ∫ x, K L q x
def Z₁ (q : ℝ) := ∫ x, K₁ L q x

theorem Z_volume (hq : 0 < q) :
    Z L q = Gamma (1 + (n:ℝ)*q) * (volume {x | L x ∈ ballP m (1/q)}).toReal :=
  homogeneous_integral hq (A_meas L q) (A_nonneg L q) (A_smul L q)

theorem K_int (hq : q ∈ Ioo (0:ℝ) (1/2)) : Integrable (K L q) :=
  ((gaussian_int n).const_mul (exp ((m:ℝ)/2))).mono' (K_meas L q)
    (Eventually.of_forall (K_bound L hq))

theorem Z_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) : 0 < Z L q :=
  integral_exp_pos (f := fun x => -A L q x) (K_int L hq)

theorem Z_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Integrable (K₁ L q) ∧ HasDerivAt (Z L) (Z₁ L q) q := by
  have hb : 0 < q/2 := half_pos hq.1
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds (half_lt_self hq.1) hq.2)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K L) (F' := K₁ L)
    hε (Eventually.of_forall (K_meas L)) (K_int L hq) (K₁_meas L q) ?_
    ((gaussian_int n).const_mul ((m:ℝ)*17 / (q/2)^2 * exp ((m:ℝ)/2))) ?_
  · exact Eventually.of_forall fun x _ ht => K₁_bound L hb (he ht) x
  · exact Eventually.of_forall fun x _ ht => K_deriv L (hb.trans (he ht).1) x

theorem log_Z_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (fun s => log (Z L s)) (Z₁ L q / Z L q) q :=
  (Z_deriv L hq).2.log (Z_pos L hq).ne'

/-- Every nonzero normal admits orthonormal coordinates on its kernel. -/
def frame (a : E (n+1)) (ha : a ≠ 0) : E n ≃ₗᵢ[ℝ] plane a := by
  haveI : Fact (Module.finrank ℝ (E (n+1)) = n+1) := ⟨by simp [E]⟩
  have hd : Module.finrank ℝ (plane a) = n := by
    have he : plane a = (Submodule.span ℝ {a})ᗮ := by
      ext x
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.symm
    rw [he]
    exact Submodule.finrank_orthogonal_span_singleton ha
  exact ((stdOrthonormalBasis ℝ (plane a)).reindex (finCongr hd)).repr.symm

variable {a : E (n+1)} (e : E n ≃ₗᵢ[ℝ] plane a)

def embed : E n →ₗᵢ[ℝ] E (n+1) :=
  (plane a).subtypeₗᵢ.comp e.toLinearIsometry

theorem Z_section (hq : 0 < q) :
    Z (embed e) q = Gamma (1 + (n:ℝ)*q) * sectionVol (1/q) a := by
  rw [Z_volume _ hq, sectionVol]
  exact congrArg (fun t : ENNReal => Gamma (1 + (n:ℝ)*q) * t.toReal)
    (measure_change e.toMeasurableEquiv e.measurePreserving
      {x : plane a | (x : E (n+1)) ∈ ballP (n+1) (1/q)})

include e in
theorem section_integral (hq : 0 < q) :
    sectionVol (1/q) a = Z (embed e) q / Gamma (1 + (n:ℝ)*q) := by
  rw [Z_section e hq, mul_div_cancel_left₀ _ (Real.Gamma_pos_of_pos (by positivity)).ne']

theorem section_pos (a : E (n+1)) (ha : a ≠ 0) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    0 < sectionVol (1/q) a := by
  have hq₀ := hq.1
  rw [section_integral (frame a ha) hq₀]
  exact div_pos (Z_pos _ hq) (Real.Gamma_pos_of_pos (by positivity))

theorem log_section_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (fun s => log (sectionVol (1/s) a))
      (Z₁ (embed e) q / Z (embed e) q -
        LogDerivative.psi (1 + (n:ℝ)*q) * (n:ℝ)) q := by
  have hq₀ := hq.1
  have hΓ : HasDerivAt (fun s => log (Gamma (1 + (n:ℝ)*s)))
      (LogDerivative.psi (1 + (n:ℝ)*q) * (n:ℝ)) q := by
    simpa only [mul_one, Function.comp_def] using
      (LogDerivative.psi_deriv (by positivity : 0 < 1 + (n:ℝ)*q)).comp q
        (((hasDerivAt_id' q).const_mul (n:ℝ)).const_add 1)
  apply ((log_Z_deriv (embed e) hq).sub hΓ).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hq.1 hq.2] with s hs
  have hs₀ := hs.1
  rw [section_integral e hs₀, Real.log_div (Z_pos _ hs).ne'
    (Real.Gamma_pos_of_pos (by positivity)).ne']
  rfl

theorem of_log_deriv {f : ℝ → ℝ} {b : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hf : ∀ s ∈ Ioo (0:ℝ) (1/2), 0 < f s)
    (hd : HasDerivAt (fun s => log (f s)) b q) : HasDerivAt f (f q * b) q := by
  have he := hd.exp
  change HasDerivAt (fun x => exp (log (f x))) (exp (log (f q)) * b) q at he
  rw [Real.exp_log (hf q hq)] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hq.1 hq.2] with s hs
  exact (Real.exp_log (hf s hs)).symm

theorem section_deriv (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (fun s => sectionVol (1/s) a)
      (sectionVol (1/q) a * (Z₁ (embed e) q / Z (embed e) q -
        LogDerivative.psi (1 + (n:ℝ)*q) * (n:ℝ))) q := by
  refine of_log_deriv hq (fun s hs => ?_) (log_section_deriv e hq)
  have hs₀ := hs.1
  rw [section_integral e hs₀]
  exact div_pos (Z_pos _ hs) (Real.Gamma_pos_of_pos (by positivity))

end Lp.Density
end
