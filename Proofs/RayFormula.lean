import MaximalSections
import WidthComparison
import Kernel

/-! Recover the sign of the derivative from the paired integral, then
pass to pointwise limits and radial mixtures. The differentiated density
identity for each smooth approximation remains an explicit obligation. -/
noncomputable section
open Set Filter Real MeasureTheory Topology
namespace Lp.Width

def rho (p a u : ℝ) :=
  p / (2 * Real.Gamma (1+1/p)) * a ^ (-(p+1)) * u ^ (p-1) * Real.exp (-(a^(-p)) * u^p)

def law (p a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun u => ENNReal.ofReal (rho p a u)

def ratio (p a d u : ℝ) := (a/d)^(p+1) * Real.exp (-(d^(-p)-a^(-p))*u^p)

variable {p a d r c : ℝ}

theorem ratio_pos (ha : 0 < a) (hd : 0 < d) (p u : ℝ) : 0 < ratio p a d u := by
  unfold ratio
  positivity

theorem ratio_anti (hp : 2 < p) (hd : 0 < d) (hda : d ≤ a) :
    AntitoneOn (ratio p a d) (Ioi 0) := by
  have hp' : 0 ≤ p := by linarith
  have ha := hd.trans_le hda
  have hle : a^(-p) ≤ d^(-p) := by
    rw [Real.rpow_neg ha.le,Real.rpow_neg hd.le]
    simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hd p)
      (Real.rpow_le_rpow hd.le hda hp')
  intro x hx y _ hxy
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (div_nonneg ha.le hd.le) _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Real.rpow_le_rpow (le_of_lt hx) hxy hp') (neg_nonpos.mpr (sub_nonneg.mpr hle)))

theorem law_positive (p a : ℝ) : ∀ᵐ x ∂(law p a), 0 < x :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

def productLaw (m : ℕ) (p a : ℝ) := Measure.pi fun _ : Option (Fin m) => law p a

/-- Width-integral identity in the manuscript at product r and larger
coordinate a. Here α = a, β = r/a and the remaining singles have scales d. -/
def WidthFormula (p r a : ℝ) (m : ℕ) (d : Fin m → ℝ) (F : ℝ → ℝ) (D : ℝ) : Prop :=
  let B := ratio p a (r/a)
  let U := fun i => ratio p a (d i)
  let ν := law p a
  let μ := productLaw m p a
  let s := (Finset.univ : Finset (Fin m))
  SigmaFinite ν ∧
  (∀ z : ℝ, 0 < z →
    Integrable (charge s F B U z) μ ∧ Integrable (contribution s F B U z) μ ∧
    ∀ i ∈ s, Integrable (loss s F B U z i) μ) ∧
  -(Real.pi * a) * D = ∫ z, ∫ x, contribution s F B U z x ∂μ ∂ν

theorem WidthFormula.sign (hp : 2 < p) (hr : 0 < r) (ha : 0 < a) (hs : r < a^2)
    {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 < d i ∧ d i ≤ a)
    {R C D : ℝ} {k : ℕ} (hR : 0 < R) (hC : 0 < C) (hk : 2 ≤ k) (he : Even k)
    (h : WidthFormula p r a m d (radialMarginal R C k) D) : D ≤ 0 := by
  obtain ⟨hf,hi,heq⟩ := h
  letI : SigmaFinite (law p a) := hf
  have hb := div_pos hr ha
  have hba : r/a ≤ a := (div_le_iff₀ ha).mpr (by nlinarith)
  have hpos : ∀ᵐ x ∂(productLaw m p a), ∀ i, 0 < x i := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Option (Fin m) => law p a) (i := i)).eventually
      (law_positive p a)
  have hnonneg : 0 ≤ -(Real.pi * a) * D := by
    rw [heq]
    apply integral_nonneg_of_ae
    filter_upwards [law_positive p a] with z hz
    obtain ⟨hA,hD,hL⟩ := hi z hz
    exact width_integral_nonneg (law p a) hR hC hk he hz (ratio_anti hp hb hba)
      (fun i _ u _ => (ratio_pos ha (hd i).1 p u).le)
      (fun i _ => ratio_anti hp (hd i).1 (hd i).2) hpos hA hD hL
  by_contra! hd'
  exact hnonneg.not_gt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos Real.pi_pos ha)) hd')

end Lp.Width
end
