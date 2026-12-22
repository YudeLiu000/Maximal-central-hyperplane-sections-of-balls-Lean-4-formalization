import SpaceAxis

noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Space
variable {g : ℝ → ℝ} {F : E 3 → ℝ}

theorem translate_int (t : ℝ) :
    IntegrableOn (fun u => g (t+u)) (Ioi 0) ↔ IntegrableOn g (Ioi t) := by
  have he : (fun x => t+x) ⁻¹' Ioi t = Ioi (0:ℝ) := by ext; simp
  have h := (measurePreserving_add_left volume t).integrableOn_comp_preimage
    (s := Ioi t) (f := g) (Homeomorph.addLeft t).measurableEmbedding
  rw [he] at h
  exact h

theorem translate_tail (t : ℝ) : (∫ u in Ioi (0:ℝ), g (t+u)) = ∫ u in Ioi t, g u := by
  have he : (fun x => t+x) ⁻¹' Ioi t = Ioi (0:ℝ) := by ext; simp
  rw [← he]
  exact (measurePreserving_add_left volume t).setIntegral_preimage_emb
    (Homeomorph.addLeft t).measurableEmbedding g _

def marginal (F : E 3 → ℝ) (t : ℝ) := ∫ y, F (pt t y)
def kernel (F : E 3 → ℝ) (x : ℝ) := F (pt (√x) 0)

def IsRadial (F : E 3 → ℝ) : Prop := ∀ u v, ‖u‖ = ‖v‖ → F u = F v

theorem radial_kernel (hr : IsRadial F) (x : E 3) : F x = kernel F (‖x‖^2) := by
  apply hr
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [pt_norm,Real.sq_sqrt (sq_nonneg _),norm_zero]
  ring

theorem projection_int (hr : IsRadial F) (t : ℝ) :
    Integrable (fun y => F (pt t y)) ↔ IntegrableOn (kernel F) (Ioi (t^2)) := by
  rw [← translate_int,← plane_int]
  simp_rw [radial_kernel hr (pt t _),pt_norm]

theorem projection (hr : IsRadial F) (t : ℝ) :
    marginal F t = π * ∫ y in Ioi (t^2), kernel F y := by
  rw [marginal,← translate_tail,← plane_integral]
  simp_rw [radial_kernel hr (pt t _),pt_norm]

theorem kernel_cont (hc : Continuous F) : Continuous (kernel F) :=
  hc.comp (pt_cont.comp (continuous_sqrt.prodMk continuous_const))

end Lp.Space
end
