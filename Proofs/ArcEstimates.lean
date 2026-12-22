import ArcRegular

/-! The remaining estimates in Sections 4 and 5, excluding the geometry,
stationarity and monotonicity on the last part of the arc. -/
noncomputable section
open Set Real MeasureTheory
namespace Lp.Arc

structure ChordEstimates (n : ℕ) (A : ℝ → ℝ) (m θ C : ℝ)
    (P R B J : ℝ → ℝ) : Prop where
  dim : m = (n : ℝ) - 2
  moment : θ ∈ Ioo (0 : ℝ) (2/5)
  norm_pos : 0 < C
  split : ∀ s ∈ Icc (0 : ℝ) 1, C * A s = P s + R s
  majorant : ∀ s ∈ Ioo (0 : ℝ) 1, P s ≤ B (coord m θ s)
  left : B (coord m θ 0) = P 0
  right : B (coord m θ 1) = P 1
  convex : StrictConvexOn ℝ (Icc (coord m θ 1) (coord m θ 0)) B
  tail_pos : 0 < R 0
  tail : ∀ s ∈ Ioo (0 : ℝ) 1, n = 4 ∨ s ≤ 1 / 2 → TailData n s (weight m θ s) R (J s)

structure OverlapIntegrals (A : ℝ → ℝ) (p : ℝ) (U V C : ℝ → ℝ) : Prop where
  prefactor : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < C t
  smooth : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ C t
  repr : ∀ t ∈ Ioc (0 : ℝ) 1, deriv (normalized A) t = C t * weighted p U V 3 t
  integrable : IntegrableOn (density p U V) (Ioi 0)


def Estimates (n : ℕ) (p : ℝ) : Prop :=
  let A := fun s => sectionVol p (arc n s)
  if n = 3 then
    ∃ U V C : ℝ → ℝ, OverlapData U V ((2:ℝ) ^ (1-1/p)) ∧ OverlapIntegrals A p U V C
  else
    ∃ (m θ C : ℝ) (P R B J : ℝ → ℝ), ChordEstimates n A m θ C P R B J

theorem Estimates.arc_inputs {n : ℕ} {p : ℝ} (h : Estimates n p)
    (hn : 3 ≤ n) (hp : 2 < p) (hd : DensityInput n p) :
    ArcInputs n p (fun s => sectionVol p (arc n s)) := by
  unfold ArcInputs
  unfold Estimates at h
  dsimp only at h
  split
  · rename_i h₃
    rw [if_pos h₃] at h
    obtain ⟨U,V,C,h₁,h₂⟩ := h
    exact ⟨U,V,C,h₁,hp,norm_pos n hp,cont hn hp,stationary hn hp,
      h₂.prefactor,h₂.smooth,h₂.repr,h₂.integrable⟩
  · rename_i h₃
    rw [if_neg h₃] at h
    obtain ⟨m,θ,C,P,R,B,J,hF⟩ := h
    exact ⟨m,θ,C,P,R,B,J,hF.dim,hF.moment,hF.norm_pos,hF.split,hF.majorant,
      hF.left,hF.right,hF.convex,hF.tail_pos,hF.tail,fun hn' => increase hn' hp hd⟩

end Lp.Arc
end
