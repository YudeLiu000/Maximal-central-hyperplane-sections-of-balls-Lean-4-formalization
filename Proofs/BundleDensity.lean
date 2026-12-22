import SweepOrder
import ProfileDensity
import BlockCore

/-! Inserting the aggregate radial profile into the true derivative
kernel, after moving all small coordinates outside the blocks. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
variable {p a : ℝ} {n : ℕ}

theorem plus_act (p : ℝ) (ha : 0 < a) (H : ℝ → ℝ) :
    plus p a H = act (f p a) H := by
  funext x
  rw [plus_rewrite ha,← integral_sub_left_eq_self (fun y => f p a (y-x)*H y) volume x,act]
  apply integral_congr_ae
  filter_upwards with y
  rw [show x-y-x = -y by ring,f_even]

theorem density_of_bundles (hp : 2 < p)
    (h : ∀ l : List ℝ, Bundle p l → l ≠ [] → Realizes (sweep p l)) :
    DensityInput (n+2) p := by
  apply density_of_large_blocks hp
  intro a _ ha i j hij _ hs hlarge r hr
  obtain ⟨l,m,v,hl,hl',hv,he⟩ := split_offset hp ha hij hs hlarge
  obtain ⟨G,hG,hreal⟩ := h l hl hl'
  refine blocks_generated hp hr hv hG.cont hG.anti hG.convex hG.nonneg hG.vanish hG.integ ?_
  intro H hc C hb x
  have hH : TestControl H := ⟨hc,C,hb⟩
  letI := remainder_prob hp v
  rw [he H hH, hreal _ (offset_cont _ hc hb) C (offset_bound _ hb)]
  rfl

end Lp.Layers
end
#print axioms Lp.Layers.density_of_bundles
