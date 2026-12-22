import TripleConvex
import PairSpec

noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Layers

structure SquareProfile (G : ℝ → ℝ) : Prop where
  cont : Continuous G
  anti : AntitoneOn G (Ici 0)
  convex : ConvexOn ℝ (Ici 0) G
  strict : StrictConvexOn ℝ (Ici 0) G
  nonneg : ∀ y, 0 ≤ y → 0 ≤ G y
  vanish : Tendsto G atTop (𝓝 0)
  integ : Integrable (fun x : ℝ => G (x^2))
  bound : ∃ C : ℝ, ∀ x : ℝ, ‖G (x^2)‖ ≤ C

def act (F H : ℝ → ℝ) (x : ℝ) := ∫ y, F y * H (x-y)
def Realizes (T : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∃ G, SquareProfile G ∧ ∀ H : ℝ → ℝ, Continuous H → ∀ B : ℝ, (∀ x, ‖H x‖ ≤ B) →
    T H = act (fun x => G (x^2)) H

structure Nice (F : ℝ → ℝ) : Prop where
  cont : Continuous F
  even : ∀ x, F (-x) = F x
  nonneg : ∀ x, 0 ≤ F x
  vanish : Tendsto F atTop (𝓝 0)
  integ : Integrable F
  bound : ∃ C, ∀ x, ‖F x‖ ≤ C

variable {p a : ℝ} {F H G : ℝ → ℝ}

theorem Nice.abs (h : Nice F) (x : ℝ) : F |x| = F x := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  rw [abs_of_nonpos hx,h.even]

theorem antitone_from_limit (h : ConvexOn ℝ (Ici 0) G) (hn : ∀ y, 0 ≤ y → 0 ≤ G y)
    (ht : Tendsto G atTop (𝓝 0)) : AntitoneOn G (Ici 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|hlt
  · exact le_rfl
  by_contra! he
  obtain ⟨z,hz,hz'⟩ := ((eventually_gt_atTop y).and
    (ht.eventually (gt_mem_nhds ((hn x hx).trans_lt he)))).exists
  have hz₀ : 0 ≤ z := (show 0 ≤ y from hy).trans hz.le
  have hz₁ : G z < G y := hz'
  have hd := sub_pos.mpr (hlt.trans hz)
  have ha := div_pos (sub_pos.mpr hz) hd
  have hb := div_pos (sub_pos.mpr hlt) hd
  have hh : (z-y)/(z-x)+(y-x)/(z-x)=1 := by field_simp;ring
  have h1 := h.2 hx (show z ∈ Ici (0:ℝ) from hz₀) ha.le hb.le hh
  simp only [smul_eq_mul,show (z-y)/(z-x)*x+(y-x)/(z-x)*z=y by field_simp;ring] at h1
  have h2 := add_lt_add (mul_lt_mul_of_pos_left he ha) (mul_lt_mul_of_pos_left hz₁ hb)
  rw [← add_mul,hh,one_mul] at h2
  exact h2.not_ge h1

theorem of_nice (h : Nice F) (hv : StrictConvexOn ℝ (Ici 0) (fun y => F (√y))) :
    SquareProfile (fun y => F (√y)) := by
  have hs : Tendsto Real.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b^2)] with x hx
    exact (le_abs_self b).trans ((Real.sqrt_sq_eq_abs b) ▸ Real.sqrt_le_sqrt hx)
  have ht := h.vanish.comp hs
  refine ⟨h.cont.comp continuous_sqrt,antitone_from_limit hv.convexOn (fun _ _ => h.nonneg _) ht,
    hv.convexOn,hv,fun _ _ => h.nonneg _,ht,?_,?_⟩
  · simp_rw [Real.sqrt_sq_eq_abs,h.abs]
    exact h.integ
  · exact h.bound.imp (fun _ hc x => hc _)

theorem f_nice (hp : 2 < p) (ha : 0 < a) : Nice (f p a) := by
  have hd (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) := f_deriv hp a x
  have hi : IntegrableOn (fun x => -d p a x) (Ioi 0) := (d_int hp ha).neg.integrableOn
  exact ⟨f_cont hp a,f_even p a,fun _ => (f_pos hp ha _).le,
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd hi (f_int hp ha).integrableOn,
    f_int hp ha,Layers.c p/a,fun x => by rw [Real.norm_of_nonneg (f_pos hp ha _).le];exact f_le hp ha x⟩

end Lp.Layers
end
