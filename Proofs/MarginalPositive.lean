import MarginalLaw

/-! Strict positivity of the kernel even when the independent radial
marginal is unbounded at zero or vanishes outside a compact interval. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers
namespace RadialMarginal
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {G H : ℝ → ℝ} {x p a b : ℝ}

omit [IsProbabilityMeasure ν] in
theorem kernel_nn (h : RadialMarginal ν G)
    (ho : ∀ y, H (-y) = -H y) (ht : ∀ y, 0 < y → 0 < H y) (hx : 0 < x) :
    ∀ᵐ y : ℝ, 0 ≤ G ((x-y)^2)*H y + G ((x - -y)^2)*H (-y) := by
  have he (y : ℝ) (hy : 0 < y) (hy' : y ≠ x) :
      0 ≤ G ((x-y)^2)*H y + G ((x - -y)^2)*H (-y) := by
    rw [ho,mul_neg,← sub_eq_add_neg,← sub_mul,sub_neg_eq_add]
    exact mul_nonneg (sub_nonneg.mpr (h.anti (sq_pos_of_ne_zero (sub_ne_zero.mpr hy'.symm))
      (by positivity : 0 < (x+y)^2) (by nlinarith))) (ht y hy).le
  filter_upwards [away x,away (-x),away 0] with y hy hy' hy₀
  rcases lt_or_gt_of_ne hy₀ with h|h
  · rw [add_comm]
    simpa only [neg_neg] using he (-y) (neg_pos.mpr h) (by intro heq; apply hy'; linarith)
  exact he y h hy

theorem kernel_pos (h : RadialMarginal ν G) (hc : TestControl H)
    (ho : ∀ y, H (-y) = -H y) (ht : ∀ y, 0 < y → 0 < H y) (hx : 0 < x) :
    0 < ∫ u, G (u^2) * H (x-u) := by
  let F := fun y => G ((x-y)^2)*H y
  have hcont := hc.cont
  obtain ⟨B,hB⟩ := hc.bounded
  have hi : Integrable F := by
    have h₀ := h.integ.comp_sub_left x
    refine (h₀.norm.mul_const B).mono'
      (h₀.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    filter_upwards with y
    unfold F
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _)
  obtain ⟨t,ht₀,hlt⟩ := h.drop hx
  have hp : 0 < ∫ y, F y + F (-y) := by
    apply (integral_pos_iff_support_of_nonneg_ae (h.kernel_nn ho ht hx)
      (hi.add hi.comp_neg)).mpr
    have h₁ (y : ℝ) (hy : x-y ≠ 0) : ContinuousAt F y :=
      ((h.cont (sq_pos_of_ne_zero hy)).comp (f := fun u => (x-u)^2) (by fun_prop)).mul
        hcont.continuousAt
    have h₂ : ContinuousAt (fun y => F y + F (-y)) (x+t) :=
      (h₁ _ (by linarith)).add ((h₁ _ (by linarith)).comp (f := fun y => -y) (by fun_prop))
    have h₃ : 0 < F (x+t) + F (-(x+t)) := by
      unfold F
      rw [ho,mul_neg,← sub_eq_add_neg,← sub_mul,show x-(x+t) = -t by ring,neg_sq,
        show x- -(x+t) = 2*x+t by ring]
      exact mul_pos (sub_pos.mpr hlt) (ht _ (add_pos hx ht₀))
    have hh : Function.support (fun y => F y + F (-y)) ∈ 𝓝 (x+t) :=
      (h₂.eventually (lt_mem_nhds h₃)).mono fun _ hy => hy.ne'
    obtain ⟨s,hs,hs',hs₀⟩ := mem_nhds_iff.mp hh
    exact (hs'.measure_pos volume ⟨_,hs₀⟩).trans_le (measure_mono hs)
  rw [integral_add hi hi.comp_neg,integral_neg_eq_self] at hp
  rw [← integral_sub_left_eq_self _ volume x]
  simp_rw [sub_sub_cancel]
  change 0 < ∫ y, F y
  linarith

theorem K_positive (h : RadialMarginal ν G) (hp : 2 < p)
    {m : ℕ} {v : Fin m → ℝ} (hv : ∀ i, 0 ≤ v i) (ha : 0 < a) (hb : 0 < b) :
    0 < K p (addLaw ν (remainder p v)) a b := by
  letI := remainder_prob hp v
  have hc : TestControl (d p b) := ⟨d_cont hp b,_,d_norm hp b⟩
  obtain ⟨ho,ht⟩ := offset_sign hp hb v hv
  have ho' (y : ℝ) : offset (addLaw ν (remainder p v)) (d p b) (-y) =
      -offset (addLaw ν (remainder p v)) (d p b) y := by
    rw [h.offset_law _ hc,h.offset_law _ hc,← integral_neg_eq_self,← integral_neg]
    simp_rw [neg_sq,show ∀ z : ℝ, -y - -z = -(y-z) by intro z; ring,ho,mul_neg]
  refine pair_positive _ _ (d_cont hp a) (offset_cont _ (d_cont hp b) (d_norm hp b))
    (d_int hp ha) (offset_bound _ (d_norm hp b)) ?_ ho' ?_
  · intro y hy
    rw [d_odd]
    exact neg_lt_self (d_pos hp ha hy)
  intro y hy
  rw [h.offset_law _ hc]
  exact h.kernel_pos (hc.shifted _) ho ht hy

end RadialMarginal
end Lp.Layers
end
