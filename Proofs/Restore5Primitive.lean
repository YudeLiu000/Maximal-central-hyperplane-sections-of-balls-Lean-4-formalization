import Restore5Regular

/-! Initial copy, lines 1372–1379. Absolute continuity in the integral
characterization: on every finite subinterval of the nonnegative axis
the derivative is integrable and recovers the increment. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace Lp.Overlap.Manuscript
variable {q x a b' t r : ℝ} {f : ℝ → ℝ}

def Recovers (f : ℝ → ℝ) (x y : ℝ) : Prop :=
  IntervalIntegrable (deriv f) volume x y ∧ (∫ z in x..y, deriv f z) = f y - f x

theorem Recovers.add {y z : ℝ} (h : Recovers f x y) (k : Recovers f y z) :
    Recovers f x z := by
  refine ⟨h.1.trans k.1,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h.1 k.1,h.2,k.2]
  ring

theorem Recovers.rev {y : ℝ} (h : Recovers f x y) : Recovers f y x :=
  ⟨h.1.symm,by rw [intervalIntegral.integral_symm,h.2,neg_sub]⟩

private theorem recovers_mono (hf : Continuous f) (hab : a ≤ b')
    (hd : ∀ z ∈ Ioo a b', DifferentiableAt ℝ f z)
    (hs : (∀ z ∈ Ioo a b', 0 ≤ deriv f z) ∨ (∀ z ∈ Ioo a b', deriv f z ≤ 0)) :
    Recovers f a b' := by
  have hi : IntervalIntegrable (deriv f) volume a b' := by
    rcases hs with h|h
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (intervalIntegral.integrableOn_deriv_of_nonneg hf.continuousOn
          (fun _ hz => (hd _ hz).hasDerivAt) h)
    have hh : IntegrableOn (-(deriv f)) (Ioc a b') volume :=
      intervalIntegral.integrableOn_deriv_of_nonneg (g := -f) (g' := -(deriv f))
        hf.neg.continuousOn (fun _ hz => (hd _ hz).hasDerivAt.neg)
        (fun z hz => neg_nonneg.mpr (h z hz))
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    have hn : IntegrableOn (-(-(deriv f))) (Ioc a b') volume := hh.neg
    rw [neg_neg] at hn
    exact hn
  exact ⟨hi,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf.continuousOn
    (fun _ hz => (hd _ hz).hasDerivAt) hi⟩

private theorem recovers_zero (hf : Continuous f) (hab : a ≤ b')
    (h : ∀ z, a ≤ z → f z = 0) : Recovers f a b' := by
  have hd {u : ℝ} (hu : u ∈ Ioo a b') : HasDerivAt f 0 u := by
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hu.1] with v hv using h v (show a < v from hv).le
  exact recovers_mono hf hab (fun _ hu => (hd hu).differentiableAt)
    (.inl fun _ hu => (hd hu).deriv.ge)

theorem N_AC (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    Recovers (N q) r t := by
  have hq' : q < 1 := by linarith [hq.2]
  have hc := N_cont hq.1 hq'
  have hfirst (u) (hu : 0 ≤ u) (hb : u ≤ b q) : Recovers (N q) 0 u := by
    refine recovers_mono hc hu ?_ (.inr ?_)
    · intro z hz
      by_cases h : z = 1
      · subst z; exact (N_at_one hq).differentiableAt
      exact ((branches_C1 hq).1.differentiableOn le_rfl).differentiableAt
        ((regular_open q).mem_nhds ⟨hz.1,h,(hz.2.trans_le hb).ne⟩)
    · exact fun _ hz => (N_deriv_neg hq ⟨hz.1,hz.2.trans_le hb⟩).le
  have h (u) (hu : 0 ≤ u) : Recovers (N q) 0 u := by
    rcases le_total u (b q) with h|h
    · exact hfirst u hu h
    exact (hfirst _ (zero_lt_one.trans (b_gt hq')).le le_rfl).add
      (recovers_zero hc h (fun _ hx => (vanish hq.1 hq' hx).2))
  exact (h r hr).rev.add (h t ht)

theorem L_AC (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    Recovers (L q) r t := by
  have hq' : q < 1 := by linarith [hq.2]
  have hc := L_cont hq.1 hq'
  have hfirst (u) (hu : 0 ≤ u) (hb : u ≤ 1) : Recovers (L q) 0 u :=
    recovers_mono hc hu (fun _ hz =>
      ((branches_C1 hq).2.differentiableOn le_rfl).differentiableAt
        ((regular_open q).mem_nhds ⟨hz.1,(hz.2.trans_le hb).ne,
          ((hz.2.trans_le hb).trans (b_gt hq')).ne⟩))
      (.inl fun _ hz => (inverse_slope hq ⟨hz.1,hz.2.trans_le hb⟩).2.1.le)
  have hlast (u) (hu : 1 ≤ u) (hb : u ≤ b q) : Recovers (L q) 0 u :=
    (hfirst _ zero_le_one le_rfl).add (recovers_mono hc hu
      (fun _ hz => ((branches_C1 hq).2.differentiableOn le_rfl).differentiableAt
        ((regular_open q).mem_nhds ⟨zero_lt_one.trans hz.1,hz.1.ne',(hz.2.trans_le hb).ne⟩))
      (.inr fun _ hz => (right_slope hq ⟨hz.1,hz.2.trans_le hb⟩).2.le))
  have h (u) (hu : 0 ≤ u) : Recovers (L q) 0 u := by
    rcases le_total u 1 with h|h
    · exact hfirst u hu h
    rcases le_total u (b q) with h'|h'
    · exact hlast u h h'
    exact (hlast _ (b_gt hq').le le_rfl).add
      (recovers_zero hc h' (fun _ hx => (vanish hq.1 hq' hx).1))
  exact (h r hr).rev.add (h t ht)

end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.N_AC
#print axioms Lp.Overlap.Manuscript.L_AC
