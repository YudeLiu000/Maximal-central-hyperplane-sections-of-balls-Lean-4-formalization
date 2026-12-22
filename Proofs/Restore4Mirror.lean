import FamilyShape
import Restore4Taylor

/-! The tail pairing uses Taylor expansion around the midpoint (manuscript lines 1030–1042).
All estimates below are on the half-axis where the original H agrees with its entire extension. -/
noncomputable section
open MeasureTheory Set Filter Real Topology

namespace Lp.Arc.Fourier
open LobeFamily

variable {q x y T : ℝ}

private theorem jet_nonnegative (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hp : ∀ t ∈ Icc 0 T, 0 ≤ profileSlope q t)
    (n : ℕ) (hx : x ∈ Icc 0 (T/2)) :
    0 ≤ familyJet q (n+1) x := by
  cases n with
  | zero =>
    rw [jet_one hq,D]
    exact mul_nonneg zero_le_two (hp _ ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  | succ n =>
    obtain ⟨R,hR,he,hf,hd⟩ := slope_first hq
    have hr := (sq_nonneg _).trans_lt hR
    have hT : T ≤ R := by
      by_contra! ht
      have hm : IsLocalMin (profileSlope q) R := by
        filter_upwards [Icc_mem_nhds hr ht] with z hz
        exact he.le.trans (hp z hz)
      exact hd.ne hm.deriv_eq_zero
    have hD : ∀ z ∈ Ico 0 (R/2), 0 < D q z :=
      fun z hz => mul_pos two_pos (hf _ ⟨mul_nonneg zero_le_two hz.1,by linarith [hz.2]⟩)
    have hx' : x ∈ Icc 0 (R/2) := ⟨hx.1,by linarith [hx.2]⟩
    have h := D_alternating hq (half_pos hr) hD n hx'
    rw [←jet_one hq,jet_iterated hq _ _ hx.1,←mul_assoc,←mul_pow,neg_mul_neg,
      one_mul,one_pow,one_mul,show 1+(n+1)=n+2 by omega] at h
    exact h.le

def oddTerm (q v d : ℝ) (j : ℕ) :=
  iteratedDerivWithin (2*j+1) (H q) (Ici 0) v * d^(2*j+1) / (2*j+1).factorial

theorem oddTerm_eq (hq : q ∈ Ioo (0:ℝ) (1/2)) {v : ℝ} (hv : 0 ≤ v) (d : ℝ) (j : ℕ) :
    oddTerm q v d j = -(d^(2*j+1) * familyJet q (2*j+1) v / (2*j+1).factorial) := by
  have h := jet_iterated hq (2*j+1) 0 hv
  rw [Nat.zero_add,show familyJet q 0 = H q from rfl] at h
  rw [oddTerm,h,pow_succ (-1:ℝ),pow_mul (-1:ℝ),neg_sq,one_pow]
  ring

theorem oddSummable (hq : q ∈ Ioo (0:ℝ) (1/2)) {v : ℝ} (hv : 0 ≤ v) (d : ℝ) :
    Summable (oddTerm q v d) := by
  have hi : Function.Injective (fun n : ℕ => 2*n+1) := by
    intro n m he
    dsimp only at he
    omega
  apply Summable.of_norm_bounded ((Real.summable_pow_div_factorial |d|).comp_injective hi)
  intro n
  rw [oddTerm_eq hq hv,norm_neg,norm_div,norm_mul,norm_pow,Real.norm_eq_abs d,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) ((jet_cont_bound hq _).2 v)) (by positivity)

private theorem odd_poly (hq : q ∈ Ioo (0:ℝ) (1/2)) {v : ℝ} (hv : 0 ≤ v)
    (d : ℝ) (n : ℕ) :
    polynomialH q (v+d) (2*n) v - polynomialH q (v-d) (2*n) v =
      2 * ∑ j ∈ Finset.range n, oddTerm q v d j := by
  simp only [polynomialH,show v-(v+d)=-d by ring,show v-(v-d)=d by ring]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    rw [Finset.sum_range_succ _ (2*n+1+1),Finset.sum_range_succ _ (2*n+1+1),
      Finset.sum_range_succ _ (2*n+1),Finset.sum_range_succ _ (2*n+1),
      Finset.sum_range_succ _ n,oddTerm_eq hq hv]
    have h₁ : (-d)^(2*n+1) = -(d^(2*n+1)) := by
      rw [pow_succ,pow_succ,pow_mul,pow_mul,neg_sq,mul_neg]
    have h₂ : (-d)^(2*n+1+1) = d^(2*n+1+1) := by rw [pow_succ (-d) (2*n+1),pow_succ d (2*n+1),h₁,neg_mul_neg]
    rw [h₂,h₁,neg_mul,neg_div]
    linarith only [ih]

theorem H_odd_series (hq : q ∈ Ioo (0:ℝ) (1/2)) {v d : ℝ} (hv : 0 ≤ v)
    (hd : d ∈ Icc 0 v) :
    H q (v+d) - H q (v-d) = 2 * ∑' j, oddTerm q v d j := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun (n : ℕ) => show n ≤ 2*n by omega) tendsto_id
  have h₁ := (poly_limit hq (add_nonneg hv hd.1) hv).comp ht
  have h₂ := (poly_limit hq (sub_nonneg.mpr hd.2) hv).comp ht
  apply tendsto_nhds_unique (h₁.sub h₂)
  apply (((oddSummable hq hv d).hasSum.tendsto_sum_nat).const_mul 2).congr'
  filter_upwards with n
  exact (odd_poly hq hv d n).symm

/-- Pair terms of the two Taylor polynomials.  The even terms coincide.
The odd terms decrease since the corresponding signed derivatives are nonnegative. -/
private theorem mid_taylor (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hp : ∀ t ∈ Icc 0 T, 0 ≤ profileSlope q t)
    {v d : ℝ} (hv : v ∈ Icc 0 (T/2)) (hd : d ∈ Icc 0 v) :
    H q (v+d) ≤ H q (v-d) := by
  apply sub_nonpos.mp
  rw [H_odd_series hq hv.1 hd]
  refine mul_nonpos_of_nonneg_of_nonpos zero_le_two (tsum_nonpos fun j => ?_)
  rw [oddTerm_eq hq hv.1]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (pow_nonneg hd.1 _)
    (jet_nonnegative hq hp (2*j) hv)) (Nat.cast_nonneg _))

theorem profile_reflect (hq : q ∈ Ioo (0:ℝ) (1/2))
    (hp : ∀ t ∈ Icc 0 T, 0 ≤ profileSlope q t)
    (hx : 0 ≤ x) (hy : x ≤ y) (hs : x+y ≤ 2*T) :
    profile q y ≤ profile q x := by
  have hv : (x+y)/4 ∈ Icc 0 (T/2) := ⟨by linarith,by linarith⟩
  have hd : (y-x)/4 ∈ Icc 0 ((x+y)/4) := ⟨by linarith,by linarith⟩
  have h := mid_taylor hq hp hv hd
  rw [H,H,show 2*((x+y)/4+(y-x)/4) = y by ring,
    show 2*((x+y)/4-(y-x)/4) = x by ring] at h
  exact h

end Lp.Arc.Fourier
end
#print axioms Lp.Arc.Fourier.profile_reflect

#print axioms Lp.Arc.Fourier.H_odd_series


