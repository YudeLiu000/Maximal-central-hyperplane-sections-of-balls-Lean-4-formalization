import WidthMeans

/-! Lemma 3.6 (two widths). All derivatives in this statement are
derivatives of the actual interval convolutions of the radial marginal.
The index set may be empty, and the family of widths may have repetitions. -/
noncomputable section
namespace Lp.Width
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {y : ι → ℝ}
  {R c v w z : ℝ} {k : ℕ}

def widths (s : Finset ι) (y : ι → ℝ) := s.toList.map y

theorem widths_erase (y : ι → ℝ) {i : ι} (hi : i ∈ s) :
    (widths s y).Perm (y i :: widths (s.erase i) y) := by
  have hp := Finset.toList_insert (Finset.notMem_erase i s)
  rw [Finset.insert_erase hi] at hp
  exact hp.map y

omit [DecidableEq ι] in
theorem widths_forall {P : ℝ → Prop} (h : ∀ i ∈ s, P (y i)) :
    ∀ x ∈ widths s y, P x := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact h i (Finset.mem_toList.mp hi)

def partW (f : ℝ → ℝ) (w z : ℝ) (ys : List ℝ) :=
  deriv (fun u => originH f (u :: z :: ys)) w

def partZ (f : ℝ → ℝ) (w z : ℝ) (ys : List ℝ) :=
  deriv (fun u => originH f (w :: u :: ys)) z

def partY (f : ℝ → ℝ) (w z : ℝ) (s : Finset ι) (y : ι → ℝ) (i : ι) :=
  deriv (fun u => originH f (u :: w :: z :: widths (s.erase i) y)) (y i)

def meanYW (f : ℝ → ℝ) (w z : ℝ) (s : Finset ι) (y : ι → ℝ) (i : ι) :=
  widthMean (boxes (widths (s.erase i) y) f) (y i) w z

theorem perm_third (a b : ℝ) {ys ts : List ℝ} (h : ys.Perm (v :: ts)) :
    (a :: b :: ys).Perm (v :: a :: b :: ts) :=
  ((h.cons b).cons a).trans (((List.Perm.swap v b ts).cons a).trans
    (List.Perm.swap v a (b :: ts)))

theorem parts_permute {f : ℝ → ℝ} (hf : Continuous f)
    {ys ts : List ℝ} (h : ys.Perm (v :: ts)) (w z : ℝ) :
    partW f w z ys = deriv (fun u => originH f (v :: u :: z :: ts)) w ∧
    partZ f w z ys = deriv (fun u => originH f (v :: w :: u :: ts)) z := by
  unfold partW partZ
  rw [funext (fun u => originH_perm hf (perm_third u z h)),
      funext (fun u => originH_perm hf (perm_third w u h))]
  exact ⟨rfl,rfl⟩

/-- If the w derivative is negative, w exceeds every remaining width.
This is also used when the outer integral is symmetrized. -/
theorem partW_neg_dominates (hR : 0 < R) (hc : 0 < c) (hk : 2 ≤ k) (he : Even k)
    (hz : 0 < z) (hw : 0 < w) (hp : ∀ i ∈ s, 0 < y i)
    (hneg : partW (radialMarginal R c k) w z (widths s y) < 0) :
    ∀ i ∈ s, y i < w := by
  intro i hi
  by_contra! hle
  have ht : ∀ u ∈ widths (s.erase i) y, 0 < u :=
    widths_forall fun j hj => hp j (Finset.mem_of_mem_erase hj)
  have hm : ∀ u ∈ z :: widths (s.erase i) y, 0 < u := List.forall_mem_cons.mpr ⟨hz,ht⟩
  apply hneg.not_ge
  exact radial_partial_nonneg hR hc hk he hm hw.le (hp i hi) hle
    (widths := fun u => u :: z :: widths s y)
    (fun u => (((widths_erase y hi).cons z).trans (List.Perm.swap _ _ _)).cons u)

theorem two_width_inequality (hR : 0 < R) (hc : 0 < c) (hk : 2 ≤ k) (he : Even k)
    (hz : 0 < z) (hw : z < w) (hp : ∀ i ∈ s, 0 < y i) :
    let f := radialMarginal R c k
    let Hw := partW f w z (widths s y)
    let Hz := partZ f w z (widths s y)
    w * max (-Hw) 0 - (∑ i ∈ s, meanYW f w z s y i * max (-partY f w z s y i) 0)
      ≤ z * Hz - w * Hw := by
  let f := radialMarginal R c k
  let Hw := partW f w z (widths s y)
  let Hz := partZ f w z (widths s y)
  let loss (i : ι) := meanYW f w z s y i * max (-partY f w z s y i) 0
  change w * max (-Hw) 0 - (∑ i ∈ s, loss i) ≤ z * Hz - w * Hw
  have hp' (i : ι) : ∀ x ∈ widths (s.erase i) y, 0 < x :=
    widths_forall fun j hj => hp j (Finset.mem_of_mem_erase hj)
  have hn (i : ι) (hi : i ∈ s) : 0 ≤ loss i :=
    mul_nonneg (widthMean_nonneg (radial_profile hR hc hk he (hp' i))
      (hz.trans hw) hz (hp i hi)) (le_max_right _ _)
  have hZ : 0 ≤ Hz := radial_partial_nonneg hR hc hk he (widths_forall hp)
    hz.le (hz.trans hw) hw.le (widths := fun u => w :: u :: widths s y)
    (fun _ => List.Perm.swap _ _ _)
  rcases lt_or_ge Hw 0 with hneg | hpos
  · rw [max_eq_left (neg_nonneg.mpr hneg.le)]
    linarith only [Finset.sum_nonneg hn,mul_nonneg hz.le hZ]
  rcases s.eq_empty_or_nonempty with h0 | h0
  · subst s
    simpa [Hw,Hz,widths,partW,partZ,f] using two_widths_transfer hR hc hk he hz hw
  obtain ⟨i,hi,hmax⟩ := s.exists_max_image y h0
  have hub : ∀ x ∈ widths (s.erase i) y, x ≤ y i :=
    widths_forall fun j hj => hmax j (Finset.mem_of_mem_erase hj)
  have hin := radial_largest hR hc hk he (hp' i) hub hz hw (hp i hi)
  obtain ⟨heW,heZ⟩ := parts_permute (radial_smooth hR hk he c).cont (widths_erase y hi) w z
  have hD : -(loss i) ≤ z * Hz - w * Hw := by
    unfold Hz Hw f
    rw [heW,heZ]
    exact hin
  rw [max_eq_right (neg_nonpos.mpr hpos),mul_zero,zero_sub]
  exact (neg_le_neg (Finset.single_le_sum hn hi)).trans hD

end Lp.Width
end
#print axioms Lp.Width.two_width_inequality
