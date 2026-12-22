import Restore4Window
import ManuscriptEnvelope
import ZeroComparison
import ChordFamily

/-! # The main and tail estimates of Section 4 for every dimension at least four -/
noncomputable section
open Set Real
namespace Lp.Arc.Fourier
variable {q : ℝ}

/-- Image of [0,1/2] under the reciprocal interpolation coordinate. -/
theorem iconvex_interval (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∀ γ ∈ Icc (1-2*theta q) 1, StrictConvexOn ℝ (Icc 1 (1/(1-γ*(1/2))))
      (fun z => comparisonExt q ((1-1/z)/γ)) := by
  intro γ hγ
  have h := (iconvex hq).2.2.2.2 γ hγ
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy hxy a b ha hb hab
  exact h.2 hx.1 hy.1 hxy ha hb hab

theorem manuscript_chord (hq : q ∈ Ioo (0:ℝ) (1/2)) (m : ℕ) :
    StrictConvexOn ℝ (Icc (coord m (theta q) 1) (coord m (theta q) 0))
      (major q (rho q) (theta q)) := by
  have hθ := theta_range hq
  have ht : 0 < 1-2*theta q := by linarith [hθ.2]
  have hm : 0 ≤ (m:ℝ) := by positivity
  have he : fourth m 1 = 1/(2+(m:ℝ)) := by
    unfold fourth
    rw [one_pow,mul_one]
    norm_num
    field_simp
  have ha : 1 < coord m (theta q) 1 := by
    rw [coord,he]
    have h₀ : 0 < 1-(1-2*theta q)*(1/(2+(m:ℝ))) := by
      rw [← mul_div_assoc,mul_one,sub_pos,div_lt_one (by positivity)]
      linarith [hθ.1]
    rw [one_lt_div h₀]
    exact sub_lt_self _ (by positivity)
  have hs : Icc (coord m (theta q) 1) (coord m (theta q) 0) ⊆ Ioi 1 :=

    fun _ hx => lt_of_lt_of_le ha hx.1
  have hγ : 1-2*theta q ∈ Icc (1-2*theta q) 1 := ⟨le_rfl,by linarith [hθ.1]⟩
  have h := iconvex_interval hq (1-2*theta q) hγ
  have h₀ : coord m (theta q) 0 = 1/(1-(1-2*theta q)*(1/2)) := by
    norm_num [coord,fourth]
  have hr : Icc (coord m (theta q) 1) (coord m (theta q) 0) ⊆
      Icc 1 (1/(1-(1-2*theta q)*(1/2))) :=
    fun _ hx => ⟨ha.le.trans hx.1,hx.2.trans_eq h₀⟩
  have eq (z : ℝ) (hz : z ∈ Ioi (1:ℝ)) :
      comparisonExt q ((1-1/z)/(1-2*theta q)) = major q (rho q) (theta q) z :=
    (iconvex hq).2.1 _ (invCoord_pos hq hz)
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hz := hs ((convex_Icc _ _) hx hy ha.le hb.le hab)
  have hlt := h.2 (hr hx) (hr hy) hxy ha hb hab
  dsimp only at hlt
  rw [eq _ hz,eq _ (hs hx),eq _ (hs hy)] at hlt
  exact hlt

/-- The three comparisons for pairing, at their stated strength. -/
theorem pairing_conditions (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ yD : ℝ, LobeFamily.D q yD = 0 ∧ (∀ z ∈ Ico 0 yD, 0 < LobeFamily.D q z) ∧
      (let y := rho q^2/2
       let r := centerBound (theta q) - 4/5*(y-1)
       0 < r → r ≤ 1 ∧ centerBound (theta q)+r ≤ 3 ∧ y+r+r^2/(2*y) ≤ yD) := by
  obtain ⟨yD,-,he,hp,-,-,hw⟩ := Window.paired_window hq
  refine ⟨yD,he,hp,?_⟩
  intro y r hr
  obtain ⟨hn,hc,hb⟩ := hw hr
  exact ⟨hn.trans (by norm_num),hc.trans (by norm_num),hb.le⟩

/-- Pair the tail with the actual first zero of D. -/
theorem manuscript_mgf (hq : q ∈ Ioo (0:ℝ) (1/2)) {u : ℝ} (hu : 0 < u) :
    expectation q (rho q) (fun t => exp (-u * Y (rho q) t)) ≤ mgfBound (theta q) u := by
  apply mgf_of_window hq (theta_range hq).1 _ hu
  intro hg
  obtain ⟨yD,he,hp,hw⟩ := pairing_conditions hq
  obtain ⟨hn,hc,hb⟩ := hw hg
  have hr := (first_zero hq).1
  let d := tailGap q (theta q) / rho q
  have hd : 0 < d := div_pos hg hr
  have hδ : rho q*d = tailGap q (theta q) := mul_div_cancel₀ _ hr.ne'
  change tailGap q (theta q) ≤ 1 at hn
  change centerBound (theta q) + tailGap q (theta q) ≤ 3 at hc
  change rho q^2/2 + tailGap q (theta q) +
    tailGap q (theta q)^2 / (2*(rho q^2/2)) ≤ yD at hb
  rw [← hδ] at hn hc hb
  have hh : (rho q*d)^2/(2*(rho q^2/2)) = d^2 := by field_simp
  rw [hh] at hb
  refine precise_pair (T:=2*yD) hq hd hδ hn hc (by linarith) ?_
  intro t ht
  have ht' : t/2 ∈ Icc (0:ℝ) yD := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hz : 0 ≤ LobeFamily.D q (t/2) := by
    rcases ht'.2.eq_or_lt with h|h
    · rw [h,he]
    exact (hp _ ⟨ht'.1,h⟩).le
  rw [LobeFamily.D,mul_div_cancel₀ _ two_ne_zero] at hz
  linarith

theorem tailuniform {u : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) (hu : 0 ≤ u) :
    expectation q (rho q) (fun t => exp (-u * Y (rho q) t)) ≤
      if u = 0 then 1 else mgfBound (theta q) u := by
  rcases hu.eq_or_lt with h|h
  · subst u
    simp [expectation_one hq]
  rw [if_neg h.ne']
  exact manuscript_mgf hq h

theorem tailsmall {m : ℕ} {s : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) (hm : 2 ≤ m)
    (hs : s ∈ Ioo (0:ℝ) 1) (hc : m = 2 ∨ s ≤ 1/2) :
    J m q (rho q) (theta q) s < 1 - budget (m+2) s := by
  apply tail_small hm (theta_range hq) hs (hc.imp_left (by omega))
  have hm₀ : 0 < m := by omega
  have hs₀ := hs.1
  have hu : 0 < (m:ℝ)*s := by positivity
  simpa only [if_neg hu.ne', laplace, neg_mul] using tailuniform hq hu.le

/-- The actual first-zero, closed-envelope and Laplace lemmas supply the tail data. -/
theorem exact_shape {m : ℕ} (hq : q ∈ Ioo (0:ℝ) (1/2)) (hm : 2 ≤ m) :
    Shape m q (rho q) (theta q) where
  radius := (first_zero hq).1
  cutoff := (first_radius_gt_one hq).le
  oscillation := fun t ht => ((fourzeros hq).2.2.2.2.2.2 t (le_of_lt ht)).1
  envelope := fun _ hs _ ht hc => LobeFamily.tail_envelope hq hs ht hc
  small := fun _ hs hc => tailsmall hq hm hs (hc.imp_left (by omega))
  moment := theta_range hq
  positive := (first_zero hq).2.2
  potential_convex := LobeFamily.manuscript_potential hq
  strict := manuscript_chord hq m

theorem manuscript_estimates {m : ℕ} (hq : q ∈ Ioo (0:ℝ) (1/2)) (hm : 2 ≤ m) :
    ChordEstimates (m+2) (fun s => sectionVol (1/q) (arc (m+2) s))
      m (theta q) (C m q) (P m q (rho q)) (R m q (rho q))
      (major q (rho q) (theta q)) (J m q (rho q) (theta q)) := by
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      P m q (rho q) s ≤ major q (rho q) (theta q) (coord m (theta q) s) ∧
      (s = 0 ∨ s = 1 → major q (rho q) (theta q) (coord m (theta q) s) = P m q (rho q) s) := by
    have hs₀ := hs.1
    obtain ⟨h₁,h₂⟩ := LobeFamily.product_majorant m hq hs
    rw [←LobeFamily.P_product m hq hs,LobeFamily.arc_fourth m hs.1] at h₁
    rw [major_coord (theta_range hq),←LobeFamily.manuscriptI_eq hq
      (show 0 < fourth m s by unfold fourth; positivity)]
    exact ⟨h₁,fun h => (h₂ h).symm⟩
  exact { (exact_shape hq hm).chord hm hq with
    majorant := fun s hs => (he s (Ioo_subset_Icc_self hs)).1
    left := (he 0 (left_mem_Icc.mpr zero_le_one)).2 (.inl rfl)
    right := (he 1 (right_mem_Icc.mpr zero_le_one)).2 (.inr rfl) }

theorem full_chord {n : ℕ} {p : ℝ} (hn : 4 ≤ n) (hp : 2 < p) :
    ∃ m θ C P R B J, ChordEstimates n (fun s => sectionVol p (arc n s)) m θ C P R B J := by
  have hq : 1/p ∈ Ioo (0 : ℝ) (1/2) :=
    ⟨one_div_pos.mpr (by linarith), one_div_lt_one_div_of_lt two_pos hp⟩
  have h := manuscript_estimates hq (m:=n-2) (by omega)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ n),one_div_one_div] at h
  exact ⟨_,_,_,_,_,_,_,h⟩

theorem full_estimates {n : ℕ} {p : ℝ} (hn : 4 ≤ n) (hp : 2 < p) : Estimates n p := by
  simpa only [Estimates, if_neg (show n ≠ 3 by omega)] using full_chord hn hp

end Lp.Arc.Fourier
end

#print axioms Lp.Arc.Fourier.full_chord
#print axioms Lp.Arc.Fourier.full_estimates