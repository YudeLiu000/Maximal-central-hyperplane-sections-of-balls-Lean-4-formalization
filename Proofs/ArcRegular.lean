import LocalShape
import ExactArea
import AreaContinuity
import SmoothVolume
import GeneratedRay
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The section volume along the arc of two equal leading entries

The derivative in squared coordinates is a sum of derivatives for balancing
one large and one small coordinate. A transposition reverses each of those
directions at the diagonal, so every summand vanishes there.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Arc
variable {n : ℕ} {p s : ℝ}

theorem sectionVol_positive (hp : 0 < p) (a : E n) : 0 < sectionVol p a := by
  let U := {x : plane a | ∑ i, |(x : E n) i| ^ p < 1}
  have ho : IsOpen U := isOpen_lt ((power_cont n hp).comp continuous_subtype_val) continuous_const
  have hne : U.Nonempty := ⟨0, by simp [U, Real.zero_rpow hp.ne']⟩
  have hsub : U ⊆ slice p a := fun x hx => (show (∑ i, |(x : E n) i| ^ p) < 1 from hx).le
  exact ENNReal.toReal_pos ((ho.measure_pos volume hne).trans_le (measure_mono hsub)).ne'
    (slice_compact hp a).measure_lt_top.ne

theorem norm_pos (n : ℕ) (hp : 2 < p) : 0 < sectionVol p (arc n 0) :=
  sectionVol_positive (by linarith) _

def den (n : ℕ) (s : ℝ) := 2 + ((n:ℝ)-2)*s

theorem den_pos (hn : 2 ≤ n) (hs : 0 ≤ s) : 0 < den n s := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr h) hs)

/-- The arc is the portion of the unit circle in the plane of its endpoints
between their two rays. -/
theorem arc_coordinates (hn : 2 ≤ n) (s : ℝ) :
    arc n s = ((1-√s)*√2/√(den n s)) • diag n 2 +
      (√s*√(n:ℝ)/√(den n s)) • diag n n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h₁ : √(2:ℝ) ≠ 0 := by positivity
  have h₂ : √(n:ℝ) ≠ 0 := by positivity
  ext i
  simp only [arc,diag,PiLp.toLp_apply,PiLp.add_apply,PiLp.smul_apply,
    smul_eq_mul,if_pos i.isLt,Nat.cast_ofNat,den]
  split
  · field_simp
    ring
  · field_simp
    ring

theorem great_circle (hn : 3 ≤ n) :
    (∀ u v : ℝ, u • diag n 2 + v • diag n n = 0 → u = 0 ∧ v = 0) ∧
    (∀ s ∈ Icc (0:ℝ) 1, ‖arc n s‖ = 1 ∧
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ arc n s = u • diag n 2 + v • diag n n) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  constructor
  · intro u v h
    let i : Fin n := ⟨2, by omega⟩
    let j : Fin n := ⟨0, by omega⟩
    have hv := congrArg (fun x : E n => x i) h
    have hd : 0 < 1/√(n:ℝ) := by positivity
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,diag,PiLp.toLp_apply,
      if_pos i.isLt,if_neg (by simp [i] : ¬ i.val < 2),mul_zero,zero_add,PiLp.zero_apply] at hv
    have hv' := (mul_eq_zero.mp hv).resolve_right hd.ne'
    rw [hv',zero_smul,add_zero] at h
    have hu := congrArg (fun x : E n => x j) h
    simp only [PiLp.smul_apply,smul_eq_mul,diag,PiLp.toLp_apply,
      if_pos (by simp [j] : j.val < 2),PiLp.zero_apply] at hu
    exact ⟨(mul_eq_zero.mp hu).resolve_right (by positivity),hv'⟩
  intro s hs
  have hv := sub_nonneg.mpr (Real.sqrt_le_one.mpr hs.2)
  refine ⟨arc_unit (by omega) hs.1,_,_,?_,?_,arc_coordinates (by omega) s⟩ <;> positivity

/-- Every unit vector in the closed cone between the two rays occurs. -/
theorem great_circle_iff (hn : 3 ≤ n) (x : E n) :
    (∃ s ∈ Icc (0:ℝ) 1, x = arc n s) ↔
      ‖x‖ = 1 ∧ ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ x = u • diag n 2 + v • diag n n := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact (great_circle hn).2 s hs
  rintro ⟨hx,u,v,hu,hv,hx'⟩
  have hv' : 0 ≤ v * (1/√(n:ℝ)) := by positivity
  have hu' : 0 ≤ u * (1/√2) := by positivity
  apply vector_on_arc hn hx hv' (le_add_of_nonneg_left hu')
  intro i
  rw [hx']
  by_cases hi : i.val < 2 <;> simp [diag,hi]

theorem arc_continuous (hn : 2 ≤ n) : ContinuousOn (arc n) (Ici 0) := by
  have he : arc n = fun t => ((1-√t)*√2/√(den n t)) • diag n 2 +
      (√t*√(n:ℝ)/√(den n t)) • diag n n := funext (arc_coordinates hn)
  rw [he]
  intro s hs
  have hd : √(den n s) ≠ 0 := (Real.sqrt_pos.mpr (den_pos hn hs)).ne'
  apply ContinuousAt.continuousWithinAt
  have hc : ContinuousAt (fun t => √(den n t)) s := by unfold den; fun_prop
  apply ContinuousAt.add
  · apply ContinuousAt.smul _ continuousAt_const
    exact ContinuousAt.div (by fun_prop) hc hd
  apply ContinuousAt.smul _ continuousAt_const
  exact ContinuousAt.div (by fun_prop) hc hd

theorem cont_by_density (hn : 2 ≤ n) (hp : 2 < p) :
    ContinuousOn (fun s => sectionVol p (arc n s)) (Ici 0) := by
  apply (Layers.LocalArea.sphere_continuous n hp).comp (arc_continuous hn)
  intro s hs
  rw [Metric.mem_sphere, dist_zero_right, arc_unit hn hs]

theorem cont_raw (hn : 2 ≤ n) (hp : 0 < p) :
    ContinuousOn (fun s => sectionVol p (arc n s)) (Ici 0) := by
  by_cases hp' : 2 < p
  · exact cont_by_density hn hp'
  apply (section_continuous n hp).comp (arc_continuous hn)
  intro s hs
  rw [Metric.mem_sphere, dist_zero_right, arc_unit hn hs]

theorem cont (hn : 3 ≤ n) (hp : 2 < p) :
    ContinuousOn (normalized (fun s => sectionVol p (arc n s))) (Icc 0 1) := by
  have h := (cont_by_density (by omega : 2 ≤ n) hp).comp_continuous
    (by fun_prop : Continuous (fun t : ℝ => t ^ 2)) (fun t => sq_nonneg t)
  exact (h.div_const _).continuousOn

def squares (n : ℕ) (s : ℝ) (i : Fin n) :=
  (if i.val < 2 then (1:ℝ) else s) / den n s

def velocity (n : ℕ) (i : Fin n) : ℝ := if i.val < 2 then -((n:ℝ)-2) else 2

theorem squares_positive (hn : 2 ≤ n) (hs : 0 < s) (i : Fin n) : 0 < squares n s i := by
  apply div_pos _ (den_pos hn hs.le)
  split <;> positivity

theorem roots_arc (n : ℕ) (hs : 0 ≤ s) : roots (squares n s) = arc n s := by
  ext i
  simp only [roots, squares, PiLp.toLp_apply, arc, den]
  split <;> simp [Real.sqrt_div hs]

theorem squares_slope (hn : 2 ≤ n) (hs : 0 < s) :
    HasDerivAt (squares n) (((den n s)^2)⁻¹ • velocity n) s := by
  have hd : HasDerivAt (den n) ((n:ℝ)-2) s := by
    simpa only [den,mul_one] using
      (((hasDerivAt_id' s).const_mul ((n:ℝ)-2)).const_add 2)
  apply hasDerivAt_pi.mpr
  intro i
  simp only [Pi.smul_apply, smul_eq_mul, squares, velocity]
  split
  · convert (hasDerivAt_const s (1:ℝ)).fun_div hd (den_pos hn hs.le).ne' using 1
    ring
  convert (hasDerivAt_id' s).fun_div hd (den_pos hn hs.le).ne' using 1
  unfold den
  ring

theorem positive_squared_diff {x : Fin n → ℝ} (hp : 2 < p) (hx : ∀ i, 0 < x i)
    (he : roots x ≠ 0) : DifferentiableAt ℝ (squaredVolume n p) x :=
  ((Layers.LocalArea.section_C1 he hp).differentiableAt le_rfl).comp x
    (SmoothVolume.roots_diff hx)

theorem squares_diff (hn : 2 ≤ n) (hp : 2 < p) (hs : 0 < s) :
    DifferentiableAt ℝ (squaredVolume n p) (squares n s) := by
  have hd := (Introduction.A_C1_squared (by omega : 0 < n) hp.le
    (squares_positive hn hs)).differentiableAt le_rfl
  have hv := ballVolume_pos (n-1) (show 0 < p by linarith)
  have heq : squaredVolume n p = fun y : Fin n → ℝ =>
      Introduction.A p (roots y) * (volume (ballP (n-1) p)).toReal := by
    funext y
    rw [squaredVolume,Introduction.A,div_mul_cancel₀ _ hv.ne']
  rw [heq]
  exact hd.mul_const _

theorem arc_derivative (hn : 2 ≤ n) (hp : 2 < p) (hs : 0 < s) :
    HasDerivAt (fun t => sectionVol p (arc n t))
      (((den n s)^2)⁻¹ * fderiv ℝ (squaredVolume n p) (squares n s) (velocity n)) s := by
  have hd := (squares_diff hn hp hs).hasFDerivAt.comp_hasDerivAt s (squares_slope hn hs)
  rw [map_smul, smul_eq_mul] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with t ht
  change sectionVol p (arc n t) = sectionVol p (roots (squares n t))
  rw [roots_arc _ (le_of_lt ht)]


def large (n : ℕ) := Finset.univ.filter (fun i : Fin n => i.val < 2)
def small (n : ℕ) := Finset.univ.filter (fun i : Fin n => ¬ i.val < 2)

@[simp] theorem mem_large {i : Fin n} : i ∈ large n ↔ i.val < 2 := by simp [large]
@[simp] theorem mem_small {i : Fin n} : i ∈ small n ↔ 2 ≤ i.val := by simp [small]

theorem velocity_sum (hn : 2 ≤ n) :
    velocity n = ∑ i ∈ large n, ∑ j ∈ small n, dropDirection i j := by
  have hc : ((large n).card:ℝ) = 2 := by
    simpa [large, ← Finset.sum_filter] using sum_two hn 1 0
  have hd : ((small n).card:ℝ) = (n:ℝ)-2 := by
    have he : ((small n).card:ℝ) = ∑ i : Fin n, if i.val < 2 then (0:ℝ) else 1 := by
      rw [show ((small n).card:ℝ) = ∑ _ ∈ small n, (1:ℝ) by simp, small, Finset.sum_filter]
      simp only [ite_not]
    rw [he, sum_two hn]
    ring
  funext k
  simp only [Finset.sum_apply]
  have he : (∑ i ∈ large n, ∑ j ∈ small n, dropDirection i j k) =
      ∑ i ∈ large n, ∑ j ∈ small n,
        ((if j = k then (1:ℝ) else 0) - (if i = k then 1 else 0)) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi' := mem_large.mp hi
    have hj' := mem_small.mp hj
    unfold dropDirection
    split_ifs <;> first | norm_num; done | omega
  rw [he]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, mem_small, mem_large, hc, hd, velocity]
  split_ifs <;> first | omega | ring

/-- A coordinate transposition reverses a transfer through equal coordinates. -/
theorem transfer_zero {x : Fin n → ℝ} {i j : Fin n}
    (h : DifferentiableAt ℝ (squaredVolume n p) x) (hne : i ≠ j) (he : x i = x j) :
    fderiv ℝ (squaredVolume n p) x (dropDirection i j) = 0 := by
  let d := dropDirection i j
  have hs : (fun r : ℝ => squaredVolume n p (x + (r-0) • d)) =
      (fun r : ℝ => squaredVolume n p (x + (r-0) • (-d))) := by
    funext r
    apply Orbit.volume_eq
    refine ⟨Equiv.swap i j, ?_⟩
    intro k
    by_cases hi : k = i
    · subst k
      simp [roots, d, dropDirection, hne.symm, he]
    by_cases hj : k = j
    · subst k
      simp [roots, d, dropDirection, hne.symm, he]
    simp [roots, d, dropDirection, Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]
  have h₁ := line_derivative h d 0
  rw [hs] at h₁
  have h₂ := h₁.unique (line_derivative h (-d) 0)
  rw [map_neg] at h₂
  change fderiv ℝ (squaredVolume n p) x d = 0
  linarith

theorem diagonal_stationary (hn : 3 ≤ n) (hp : 2 < p) :
    HasDerivAt (fun s => sectionVol p (arc n s)) 0 1 := by
  have hn' : 2 ≤ n := by omega
  have hs := squares_diff hn' hp zero_lt_one
  have hz : fderiv ℝ (squaredVolume n p) (squares n 1) (velocity n) = 0 := by
    rw [velocity_sum hn', map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hi' := mem_large.mp hi
    have hj' := mem_small.mp hj
    exact transfer_zero hs (by omega) (by simp [squares])
  simpa only [hz, mul_zero] using arc_derivative hn' hp zero_lt_one

theorem stationary (hn : 3 ≤ n) (hp : 2 < p) :
    deriv (normalized (fun s => sectionVol p (arc n s))) 1 = 0 := by
  let g := fun t : ℝ => t^2
  have hd : HasDerivAt (fun s => sectionVol p (arc n s)) 0 (g 1) := by
    rw [show g 1 = 1 by simp [g]]
    exact diagonal_stationary hn hp
  have hh := (hd.comp 1 ((hasDerivAt_id' (1:ℝ)).fun_pow 2)).div_const (sectionVol p (arc n 0))
  simpa only [zero_mul, zero_div, Function.comp_def, normalized] using hh.deriv


/-- Left endpoint from Corollary 3.3, with p' written as p/(p-1). -/
def onset (p : ℝ) := (2:ℝ) ^ (-2 / (p/(p-1)))

theorem onset_pos (p : ℝ) : 0 < onset p := by unfold onset; positivity

theorem onset_lt_half (hp : 2 < p) : onset p < 1/2 := by
  have hq : 0 < p/(p-1) := div_pos (by linarith) (by linarith)
  have hq' : p/(p-1) < 2 := by rw [div_lt_iff₀ (by linarith : 0 < p-1)]; linarith
  have he : -2 / (p/(p-1)) < -1 := by rw [div_lt_iff₀ hq]; linarith
  simpa only [onset, Real.rpow_neg_one, one_div] using
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) he

theorem two_small (hp : 2 < p) (hs : onset p ≤ s) : (1:ℝ)/2 ≤ (√s)^(p/(p-1)) := by
  have hq : 0 < p/(p-1) := div_pos (by linarith) (by linarith)
  refine le_trans ?_ (Real.rpow_le_rpow (sqrt_nonneg _) (sqrt_le_sqrt hs) hq.le)
  rw [onset, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
  have he : -2 / (p/(p-1)) * (1/2) * (p/(p-1)) = -1 := by
    generalize p/(p-1) = q at *
    field_simp
  rw [← mul_assoc, he, Real.rpow_neg_one, one_div]

theorem arc_triangle (hp : 2 < p) (hs : onset p ≤ s) {x : ℝ} (hx : 0 ≤ x) :
    Triangle p x (√s*x) (√s*x) := by
  have h₁ := Real.rpow_nonneg hx (p/(p-1))
  have h₂ := mul_le_mul_of_nonneg_right (two_small hp hs) h₁
  unfold Triangle
  dsimp
  rw [Real.mul_rpow (sqrt_nonneg s) hx]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem arc_split (hn : 5 ≤ n) (hp : 2 < p) (hs : onset p ≤ s)
    {i j : Fin n} (hi : i.val < 2) (hj : 2 ≤ j.val) :
    Split p (arc n s) (arc n s j) (rest i j) := by
  let x : Fin n := ⟨1-i.val, by omega⟩
  let y : Fin n := ⟨if j.val = 2 then 3 else 2, by split <;> omega⟩
  let z : Fin n := ⟨if j.val = 4 then 3 else 4, by split <;> omega⟩
  have hx : x.val = 1-i.val := rfl
  have hy : y.val = if j.val = 2 then 3 else 2 := rfl
  have hz : z.val = if j.val = 4 then 3 else 4 := rfl
  have hx' : x.val < 2 := by omega
  have hy' : ¬ y.val < 2 := by split_ifs at hy <;> omega
  have hz' : ¬ z.val < 2 := by split_ifs at hz <;> omega
  have hyj : y ≠ j := by split_ifs at hy <;> omega
  have hzj : z ≠ j := by split_ifs at hz <;> omega
  have hyz : y ≠ z := by split_ifs at hy hz <;> omega
  have hpos := (onset_pos p).trans_le hs
  have ha : 0 < arc n s x := by
    change 0 < (if x.val < 2 then (1:ℝ) else √s)/√(den n s)
    rw [if_pos hx']
    exact div_pos zero_lt_one (sqrt_pos.mpr (den_pos (by omega) hpos.le))
  have hb : arc n s y = √s * arc n s x := by
    simp only [arc, PiLp.toLp_apply, if_neg hy', if_pos hx']; ring
  have hc : arc n s z = √s * arc n s x := by
    simp only [arc, PiLp.toLp_apply, if_neg hz', if_pos hx']; ring
  have hbc := mul_pos (Real.sqrt_pos.mpr hpos) ha
  have ht : Split p (arc n s) (arc n s j) {x,y,z} :=
    .triple (by simp) (by simp) (by simp) (by omega) hyz (by omega)
      ha (hb.symm ▸ hbc) (hc.symm ▸ hbc) (by rw [hb,hc]; exact arc_triangle hp hs ha.le) .nil
  apply ht.fill
  · intro k hk
    simp at hk
    simp [rest]
    omega
  intro k hk hkn
  simp [rest] at hk
  simp at hkn
  have hk' : ¬ k.val < 2 := by omega
  simp [arc,hk',show ¬ j.val < 2 by omega]


theorem transfer_positive (hn : 5 ≤ n) (hp : 2 < p) (h : RadialInput n p)
    (hs : s ∈ Ico (onset p) 1) {i j : Fin n} (hi : i.val < 2) (hj : 2 ≤ j.val) :
    0 < fderiv ℝ (squaredVolume n p) (squares n s) (dropDirection i j) := by
  have hn' : 2 ≤ n := by omega
  have hpos := (onset_pos p).trans_le hs.1
  have h₀ : ∀ k, 0 < arc n s k := by
    intro k
    rw [← roots_arc n hpos.le]
    exact sqrt_pos.mpr (squares_positive hn' hpos k)
  have hlt : arc n s j < arc n s i := by
    have hu : √s < 1 := by simpa using sqrt_lt_sqrt hpos.le hs.2
    change (if j.val < 2 then (1:ℝ) else √s) / √(den n s) <
      (if i.val < 2 then (1:ℝ) else √s) / √(den n s)
    rw [if_neg (not_lt.mpr hj), if_pos hi]
    exact div_lt_div_of_pos_right hu (sqrt_pos.mpr (den_pos hn' hpos.le))
  have hd := (coordinate_balancing h hp (arc_unit hn' hpos.le) (fun k => (h₀ k).le)
    (show i ≠ j by omega) hlt (arc_split hn hp hs.1 hi hj)).2 (h₀ j)
  have hl := line_derivative (squares_diff hn' hp hpos) (dropDirection i j) 0
  have he : (fun r : ℝ => squaredVolume n p (squares n s + (r-0) • dropDirection i j)) =
      (fun r => sectionVol p (balance (arc n s) i j r)) := by
    funext r
    rw [sub_zero, squaredVolume, roots_drop (fun k => (squares_positive hn' hpos k).le),
      roots_arc n hpos.le]
  rw [he] at hl
  exact hd.trans_eq hl.deriv

theorem arc_derivative_pos (hn : 5 ≤ n) (hp : 2 < p) (h : RadialInput n p)
    (hs : s ∈ Ico (onset p) 1) : 0 < deriv (fun r => sectionVol p (arc n r)) s := by
  have hn' : 2 ≤ n := by omega
  have hpos := (onset_pos p).trans_le hs.1
  rw [(arc_derivative hn' hp hpos).deriv, velocity_sum hn', map_sum]
  apply mul_pos (inv_pos.mpr (pow_pos (den_pos hn' hpos.le) _))
  apply Finset.sum_pos
  · intro i hi
    rw [map_sum]
    apply Finset.sum_pos
    · exact fun j hj => transfer_positive hn hp h hs (mem_large.mp hi) (mem_small.mp hj)
    exact ⟨⟨2, by omega⟩, mem_small.mpr le_rfl⟩
  exact ⟨⟨0, by omega⟩, mem_large.mpr (show 0 < 2 by decide)⟩

/-- The first part of Corollary 3.3 with the full lower endpoint. -/
theorem increase_onset (hn : 5 ≤ n) (hp : 2 < p) (h : RadialInput n p) :
    StrictMonoOn (fun s => sectionVol p (arc n s)) (Icc (onset p) 1) := by
  have hc := cont_by_density (by omega : 2 ≤ n) hp
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hc.mono fun _ ht => (onset_pos p).le.trans ht.1)
  intro t ht
  rw [interior_Icc] at ht
  exact arc_derivative_pos hn hp h ⟨ht.1.le,ht.2⟩

/-- The monotonicity field of FourierData follows from the density formulas. -/
theorem increase (hn : 5 ≤ n) (hp : 2 < p) (h : DensityInput n p) :
    StrictMonoOn (fun s => sectionVol p (arc n s)) (Icc (1/2 : ℝ) 1) :=
  (increase_onset hn hp (h.radial hp)).mono
    (fun _ ht => ⟨(onset_lt_half hp).le.trans ht.1,ht.2⟩)


end Lp.Arc
end

#print axioms Lp.Arc.norm_pos
#print axioms Lp.Arc.cont
#print axioms Lp.Arc.stationary
#print axioms Lp.Arc.increase



#print axioms Lp.Arc.great_circle_iff
