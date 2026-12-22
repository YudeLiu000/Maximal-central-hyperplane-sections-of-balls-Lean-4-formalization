import MaximalSections
/-!
Continuity with respect to the normal, including at zero coordinates.
We use the intrinsic measure directly, without invoking a density theorem.
-/
noncomputable section
open MeasureTheory Set Real Filter Topology
open scoped BigOperators RealInnerProductSpace ENNReal Pointwise
namespace Lp
variable {n : ℕ} {p : ℝ}

theorem smaller_open_ball (hp : 0 < p) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {x : E n} (hx : x ∈ ballP n p) : (∑ i, |(r • (-x)) i| ^ p) < 1 := by
  have hx' : (∑ i, |x i| ^ p) ≤ 1 := hx
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply, abs_mul,
    abs_of_pos hr, abs_neg, Real.mul_rpow hr.le (abs_nonneg _), ← Finset.mul_sum]
  exact (mul_le_of_le_one_right (Real.rpow_nonneg hr.le p) hx').trans_lt
    (Real.rpow_lt_one hr.le hr' hp)

theorem volume_lower (n : ℕ) (hp : 0 < p) :
    LowerSemicontinuousOn (fun a : E n => sectionVol p a) (Metric.sphere 0 1) := by
  intro a ha t ht
  rw [Metric.mem_sphere, dist_zero_right] at ha
  let d := Module.finrank ℝ (plane a)
  have hlim : Tendsto (fun r : ℝ => r^d * sectionVol p a) (𝓝[<] 1) (𝓝 (sectionVol p a)) := by
    have hc : Continuous (fun r : ℝ => r^d * sectionVol p a) := by fun_prop
    simpa using (hc.continuousWithinAt (x := (1:ℝ)) (s := Iio (1:ℝ))).tendsto
  have hrpos : ∀ᶠ r in 𝓝[<] (1:ℝ), 0 < r :=
    (lt_mem_nhds zero_lt_one : ∀ᶠ r in 𝓝 (1:ℝ), 0 < r).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hrt, hr, hr'⟩ :=
    ((hlim.eventually (lt_mem_nhds ht)).and (hrpos.and eventually_mem_nhdsWithin)).exists
  have hnear : ∀ᶠ b in 𝓝 a, ∀ x ∈ slice p a,
      flipPlane a b (r • (x : E n)) ∈ ballP n p := by
    apply (slice_compact hp a).eventually_forall_of_forall_eventually
    intro x hx
    have hx0 : ⟪a,(x : E n)⟫ = 0 := x.property
    have he : flipPlane a a x = -(x : E n) := by
      simp [flipPlane, Submodule.reflection_singleton_apply, inner_add_left, hx0]
    have hc : ContinuousAt
        (fun z : E n × plane a => ∑ i, |(r • flipPlane a z.1 z.2) i| ^ p) (a,x) :=
      (power_cont n hp).continuousAt.comp (f := fun z : E n × plane a => r • flipPlane a z.1 z.2)
        (continuousAt_const.smul (flip_cont ha x))
    have hlt : (∑ i, |(r • flipPlane a a x) i| ^ p) < 1 := by
      rw [he]
      exact smaller_open_ball hp hr hr' hx
    filter_upwards [hc.eventually (gt_mem_nhds hlt)] with z hz
    rw [map_smul]
    exact le_of_lt (show (∑ i, |(r • flipPlane a z.1 z.2) i| ^ p) < 1 from hz)
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with b hb hb'
  rw [Metric.mem_sphere, dist_zero_right] at hb'
  have he := move_volume (flipPlane a b) a p
  rw [flip_normal (ha.trans hb'.symm)] at he
  change t < sectionVol p b
  rw [he]
  let U := {x : plane a | flipPlane a b x ∈ ballP n p}
  have sub : r • slice p a ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact hb x hx
  have hfin : volume U ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt _ ((isCompact_closedBall (0 : plane a) (√(n:ℝ))).measure_lt_top (μ := volume))
    apply measure_mono
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := ball_bound (x := flipPlane a b x) hp hx
    rw [LinearIsometryEquiv.norm_map] at h
    exact h
  refine lt_of_lt_of_le ?_ (ENNReal.toReal_mono hfin (measure_mono sub))
  rw [Measure.addHaar_smul_of_nonneg volume hr.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  exact hrt

theorem section_continuous (n : ℕ) (hp : 0 < p) :
    ContinuousOn (fun a : E n => sectionVol p a) (Metric.sphere 0 1) :=
  continuousOn_iff_lower_upperSemicontinuousOn.mpr ⟨volume_lower n hp, volume_upper n hp⟩

def halfGap (a : E n) (i j : Fin n) : ℝ := ((a i)^2 - (a j)^2)/2

theorem balance_zero (a : E n) (i j : Fin n) (ha : ∀ k, 0 ≤ a k) :
    balance a i j 0 = a := by
  ext k
  by_cases hi : k = i
  · subst k; simp [balance, Real.sqrt_sq (ha i)]
  by_cases hj : k = j
  · subst k; simp [balance, hi, Real.sqrt_sq (ha j)]
  simp [balance, hi, hj]

theorem balance_continuous (a : E n) (i j : Fin n) : Continuous (balance a i j) := by
  unfold balance
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (f := fun δ k => if k = i then √((a i)^2 - δ) else if k = j then √((a j)^2 + δ) else a k) ?_
  apply continuous_pi
  intro k
  by_cases hi : k = i
  · simp only [hi, if_true]; fun_prop
  by_cases hj : k = j
  · simp only [if_neg hi, if_pos hj]; fun_prop
  simp only [if_neg hi, if_neg hj]; exact continuous_const

theorem balance_path_cont (hp : 0 < p) {a : E n} (ha : ‖a‖ = 1) {i j : Fin n}
    (hij : i ≠ j) :
    ContinuousOn (fun δ => sectionVol p (balance a i j δ)) (Icc 0 (halfGap a i j)) := by
  apply (section_continuous n hp).comp (balance_continuous a i j).continuousOn
  intro δ hδ
  have h : δ ≤ (a i)^2 := by
    have := hδ.2
    unfold halfGap at this
    nlinarith [sq_nonneg (a j)]
  rw [Metric.mem_sphere, dist_zero_right, balance_norm a hij hδ.1 h, ha]

end Lp
end

