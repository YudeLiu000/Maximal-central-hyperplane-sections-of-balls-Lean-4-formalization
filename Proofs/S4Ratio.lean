import Restore4Root

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier.Sturm
variable {k : ℝ}

theorem small_sine :
    Tendsto (fun x : ℝ => sin x / x) (𝓝[>] 0) (𝓝 1) := by
  have hh := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)
  rw [cos_zero] at hh
  apply (hh.mono_left (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun t ht => (ne_of_gt ht)))).congr'
  filter_upwards with x
  rw [slope_def_field,sin_zero,sub_zero,sub_zero]

theorem small_g :
    Tendsto (fun x : ℝ => Root.g x / x^3) (𝓝[>] 0) (𝓝 (1/3)) := by
  have hg : Continuous Root.g := by unfold Root.g;fun_prop

  have h (x : ℝ) (hx : 0 < x) :
      ∃ c ∈ Ioo (0:ℝ) x, sin c / c / 3 = Root.g x / x^3 := by
    obtain ⟨c,hc,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      (fun t : ℝ => t^3) (fun t => 3*t^2) hx (by fun_prop)
      (fun t _ => by simpa using (hasDerivAt_id' t).pow 3)
      Root.g (fun t => t*sin t) hg.continuousOn (fun _ _ => Root.g_deriv _)
    have hz : Root.g 0 = 0 := by simp [Root.g]
    rw [hz,sub_zero,zero_pow (by decide : 3 ≠ 0),sub_zero] at he
    have hp := hc.1
    refine ⟨c,hc,?_⟩
    field_simp
    apply mul_left_cancel₀ hp.ne'
    linarith only [he]
  choose! c hc using h
  have ht : Tendsto c (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_id.mono_left nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hc t ht).1.1.le
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hc t ht).1.2.le
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hc t ht).1.1
  apply ((small_sine.div_const 3).comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hc x hx).2

/-- The two normalized regular solutions in the variable
u = 2√(r (1−ε/2) x). At positive u the equation is
Z″ + (2r−1) Z′/u + Z = 0. -/
def z3 (u : ℝ) := sin u / u
def dz3 (u : ℝ) := (cos u - z3 u) / u
def z5 (u : ℝ) := Root.g u / u^3 * 3
def dz5 (u : ℝ) := 3*sin u/u^2 - 3*z5 u/u

theorem z5_at_origin : Tendsto z5 (𝓝[>] 0) (𝓝 1) := by
  simpa only [show (1:ℝ)/3*3=1 by norm_num] using small_g.mul_const (3:ℝ)

theorem homogeneous3 {u : ℝ} (hu : 0 < u) :
    HasDerivAt z3 (dz3 u) u ∧ HasDerivAt dz3 (-2/u*dz3 u-z3 u) u := by
  have hd : HasDerivAt z3 (dz3 u) u := by
    apply ((Real.hasDerivAt_sin u).div (hasDerivAt_id' u) hu.ne').congr_deriv
    unfold dz3 z3
    field_simp
  refine ⟨hd,?_⟩
  apply (((Real.hasDerivAt_cos u).sub hd).div (hasDerivAt_id' u) hu.ne').congr_deriv
  simp only [Pi.sub_apply,dz3,z3]
  field_simp
  ring

theorem z5_sinc {u : ℝ} (hu : 0 < u) : z5 u = -3/u * deriv z3 u := by
  rw [(homogeneous3 hu).1.deriv]
  unfold dz3 z3 z5 Root.g
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem homogeneous5 {u : ℝ} (hu : 0 < u) :
    HasDerivAt z5 (dz5 u) u ∧ HasDerivAt dz5 (-4/u*dz5 u-z5 u) u := by
  have hd : HasDerivAt z5 (dz5 u) u := by
    apply (((Root.g_deriv u).div ((hasDerivAt_id' u).pow 3)
      (pow_pos hu 3).ne').mul_const 3).congr_deriv
    simp only [Pi.pow_apply,dz5,z5]
    field_simp
    ring
  refine ⟨hd,?_⟩
  have h := hasDerivAt_id' u
  apply ((((Real.hasDerivAt_sin u).const_mul 3).div (h.pow 2) (pow_pos hu 2).ne').sub
    ((hd.const_mul 3).div h hu.ne')).congr_deriv
  simp only [Pi.pow_apply,dz5,z5,Root.g]
  field_simp
  ring

/-- Actual endpoint extensions of the comparison functions and their
first derivatives. The unfilled quotients are used only on u>0. -/
def normalized (f : ℝ → ℝ) (u : ℝ) := if u = 0 then 1 else f u

def radialSlope (g : ℝ → ℝ) (u : ℝ) := if u = 0 then 0 else g u

structure Regular (n : ℝ) (f g : ℝ → ℝ) : Prop where
  origin : normalized f 0 = 1
  slope_zero : radialSlope g 0 = 0
  first : ∀ u : ℝ, 0 ≤ u → HasDerivWithinAt (normalized f) (radialSlope g u) (Ici 0) u
  second : ∀ u : ℝ, 0 ≤ u → HasDerivWithinAt (radialSlope g)
    (if u = 0 then -1/(n+1) else -n/u * radialSlope g u - normalized f u) (Ici 0) u

theorem Regular.equation {n : ℝ} {f g : ℝ → ℝ} (h : Regular n f g)
    {u : ℝ} (hu : 0 ≤ u) :
    u * derivWithin (radialSlope g) (Ici 0) u + n * derivWithin (normalized f) (Ici 0) u +
      u * normalized f u = 0 := by
  rw [(h.first u hu).derivWithin (uniqueDiffOn_Ici _ _ hu),
    (h.second u hu).derivWithin (uniqueDiffOn_Ici _ _ hu)]
  rcases hu.eq_or_lt with h₀|h₀
  · subst u
    simp [h.slope_zero]
  rw [if_neg h₀.ne']
  field_simp
  ring

theorem Regular.interior {n : ℝ} {f g : ℝ → ℝ} (h : Regular n f g)
    {u : ℝ} (hu : 0 < u) : HasDerivAt f (g u) u ∧ HasDerivAt g (-n/u*g u-f u) u := by
  have hd := (h.first u hu.le).hasDerivAt (Ici_mem_nhds hu)
  have he := (h.second u hu.le).hasDerivAt (Ici_mem_nhds hu)
  have hde := h.equation hu.le
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hu),
    derivWithin_of_mem_nhds (Ici_mem_nhds hu),hd.deriv] at hde
  rw [radialSlope,if_neg hu.ne'] at hd
  constructor
  · apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hu] with t ht
    exact (if_neg (show 0<t from ht).ne').symm
  have hh : deriv (radialSlope g) u = -n/u*g u-f u := by
    rw [show radialSlope g u = g u from if_neg hu.ne',
      show normalized f u = f u from if_neg hu.ne'] at hde
    field_simp
    linarith only [hde]
  have hh' := he.differentiableAt.hasDerivAt
  rw [hh] at hh'
  apply hh'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with t ht
  exact (if_neg (show 0<t from ht).ne').symm

theorem Regular.limit {n : ℝ} {f g : ℝ → ℝ} (h : Regular n f g) :
    Tendsto (normalized f) (𝓝[>] 0) (𝓝 1) := by
  have hd := ((h.first 0 le_rfl).continuousWithinAt.mono
    (show Ioi (0:ℝ) ⊆ Ici 0 from Ioi_subset_Ici_self)).tendsto
  rwa [h.origin] at hd

private theorem regular_of_limits {n : ℝ} {f g : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 1))
    (hg : Tendsto (fun u => g u/u) (𝓝[>] 0) (𝓝 (-1/(n+1))))
    (hd : ∀ u : ℝ, 0 < u → HasDerivAt f (g u) u ∧ HasDerivAt g (-n/u*g u-f u) u) :
    Regular n f g := by
  have h₀ : HasDerivWithinAt (radialSlope g) (-1/(n+1)) (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope,Ici_diff_left]
    apply hg.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field,radialSlope,radialSlope,if_neg (show 0<t from ht).ne',
      if_pos rfl,sub_zero,sub_zero]
  have h₁ (t : ℝ) (ht : 0 < t) : HasDerivAt (normalized f) (g t) t := by
    apply (hd _ ht).1.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact if_neg (show 0<y from hy).ne'
  refine ⟨if_pos rfl,if_pos rfl,?_,?_⟩
  · intro t ht
    rcases ht.eq_or_lt with h|h
    · subst t
      have hc : ContinuousWithinAt (normalized f) (Ici 0) 0 := by
        rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,
          show normalized f 0 = 1 from if_pos rfl]
        apply hf.congr'
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (if_neg (show 0<t from ht).ne').symm
      refine hasDerivWithinAt_Ici_of_tendsto_deriv (s:=Ioi 0)
        (fun t ht => (h₁ t ht).differentiableAt.differentiableWithinAt)
        (hc.mono Ioi_subset_Ici_self) self_mem_nhdsWithin ?_
      apply ((h₀.continuousWithinAt.mono Ioi_subset_Ici_self).tendsto).congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [(h₁ u hu).deriv,radialSlope,if_neg (show 0<u from hu).ne']
    rw [radialSlope,if_neg h.ne']
    exact (h₁ _ h).hasDerivWithinAt
  intro t ht
  rcases ht.eq_or_lt with h|h
  · subst t
    rwa [if_pos rfl]
  rw [if_neg h.ne',show radialSlope g t = g t from if_neg h.ne',
    show normalized f t = f t from if_neg h.ne']
  apply HasDerivAt.hasDerivWithinAt
  apply (hd _ h).2.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds h] with u hu
  exact if_neg (show 0<u from hu).ne'

theorem regular_three : Regular 2 z3 dz3 := by
  refine regular_of_limits small_sine ?_ (fun _ hu => homogeneous3 hu)
  have he := z5_at_origin.div_const (-3)
  rw [show (1:ℝ)/(-3) = -1/(2+1) by norm_num] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hp : 0 < u := hu
  rw [z5_sinc hp,(homogeneous3 hp).1.deriv]
  field_simp

private theorem small_fifth :
    Tendsto (fun u : ℝ => (3*Root.g u-u^2*sin u)/u^5) (𝓝[>] 0) (𝓝 (1/15)) := by
  let F := fun t : ℝ => 3*Root.g t-t^2*sin t
  have hf : Continuous F := by unfold F Root.g;fun_prop
  have hd (t : ℝ) : HasDerivAt F (t*Root.g t) t := by
    apply (((Root.g_deriv t).const_mul 3).sub
      (((hasDerivAt_id' t).pow 2).mul (Real.hasDerivAt_sin t))).congr_deriv
    simp only [Pi.pow_apply,Root.g]
    ring
  have h (x : ℝ) (hx : 0 < x) :
      ∃ c ∈ Ioo (0:ℝ) x, Root.g c/c^3/5 = F x/x^5 := by
    obtain ⟨c,hc,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      (fun t : ℝ => t^5) (fun t => 5*t^4) hx (by fun_prop)
      (fun t _ => by simpa using (hasDerivAt_id' t).pow 5)
      F (fun t => t*Root.g t) hf.continuousOn (fun t _ => hd t)
    have hz : F 0 = 0 := by simp [F,Root.g]
    rw [hz,sub_zero,zero_pow (by decide : 5 ≠ 0),sub_zero] at he
    have hp := hc.1
    refine ⟨c,hc,?_⟩
    field_simp
    apply mul_left_cancel₀ hp.ne'
    linarith only [he]
  choose! c hc using h
  have ht : Tendsto c (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_id.mono_left nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hc t ht).1.1.le
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hc t ht).1.2.le
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hc t ht).1.1
  have he := (small_g.div_const 5).comp ht
  rw [show (1:ℝ)/3/5 = 1/15 by norm_num] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hc x hx).2

theorem regular_five : Regular 4 z5 dz5 := by
  refine regular_of_limits z5_at_origin ?_ (fun _ hu => homogeneous5 hu)
  have he := small_fifth.const_mul (-3)
  rw [show (-3:ℝ)*(1/15) = -1/(4+1) by norm_num] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hp : 0 < u := hu
  unfold dz5 z5
  field_simp
  ring

/-- Substitute the homogeneous equation in the flux (u Z₃′+Z₃). -/
theorem flux3 {u : ℝ} (hu : 0 < u) : HasDerivAt cos (-sin u) u := by
  obtain ⟨h₁,h₂⟩ := regular_three.interior hu
  have h := ((hasDerivAt_id' u).mul h₂).add h₁
  apply HasDerivAt.congr_of_eventuallyEq (h.congr_deriv ?_)
  · filter_upwards [Ioi_mem_nhds hu] with t ht
    have htp := (show 0<t from ht)
    simp only [Pi.add_apply,Pi.mul_apply,dz3]
    field_simp
    ring
  simp only [dz3,z3]
  field_simp
  ring

/-- Substitute the homogeneous equation in (u² Z₅′/3+u Z₅). -/
theorem flux5 {u : ℝ} (hu : 0 < u) : HasDerivAt sin (cos u) u := by
  obtain ⟨h₁,h₂⟩ := regular_five.interior hu
  have h := ((((hasDerivAt_id' u).pow 2).div_const 3).mul h₂).add
    ((hasDerivAt_id' u).mul h₁)
  apply HasDerivAt.congr_of_eventuallyEq (h.congr_deriv ?_)
  · filter_upwards [Ioi_mem_nhds hu] with t ht
    have htp := (show 0<t from ht)
    simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,dz5]
    field_simp
    ring
  simp only [Pi.pow_apply,dz5,z5,Root.g]
  field_simp
  ring

theorem scaled_limit (hk : 0 < k) :
    Tendsto (fun t : ℝ => k*t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using ((continuous_const.mul continuous_id' :
      Continuous fun t : ℝ => k*t).continuousAt (x:=0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact mul_pos hk hx

/-- Extension of the quotient with the normalized value one at zero. -/
theorem normalized_ratio {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 1))
    (hder : ∀ t ∈ Ioc 0 R, ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d) :
    MonotoneOn (fun t => if t = 0 then 1 else f t) (Icc 0 R) ∧ 1 ≤ f R := by
  have hm : MonotoneOn f (Ioc 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    · intro t ht
      obtain ⟨d,hd,_⟩ := hder t ht
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨d,hd,_⟩ := hder t (interior_subset ht)
      exact hd.differentiableAt.differentiableWithinAt
    intro t ht
    obtain ⟨d,hd,h⟩ := hder t (interior_subset ht)
    rwa [hd.deriv]
  have hb (t : ℝ) (ht : t ∈ Ioc 0 R) : 1 ≤ f t := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.1)]
      with x hx hxt
    exact hm ⟨hx,(le_of_lt hxt).trans ht.2⟩ ht (le_of_lt hxt)
  refine ⟨?_,hb _ ⟨hR,le_rfl⟩⟩
  intro x hx y hy hxy
  rcases hy.1.eq_or_lt with he|hy'
  · have hx' := le_antisymm (hxy.trans he.ge) hx.1
    rw [hx',← he]
  dsimp only
  rw [if_neg hy'.ne']
  rcases hx.1.eq_or_lt with he|hx'
  · rw [if_pos he.symm];exact hb y ⟨hy',hy.2⟩
  rw [if_neg hx'.ne']
  exact hm ⟨hx',hx.2⟩ ⟨hy',hy.2⟩ hxy

end Lp.Arc.Fourier.Sturm
end
#print axioms Lp.Arc.Fourier.Sturm.regular_three
#print axioms Lp.Arc.Fourier.Sturm.regular_five
