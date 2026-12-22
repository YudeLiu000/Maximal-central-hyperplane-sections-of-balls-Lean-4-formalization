import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3, the trapezoid in the proof of Lemma 3.6

The support is cut out by |v-u| < w+z, which also covers v ≥ w+z.
On its positive interval the trapezoid is log-concave.
The folded average extends continuously to the whole half-line.
-/

open Filter Topology
namespace Lp.Width
noncomputable section

def trap (w z x : ℝ) := min (2*z) (max (w+z-|x|) 0)
def clip (w z x : ℝ) := max (z-w) (min x (w-z))
def mass (w z v u : ℝ) := trap w z (v-u) + trap w z (v+u)
def bar (w z v u : ℝ) :=
  (clip w z (v-u)*trap w z (v-u) + clip w z (v+u)*trap w z (v+u)) /
    mass w z v u

variable {w z v u x y : ℝ}

theorem trap_nonneg (hz : 0 < z) (w x : ℝ) : 0 ≤ trap w z x :=
  le_min (by linarith) (le_max_right _ _)

theorem trap_pos (hz : 0 < z) (hx : |x| < w+z) : 0 < trap w z x :=
  lt_min (by linarith) (lt_max_of_lt_left (by linarith))

theorem mass_pos (hz : 0 < z) (_hw : z < w) (_hv : 0 < v)
    (hu : u ∈ {u : ℝ | 0 ≤ u ∧ |v-u| < w+z}) : 0 < mass w z v u :=
  add_pos_of_pos_of_nonneg (trap_pos hz hu.2) (trap_nonneg hz w (v+u))

theorem trap_even (w z x : ℝ) : trap w z (-x) = trap w z x := by
  simp [trap]

theorem clip_odd (w z x : ℝ) (hw : z < w) : clip w z (-x) = -clip w z x := by
  unfold clip
  rcases le_total x (z-w) with h | h
  · rw [min_eq_right (by linarith : w-z ≤ -x), max_eq_right (by linarith : z-w ≤ w-z),
      min_eq_left (by linarith : x ≤ w-z), max_eq_left h]
    ring
  · rcases le_total x (w-z) with h' | h'
    · rw [min_eq_left (by linarith : -x ≤ w-z), max_eq_right (by linarith : z-w ≤ -x),
        min_eq_left h', max_eq_right h]
    · rw [min_eq_left (by linarith : -x ≤ w-z), max_eq_left (by linarith : -x ≤ z-w),
        min_eq_right h', max_eq_right (by linarith : z-w ≤ w-z)]
      ring

theorem trap_plateau (hx : |x| ≤ w-z) : trap w z x = 2*z :=
  min_eq_left (le_max_of_le_left (by linarith))

theorem clip_plateau (hx : |x| ≤ w-z) : clip w z x = x := by
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  unfold clip
  rw [min_eq_left hr, max_eq_right (by linarith : z-w ≤ x)]

theorem bar_plateau (hz : 0 < z) (hv : 0 < v) (hu : 0 ≤ u)
    (h : v+u ≤ w-z) : bar w z v u = v := by
  have h₁ : |v-u| ≤ w-z := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |v+u| ≤ w-z := abs_le.mpr ⟨by linarith, by linarith⟩
  unfold bar mass
  rw [clip_plateau h₁, clip_plateau h₂, trap_plateau h₁, trap_plateau h₂,
      div_eq_iff (by linarith : 2*z + 2*z ≠ 0)]
  ring

private theorem trap_flank (hz : 0 < z) (hv : 0 < v) (hu : 0 ≤ u) (h : w-z ≤ v+u) :
    trap w z (v+u) = max (w+z-(v+u)) 0 := by
  unfold trap
  rw [abs_of_nonneg (by linarith : 0 ≤ v+u)]
  exact min_eq_right (max_le (by linarith) (by linarith))

/-- Moving the argument by h ≥ 0 decreases the trapezoid by at most h. -/
theorem trap_step (w z v : ℝ) (hxy : x ≤ y) :
    trap w z (v-x) ≤ trap w z (v-y) + (y-x) := by
  have ha : |v-y| ≤ |v-x| + (y-x) := by
    have h := abs_add_le (v-x) (x-y)
    rwa [show v-x+(x-y) = v-y by ring,
      abs_of_nonpos (by linarith : x-y ≤ 0), neg_sub] at h
  unfold trap
  rw [← sub_le_iff_le_add]
  apply le_min
  · exact le_trans (sub_le_self _ (by linarith)) (min_le_left _ _)
  · rw [sub_le_iff_le_add]
    apply le_trans (min_le_right _ _)
    apply max_le
    · linarith [le_max_left (w+z-|v-y|) (0:ℝ)]
    · linarith [le_max_right (w+z-|v-y|) (0:ℝ)]

private theorem trap_order (hv : 0 < v) (hu : 0 ≤ u) :
    trap w z (v+u) ≤ trap w z (v-u) := by
  have ha : |v-u| ≤ |v+u| := by
    rw [abs_of_nonneg (by linarith : 0 ≤ v+u)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact min_le_min le_rfl (max_le_max (sub_le_sub_left ha _) le_rfl)

/-- On its positive interval W is the minimum of three affine functions. -/
theorem trap_log_concave (hz : 0 < z) (w : ℝ) :
    ConcaveOn ℝ (Set.Ioo (-(w+z)) (w+z)) (fun t => Real.log (trap w z t)) := by
  have hlog : StrictConcaveOn ℝ (Set.Ioi 0) Real.log := by
    apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0)
      (fun t ht => (Real.continuousAt_log (ne_of_gt ht)).continuousWithinAt)
    rw [interior_Ioi]
    intro a ha b hb hab
    rw [(Real.hasDerivAt_log (ne_of_gt ha)).deriv,(Real.hasDerivAt_log (ne_of_gt hb)).deriv]
    simpa only [one_div] using one_div_lt_one_div_of_lt (show 0 < a from ha) hab
  refine ⟨convex_Ioo _ _,?_⟩
  intro a ha b hb m n hm hn hmn
  have ha' := trap_pos hz (abs_lt.mpr ha)
  have hb' := trap_pos hz (abs_lt.mpr hb)
  have h := hlog.concaveOn.2 (show trap w z a ∈ Set.Ioi 0 from ha')
    (show trap w z b ∈ Set.Ioi 0 from hb') hm hn hmn
  simp only [smul_eq_mul] at h ⊢
  refine h.trans (Real.log_le_log (by
    rcases hm.eq_or_lt with hm|hm
    · have hn' : n = 1 := by linarith
      rw [← hm,hn',zero_mul,one_mul,zero_add];exact hb'
    positivity) ?_)
  have hbound (u : ℝ) (hu : u ∈ Set.Ioo (-(w+z)) (w+z)) :
      trap w z u ≤ w+z-|u| :=
    (min_le_right _ _).trans (max_le le_rfl (sub_nonneg.mpr (abs_lt.mpr hu).le))
  apply le_min
  · have h₁ : trap w z a ≤ 2*z := min_le_left _ _
    have h₂ : trap w z b ≤ 2*z := min_le_left _ _
    linarith only [mul_le_mul_of_nonneg_left h₁ hm,mul_le_mul_of_nonneg_left h₂ hn,
      congrArg (fun r => r*(2*z)) hmn]
  apply le_max_of_le_left
  have hh := abs_add_le (m*a) (n*b)
  rw [abs_mul,abs_mul,abs_of_nonneg hm,abs_of_nonneg hn] at hh
  linarith only [mul_le_mul_of_nonneg_left (hbound a ha) hm,
    mul_le_mul_of_nonneg_left (hbound b hb) hn,hh,congrArg (fun r => r*(w+z)) hmn]

/-- Interpolate x+v and y-v between x-v and y+v, with opposite weights. -/
theorem trap_ratio (hz : 0 < z) (hv : 0 < v)
    (hx : 0 ≤ x) (_h : w-z ≤ v+x) (hxy : x ≤ y) :
    trap w z (v-x) * trap w z (v+y) ≤ trap w z (v-y) * trap w z (v+x) := by
  by_cases he : w+z ≤ v+y
  · have h₀ : trap w z (v+y) = 0 := by
      unfold trap
      rw [max_eq_right (by linarith [le_abs_self (v+y)] : w+z-|v+y| ≤ 0),
        min_eq_right (by linarith : 0 ≤ 2*z)]
    rw [h₀,mul_zero]
    exact mul_nonneg (trap_nonneg hz _ _) (trap_nonneg hz _ _)
  have ha : x-v ∈ Set.Ioo (-(w+z)) (w+z) := ⟨by linarith,by linarith⟩
  have hb : v+y ∈ Set.Ioo (-(w+z)) (w+z) := ⟨by linarith,by linarith⟩
  have hd : 0 < 2*v + (y-x) := by linarith
  let m := 2*v/(2*v + (y-x))
  let n := (y-x)/(2*v + (y-x))
  have hm : 0 ≤ m := div_nonneg (by linarith) hd.le
  have hn : 0 ≤ n := div_nonneg (by linarith) hd.le
  have hmn : m+n = 1 := by unfold m n;rw [← add_div,div_self hd.ne']
  have h₁ := (trap_log_concave hz w).2 ha hb hm hn hmn
  have h₂ := (trap_log_concave hz w).2 ha hb hn hm ((add_comm _ _).trans hmn)
  simp only [smul_eq_mul] at h₁ h₂
  rw [show m*(x-v)+n*(v+y) = y-v by unfold m n;field_simp;ring] at h₁
  rw [show n*(x-v)+m*(v+y) = v+x by unfold m n;field_simp;ring] at h₂
  rw [show v-x = -(x-v) by ring,show v-y = -(y-v) by ring,trap_even,trap_even]
  have hp := trap_pos hz (abs_lt.mpr ha)
  have hq := trap_pos hz (abs_lt.mpr hb)
  have hr := trap_pos hz (show |y-v| < w+z by rw [abs_lt];constructor <;> linarith)
  have hs := trap_pos hz (show |v+x| < w+z by rw [abs_lt];constructor <;> linarith)
  rw [← Real.log_le_log_iff (mul_pos hp hq) (mul_pos hr hs), Real.log_mul hp.ne' hq.ne',
    Real.log_mul hr.ne' hs.ne']
  linarith only [h₁,h₂,congrArg (fun t => t*Real.log (trap w z (x-v))) hmn,
    congrArg (fun t => t*Real.log (trap w z (v+y))) hmn]

private theorem bar_flank (hz : 0 < z) (hw : z < w) (hv : 0 < v)
    (hu : u ∈ {u : ℝ | 0 ≤ u ∧ |v-u| < w+z}) (h : w-z ≤ v+u) :
    bar w z v u =
      (w-z) - ((w-z)-clip w z (v-u)) * (trap w z (v-u) / mass w z v u) := by
  have ht : clip w z (v+u) = w-z := by
    unfold clip
    rw [min_eq_right h, max_eq_right (by linarith : z-w ≤ w-z)]
  unfold bar
  rw [ht, ← mul_div_assoc, div_eq_iff (mass_pos hz hw hv hu).ne',
      sub_mul _ _ (mass w z v u), div_mul_cancel₀ _ (mass_pos hz hw hv hu).ne']
  unfold mass
  ring

private theorem bar_flank_anti (hz : 0 < z) (hw : z < w) (hv : 0 < v)
    (hx : x ∈ {u : ℝ | 0 ≤ u ∧ |v-u| < w+z})
    (hy : y ∈ {u : ℝ | 0 ≤ u ∧ |v-u| < w+z})
    (h : w-z ≤ v+x) (hxy : x ≤ y) : bar w z v y ≤ bar w z v x := by
  have hr : trap w z (v-x) / mass w z v x ≤ trap w z (v-y) / mass w z v y := by
    rw [div_le_div_iff₀ (mass_pos hz hw hv hx) (mass_pos hz hw hv hy)]
    unfold mass
    linarith only [trap_ratio hz hv hx.1 h hxy]
  have hc : clip w z (v-y) ≤ clip w z (v-x) :=
    max_le_max le_rfl (min_le_min (sub_le_sub_left hxy _) le_rfl)
  have h₀ : clip w z (v-y) ≤ w-z :=
    max_le (by linarith) (min_le_right _ _)
  rw [bar_flank hz hw hv hy (by linarith), bar_flank hz hw hv hx h]
  exact sub_le_sub_left (mul_le_mul (sub_le_sub_left hc _) hr
    (div_nonneg (trap_nonneg hz _ _) (mass_pos hz hw hv hx).le) (sub_nonneg.mpr h₀)) _

theorem bar_anti (hz : 0 < z) (hw : z < w) (hv : 0 < v) :
    AntitoneOn (bar w z v) {u : ℝ | 0 ≤ u ∧ |v-u| < w+z} := by
  intro x hx y hy hxy
  rcases le_total (w-z) (v+x) with h | h
  · exact bar_flank_anti hz hw hv hx hy h hxy
  rw [bar_plateau hz hv hx.1 h]
  rcases le_total (v+y) (w-z) with h' | h'
  · exact (bar_plateau hz hv hy.1 h').le
  let a := w-z-v
  have ha : 0 ≤ a := by unfold a; linarith [hx.1]
  have he : v+a = w-z := by unfold a; ring
  have ha' : |v-a| < w+z := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hab := bar_flank_anti hz hw hv (x := a) ⟨ha,ha'⟩ hy he.ge (by linarith)
  rwa [bar_plateau hz hv ha he.le] at hab

theorem trap_continuous (w z : ℝ) : Continuous (trap w z) :=
  continuous_const.min ((continuous_const.sub continuous_id.abs).max continuous_const)

theorem clip_continuous (w z : ℝ) : Continuous (clip w z) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem mass_continuous (w z v : ℝ) : Continuous (mass w z v) :=
  ((trap_continuous w z).comp (continuous_const.sub continuous_id)).add
    ((trap_continuous w z).comp (continuous_const.add continuous_id))

theorem bar_continuous (hz : 0 < z) (hw : z < w) (hv : 0 < v) :
    ContinuousOn (bar w z v) {u : ℝ | 0 ≤ u ∧ |v-u| < w+z} := by
  have hc := (clip_continuous w z).mul (trap_continuous w z)
  have h₁ : Continuous (fun x : ℝ => v-x) := continuous_const.sub continuous_id
  have h₂ : Continuous (fun x : ℝ => v+x) := continuous_const.add continuous_id
  exact ((hc.comp h₁).add (hc.comp h₂)).continuousOn.div
    (mass_continuous w z v).continuousOn (fun _ hu => (mass_pos hz hw hv hu).ne')

theorem trap_outside (hz : 0 < z) (h : w+z ≤ |x|) : trap w z x = 0 := by
  unfold trap
  rw [max_eq_right (by linarith : w+z-|x| ≤ 0), min_eq_right (by linarith : 0 ≤ 2*z)]

def barExt (w z v u : ℝ) := if w+z ≤ v+u then clip w z (v-u) else bar w z v u

theorem barExt_eq (hz : 0 < z) (hw : z < w) (hv : 0 < v)
    (hu : u ∈ {u : ℝ | 0 ≤ u ∧ |v-u| < w+z}) :
    barExt w z v u = bar w z v u := by
  unfold barExt
  split
  · rename_i h
    have he := trap_outside hz (h.trans (le_abs_self _))
    rw [bar,eq_div_iff (mass_pos hz hw hv hu).ne',mass,he,mul_zero,add_zero,add_zero]
  rfl

theorem barExt_cont (hz : 0 < z) (hw : z < w) (hv : 0 < v) :
    ContinuousOn (barExt w z v) (Set.Ici 0) := by
  have hc : Continuous (fun u => clip w z (v-u)) :=
    (clip_continuous w z).comp (continuous_const.sub continuous_id)
  rcases le_or_gt (w+z) v with hv'|hv'
  · exact hc.continuousOn.congr (fun u hu => if_pos (by
      have hu' : 0 ≤ u := hu
      linarith))
  intro u hu
  rcases lt_or_ge u (v+w+z) with hl|hl
  · let S := {r : ℝ | 0 ≤ r ∧ |v-r| < w+z}
    have hs : u ∈ S := ⟨hu,abs_lt.mpr ⟨by linarith,by have hu' : 0 ≤ u := hu;linarith⟩⟩
    have h : ContinuousOn (barExt w z v) S :=
      (bar_continuous hz hw hv).congr (fun _ h => barExt_eq hz hw hv h)
    apply (h u hs).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hl)] with t ht ht'
    exact ⟨ht,abs_lt.mpr ⟨by linarith [show t < v+w+z from ht'],by
      have : 0 ≤ t := ht
      linarith⟩⟩
  apply ContinuousAt.continuousWithinAt
  apply hc.continuousAt.congr
  filter_upwards [lt_mem_nhds (by linarith : w+z-v < u)] with t ht
  exact (if_pos (by linarith : w+z ≤ v+t)).symm

theorem barExt_right (hz : 0 < z) (_hw : z < w) (hv : 0 < v) :
    barExt w z v (v+w+z) = z-w := by
  rw [barExt,if_pos (by linarith : w+z ≤ v+(v+w+z)),clip]
  exact max_eq_left ((min_le_left _ _).trans (by linarith))

theorem bar_right_limit (hz : 0 < z) (hw : z < w) (hv : 0 < v) :
    Filter.Tendsto (bar w z v) (nhdsWithin (v+w+z) (Set.Iio (v+w+z))) (𝓝 (z-w)) := by
  have h := (barExt_cont hz hw hv).continuousAt
    (Ici_mem_nhds (by linarith : 0 < v+w+z))
  rw [ContinuousAt,barExt_right hz hw hv] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by linarith : v < v+w+z))] with u hu hu'
  have hu₀ : v < u := hu'
  have hu₁ : u < v+w+z := hu
  exact barExt_eq hz hw hv ⟨by linarith,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem barExt_left (hz : 0 < z) (hw : z < w) (hv : w+z ≤ v) (hu : 0 ≤ u)
    (hl : u ≤ v - (w+z)) : barExt w z v u = w-z := by
  rw [barExt, if_pos (by linarith : w+z ≤ v+u),clip,min_eq_right (by linarith : w-z ≤ v-u),
    max_eq_right (by linarith : z-w ≤ w-z)]

theorem bar_left_limit (hz : 0 < z) (hw : z < w) (hv : 0 < v) (hl : w+z ≤ v) :
    Filter.Tendsto (bar w z v) (nhdsWithin (v-(w+z)) (Set.Ioi (v-(w+z)))) (𝓝 (w-z)) := by
  have hn : 0 ≤ v-(w+z) := sub_nonneg.mpr hl
  have h := (barExt_cont hz hw hv) (v-(w+z)) hn
  rw [ContinuousWithinAt,barExt_left hz hw hl hn le_rfl] at h
  refine (h.mono_left (nhdsWithin_mono _ (fun r hr => hn.trans (le_of_lt hr)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by linarith : v-(w+z) < v))] with u hu hu'
  have hu₀ : v-(w+z) < u := hu
  have hu₁ : u < v := hu'
  exact barExt_eq hz hw hv ⟨by linarith,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem bar_root (hz : 0 < z) (hw : z < w) (hv : 0 < v) :
    ∃ d ∈ Set.Ico v (v+w+z), bar w z v d = 0 := by
  have hv₁ : v ∈ {u : ℝ | 0 ≤ u ∧ |v-u| < w+z} :=
    ⟨hv.le,by rw [sub_self,abs_zero]; linarith⟩
  have hv₀ : 0 ≤ barExt w z v v := by
    rw [barExt_eq hz hw hv hv₁]
    have hc : 0 ≤ clip w z (v-v) := le_max_of_le_right (le_min (by linarith) (by linarith))
    have hc' : 0 ≤ clip w z (v+v) := le_max_of_le_right (le_min (by linarith) (by linarith))
    exact div_nonneg (add_nonneg (mul_nonneg hc (trap_nonneg hz _ _))
      (mul_nonneg hc' (trap_nonneg hz _ _))) (mass_pos hz hw hv hv₁).le
  have hr := (bar_right_limit hz hw hv).eventually
    (gt_mem_nhds (by linarith : z-w < 0))
  have ht : ∀ᶠ x in nhdsWithin (v+w+z) (Set.Iio (v+w+z)), v < x :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : v < v+w+z))
  obtain ⟨x,hx,hlt,hneg⟩ := (ht.and ((show ∀ᶠ x in nhdsWithin (v+w+z) (Set.Iio (v+w+z)), x < v+w+z from self_mem_nhdsWithin).and hr)).exists
  have hlt' : x < v+w+z := hlt
  have hxneg : barExt w z v x < 0 := by
    rw [barExt_eq hz hw hv ⟨by linarith,abs_lt.mpr ⟨by linarith,by linarith⟩⟩]
    exact hneg
  obtain ⟨d,hd,hd₀⟩ := intermediate_value_Icc' hx.le
    ((barExt_cont hz hw hv).mono fun _ h => hv.le.trans h.1)
    (show (0:ℝ) ∈ Set.Icc (barExt w z v x) (barExt w z v v) from ⟨hxneg.le,hv₀⟩)
  have hd' := hd.2.trans_lt hlt'
  exact ⟨d,⟨hd.1,hd'⟩,(barExt_eq hz hw hv ⟨hv.le.trans hd.1,
    abs_lt.mpr ⟨by linarith,by linarith [hd.1]⟩⟩).symm.trans hd₀⟩

theorem bar_upper_bound (hz : 0 < z) (hw : z < w) (hv : 0 < v)
    (hu : u ∈ {u : ℝ | 0 ≤ u ∧ |v-u| < w+z}) :
    bar w z v u ≤ w-z := by
  have hclip (t : ℝ) : clip w z t ≤ w-z := max_le (by linarith) (min_le_right _ _)
  unfold bar
  rw [div_le_iff₀ (mass_pos hz hw hv hu)]
  unfold mass
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (hclip _) (trap_nonneg hz _ _))
    (mul_le_mul_of_nonneg_right (hclip _) (trap_nonneg hz _ _))

end
end Lp.Width

