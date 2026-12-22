import SpaceDensity
import SpaceCombine
import SpaceDifferentiation
import FullDensity

/-! Section 3, the block lemma on Euclidean three-space. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Space
open Layers
variable {p a : ℝ} {l : List ℝ}

theorem vector_unit (hp : 2 < p) (ha : 0 < a) : (∫ z, vector p a z) = 1 := by
  have h : f p a = fun x => a⁻¹ * f p 1 (x * a⁻¹) := by
    ext1 x
    rw [f,f,div_one,div_one,div_eq_mul_inv,div_eq_mul_inv]
    ring
  rw [(vector_valid hp ha).mass,funext (fun t => (plane_mass hp ha t).2),h,
    integral_const_mul,Measure.integral_comp_mul_right,inv_inv,abs_of_pos ha,
    f_mass hp,smul_eq_mul,mul_one,inv_mul_cancel₀ ha.ne']

def block (p : ℝ) : List ℝ → ℝ → E 3 → ℝ
  | [], a => vector p a
  | b :: l, a => convolve (vector p a) (block p l b)

theorem block_ok (hp : 2 < p) (ha : 0 < a) (hl : ∀ b ∈ l, 0 < b) :
    Valid (block p l a) ∧ (∫ z, block p l a z) = 1 ∧
    ∀ H : ℝ → ℝ, Continuous H → ∀ B : ℝ, (∀ x, ‖H x‖ ≤ B) →
      sweep p (a :: l) H = act (marginal (block p l a)) H := by
  induction l generalizing a with
  | nil =>
    rw [block]
    refine ⟨vector_valid hp ha,vector_unit hp ha,fun H _ _ _ => ?_⟩
    rw [funext (fun t => (plane_mass hp ha t).2)]
    exact plus_act p ha H
  | cons b l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨hi,hu,he⟩ := ih hl.1 hl.2
    have hv := vector_valid hp ha
    rw [block]
    refine ⟨hv.combine hi,hv.unit hi (vector_unit hp ha) hu,fun H hH B hB => ?_⟩
    rw [sweep_cons,plus_act p ha,he H hH B hB,marginal_convolve hv hi,
      funext (fun t => (plane_mass hp ha t).2),act_assoc (f_nice hp ha) hi.nice hH hB]

theorem positive_list (hl : Bundle p l) : ∀ a ∈ l, 0 < a := by
  induction hl with
  | nil => simp
  | pair ha _ ih => exact List.forall_mem_cons.mpr ⟨ha,List.forall_mem_cons.mpr ⟨ha,ih⟩⟩
  | triple ha hb hc _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨ha,List.forall_mem_cons.mpr ⟨hb,List.forall_mem_cons.mpr ⟨hc,ih⟩⟩⟩

variable {F G : E 3 → ℝ}

/-- Reflection in the perpendicular bisector after choosing the radial axis. -/
def bisector (a b : ℝ) (z : E 3) := pt (a+b-(split z).1) (split z).2

theorem bisector_pt (a b t : ℝ) (w : E 2) :
    bisector a b (pt t w) = pt (a+b-t) w := by
  simp [bisector,pt]

theorem bisector_preserves (a b : ℝ) : MeasurePreserving (bisector a b) :=
  split_preserves.symm.comp ((((measurePreserving_add_left (volume : Measure ℝ) (a+b)).comp
    (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving).prod
    (MeasurePreserving.id (volume : Measure (E 2)))).comp split_preserves)

theorem bisector_int (a b : ℝ) {H : E 3 → ℝ} (hi : Integrable H) :
    (∫ z, H (bisector a b z)) = ∫ z, H z := by
  have hi' : Integrable (fun z => H (bisector a b z)) :=
    (bisector_preserves a b).integrable_comp_of_integrable hi
  rw [split_integral _ hi',
    split_integral H hi]
  simp only [bisector_pt]
  exact integral_sub_left_eq_self (fun t => ∫ w, H (pt t w)) volume (a+b)

theorem axis_norm (u : ℝ) (hu : 0 ≤ u) : ‖pt u 0‖ = u :=
  (sq_eq_sq₀ (norm_nonneg _) hu).mp (by rw [pt_norm,norm_zero];ring)

open scoped RealInnerProductSpace in
private theorem mirror_nearer {x y z : E 3} (hxy : ‖x‖ < ‖y‖)
    (hz : ‖x-z‖ < ‖y-z‖) :
    ‖z‖ < ‖y + Submodule.reflection (ℝ ∙ (y-x))ᗮ (z-x)‖ := by
  let n := y-x
  let e := Submodule.reflection (ℝ ∙ n)ᗮ
  let R (u : E 3) := y + e (u-x)
  have hn : 0 < ‖n‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun h : y = x => hxy.ne (congrArg norm h.symm)))) _
  let q := ⟪n,x⟫ / ‖n‖^2
  let t := 1 + q + q
  have ht : t * ‖n‖^2 = ‖y‖^2-‖x‖^2 := by
    unfold t q
    rw [add_mul,add_mul,one_mul,div_mul_cancel₀ _ hn.ne']
    unfold n
    rw [norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq]
    ring
  have hp : 0 < t := by
    apply pos_of_mul_pos_left _ hn.le
    rw [ht]
    exact sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hxy)
  have ho : R 0 = t • n := by
    unfold R t
    rw [zero_sub,map_neg,add_smul,add_smul,one_smul]
    unfold e
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
      neg_neg,two_smul]
    rw [RCLike.ofReal_real_eq_id,id_eq]
    unfold q n
    abel
  have hflip : e n = -n := Submodule.reflection_orthogonalComplement_singleton_eq_neg n
  have he : R (R z) = z := by
    change y + e (y + e (z-x)-x) = z
    rw [show y + e (z-x)-x = n + e (z-x) by unfold n;abel,map_add,hflip]
    have he' : e (e (z-x)) = z-x := Submodule.reflection_reflection _ _
    rw [he']
    unfold n
    abel
  have hd : ‖R z‖ = ‖R 0 - z‖ := by
    calc
      _ = ‖e ((0-x)-(R z-x))‖ := by rw [e.norm_map,show (0-x)-(R z-x) = -(R z) by abel,norm_neg]
      _ = ‖R 0 - z‖ := by
        rw [map_sub]
        conv_rhs => rw [← he]
        simp only [R,add_sub_add_left_eq_sub]
  have hgap := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hz
  rw [norm_sub_sq_real,norm_sub_sq_real] at hgap
  have hgap' : 0 < ‖y‖^2-‖x‖^2-2*⟪n,z⟫ := by
    unfold n
    rw [inner_sub_left]
    linarith
  change ‖z‖ < ‖R z‖
  rw [hd,ho,← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_sq_real,
    norm_smul,Real.norm_of_nonneg hp.le,real_inner_smul_left]
  nlinarith only [mul_pos hp hgap',congrArg (fun v => t*v) ht]

theorem reflection_conv (hf : Valid F) (hg : Valid G)
    (hf' : ∀ x y : E 3, ‖x‖ < ‖y‖ → F y < F x)
    (hg' : ∀ x y : E 3, ‖x‖ < ‖y‖ → G y < G x) :
    ∀ x y : E 3, ‖x‖ < ‖y‖ → convolve F G y < convolve F G x := by
  intro x y hxy
  let n := y-x
  let e := Submodule.reflection (ℝ ∙ n)ᗮ
  let R (u : E 3) := y + e (u-x)
  let H := {z : E 3 | ‖x-z‖ < ‖y-z‖}
  let K := {z : E 3 | ‖y-z‖ < ‖x-z‖}
  let D (z : E 3) := F z * (G (x-z) - G (y-z))
  have hH : IsOpen H := isOpen_lt (by fun_prop) (by fun_prop)
  have hK : IsOpen K := isOpen_lt (by fun_prop) (by fun_prop)
  have h₀ : (0 : E 3) ∈ H := by simpa [H] using hxy
  have hR : MeasurePreserving R := by
    simpa only [Function.comp_def, R,sub_eq_add_neg] using
      (measurePreserving_add_left volume y).comp
        (e.measurePreserving.comp (measurePreserving_add_right volume (-x)))
  have hRi (L : E 3 → ℝ) : (∫ z, L (R z)) = ∫ z, L z := by
    have h := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
      (fun u => L (y+u))
    exact (integral_sub_right_eq_self (μ := volume) (fun t => L (y + e t)) x).trans
      (h.trans (integral_add_left_eq_self L y))
  have hswap (z : E 3) : ‖x - R z‖ = ‖y-z‖ ∧ ‖y - R z‖ = ‖x-z‖ := by
    have hflip : e n = -n := Submodule.reflection_orthogonalComplement_singleton_eq_neg n
    have h₁ : x - R z = e (y-z) := by
      rw [show y-z = n - (z-x) by unfold n;abel,map_sub,hflip]
      unfold R n
      abel
    have h₂ : y - R z = e (x-z) := by
      rw [show x-z = -(z-x) by abel,map_neg]
      unfold R
      abel
    rw [h₁,h₂,e.norm_map,e.norm_map]
    exact ⟨rfl,rfl⟩
  have hi (u : E 3) : Integrable (fun z => F z * G (u-z)) := by
    obtain ⟨B,hB⟩ := hg.bound
    have := hf.cont
    have := hg.cont
    apply (hf.integ.norm.mul_const B).mono' (by fun_prop)
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hD : Integrable D := by simpa only [D,mul_sub] using (hi x).sub (hi y)
  have hDR : Integrable (fun z => D (R z)) := hR.integrable_comp_of_integrable hD
  have hcut : D = H.indicator D + K.indicator D := by
    ext z
    rcases lt_trichotomy ‖x-z‖ ‖y-z‖ with h|h|h
    · simp [H,K,h,not_lt.mpr h.le]
    · simp [H,K,D,h,hg.rad _ _ h]
    · simp [H,K,h,not_lt.mpr h.le]
  have hcomp : K.indicator D ∘ R = H.indicator (fun z => D (R z)) := by
    ext z
    simp only [Function.comp_apply,indicator, K,H,mem_setOf_eq,(hswap z).1,(hswap z).2]
  have hsplit : (∫ z, D z) = ∫ z in H, D z + D (R z) := by
    calc
      _ = ∫ z, (H.indicator D + K.indicator D) z := congrArg (fun L => ∫ z, L z) hcut
      _ = _ := by
        simp only [Pi.add_apply]
        rw [integral_add (hD.indicator hH.measurableSet) (hD.indicator hK.measurableSet),
          ← hRi (K.indicator D)]
        change (∫ z, H.indicator D z) + (∫ z, (K.indicator D ∘ R) z) = _
        rw [hcomp,integral_indicator hH.measurableSet,integral_indicator hH.measurableSet,
          integral_add hD.integrableOn hDR.integrableOn]
  have hpos (z : E 3) (hz : z ∈ H) : 0 < D z + D (R z) := by
    have he : D z + D (R z) = (F z - F (R z)) * (G (x-z) - G (y-z)) := by
      unfold D
      rw [hg.rad _ _ (hswap z).1,hg.rad _ _ (hswap z).2]
      ring
    rw [he]
    exact mul_pos (sub_pos.mpr (hf' _ _ (mirror_nearer hxy hz))) (sub_pos.mpr (hg' _ _ hz))
  have hh : 0 < ∫ z, D z := by
    rw [hsplit]
    have hn : ∀ᵐ z ∂volume.restrict H, 0 ≤ D z + D (R z) :=
      (ae_restrict_mem hH.measurableSet).mono fun z hz => (hpos z hz).le
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn (hD.add hDR).integrableOn).mpr
    exact lt_of_lt_of_le (hH.measure_pos volume ⟨0,h₀⟩)
      (measure_mono fun z hz => ⟨(hpos z hz).ne',hz⟩)
  have he : (∫ z, D z) = convolve F G x - convolve F G y := by
    simp only [D,mul_sub,convolve,integral_sub (hi x) (hi y)]
  exact sub_pos.mp (he ▸ hh)


theorem strict_marginal_of_radial (hf : Valid F) (hunit : (∫ x, F x) = 1)
    (hd : ∀ x y : E 3, ‖x‖ < ‖y‖ → F y < F x) :
    StrictConvexOn ℝ (Ici 0) (fun y => marginal F (√y)) := by
  have hder := fun {y : ℝ} (hy : 0 ≤ y) =>
    root_marginal_from_radial hf.cont hf.rad hunit hy
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ici _)
    (fun _ ht => (hder ht).continuousWithinAt)
  rw [interior_Ici]
  intro u hu v hv huv
  have h₁ : 0 < u := hu
  have h₂ : 0 < v := hv
  rw [((hder h₁.le).hasDerivAt (Ici_mem_nhds h₁)).deriv,
      ((hder h₂.le).hasDerivAt (Ici_mem_nhds h₂)).deriv]
  apply mul_lt_mul_of_neg_left _ (neg_neg_of_pos pi_pos)
  apply hd
  rw [axis_norm _ (sqrt_nonneg _),axis_norm _ (sqrt_nonneg _)]
  exact sqrt_lt_sqrt h₁.le huv

theorem convolve_assoc {F G H : E 3 → ℝ} (hf : Valid F) (hg : Valid G) (hh : Valid H) :
    convolve F (convolve G H) = convolve (convolve F G) H := by
  have hf' := hf.combine (hg.combine hh)
  have hg' := (hf.combine hg).combine hh
  obtain ⟨B,hB⟩ := hh.nice.bound
  have hm : marginal (convolve F (convolve G H)) = marginal (convolve (convolve F G) H) := by
    rw [marginal_convolve hf (hg.combine hh),marginal_convolve (hf.combine hg) hh,
      marginal_convolve hf hg,marginal_convolve hg hh,act_assoc hf.nice hg.nice hh.nice.cont hB]
  have hprim : EqOn (primitive (convolve F (convolve G H)))
      (primitive (convolve (convolve F G) H)) (Ici 0) := by
    intro y hy
    simpa only [marginal_primitive hf',marginal_primitive hg',Real.sq_sqrt hy] using
      congrFun hm (√y)
  ext1 x
  have hy := sq_nonneg ‖x‖
  have hD := (prim_diff hf'.cont _).hasDerivWithinAt.congr hprim.symm (hprim.symm hy)
  have hK := (uniqueDiffWithinAt_Ici (‖x‖^2)).eq_deriv _ (hD.mono (Ici_subset_Ici.mpr hy))
    (prim_diff hg'.cont _).hasDerivWithinAt
  rw [radial_kernel hf'.rad x,radial_kernel hg'.rad x]
  exact mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_pos.ne') hK

theorem block_append (hp : 2 < p) (ha : 0 < a) (hl : ∀ x ∈ l, 0 < x)
    {b : ℝ} {w : List ℝ} (hb : 0 < b) (hw : ∀ x ∈ w, 0 < x) :
    block p (l ++ b::w) a = convolve (block p l a) (block p w b) := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨hc,hl⟩ := List.forall_mem_cons.mp hl
    rw [List.cons_append,block,block,ih hc hl]
    exact convolve_assoc (vector_valid hp ha) (block_ok hp hc hl).1 (block_ok hp hb hw).1

def falling (p : ℝ) : List ℝ → Prop
  | [] => True
  | a :: l => ∀ x y : E 3, ‖x‖ < ‖y‖ → block p l a y < block p l a x

theorem falling_append (hp : 2 < p) (ha : 0 < a) (hl : ∀ x ∈ l, 0 < x)
    {w : List ℝ} (hw : ∀ x ∈ w, 0 < x) (hd : falling p (a::l)) (he : falling p w) :
    falling p (a::(l ++ w)) := by
  cases w with
  | nil => simpa using hd
  | cons b w =>
    obtain ⟨hb,hw⟩ := List.forall_mem_cons.mp hw
    rw [falling,block_append hp ha hl hb hw]
    exact reflection_conv (block_ok hp ha hl).1 (block_ok hp hb hw).1 hd he

theorem single_falling (hp : 2 < p) (ha : 0 < a) (hl : ∀ x ∈ l, 0 < x)
    (hr : Realizes (sweep p (a :: l))) : falling p (a::l) := by
  obtain ⟨hf,_,hact⟩ := block_ok hp ha hl
  obtain ⟨G,hG,he⟩ := hr
  have h := act_unique hf.nice hG.nice
    (fun H hH B hB => (hact H hH B hB).symm.trans (he H hH B hB))
  apply radial_strict hf
  rw [h]
  exact hG.strict.congr (fun y hy => congrArg G (Real.sq_sqrt (show 0 ≤ y from hy)).symm)

theorem bundle_falling (hp : 2 < p) (hl : Bundle p l) : falling p l := by
  induction hl with
  | nil => trivial
  | @pair a l ha hl ih =>
    have h : Realizes (sweep p [a,a]) := by
      have he : sweep p [a,a] = fun H => act (f p a) (act (f p a) H) := by
        funext H
        rw [sweep_cons,sweep_cons,plus_act p ha,plus_act p ha]
        rfl
      rw [he]
      exact pair_realizes hp ha
    have ht : ∀ x ∈ [a], 0 < x := by simp [ha]
    exact falling_append hp ha ht (positive_list hl) (single_falling hp ha ht h) ih
  | @triple a b c l ha hb hc ht hl ih =>
    have h : Realizes (sweep p [a,b,c]) := by
      have he : sweep p [a,b,c] =
          fun H => act (f p a) (act (f p b) (act (f p c) H)) := by
        funext H
        rw [sweep_cons,sweep_cons,sweep_cons,plus_act p ha,plus_act p hb,plus_act p hc]
        rfl
      rw [he]
      exact triple_realizes hp ha hb hc ht
    have hw : ∀ x ∈ [b,c], 0 < x := by simp [hb,hc]
    exact falling_append hp ha hw (positive_list hl) (single_falling hp ha hw h) ih

theorem blocks (hp : 2 < p) (hl : Bundle p (a :: l)) :
    Valid (block p l a) ∧ (∫ z, block p l a z) = 1 ∧
    (∀ x y : E 3, ‖x‖ < ‖y‖ → block p l a y < block p l a x) ∧
    StrictConvexOn ℝ (Ici 0) (fun y => marginal (block p l a) (√y)) := by
  obtain ⟨ha,hl'⟩ := List.forall_mem_cons.mp (positive_list hl)
  obtain ⟨hf,hu,_⟩ := block_ok hp ha hl'
  have hd := bundle_falling hp hl
  exact ⟨hf,hu,hd,strict_marginal_of_radial hf hu hd⟩

end Lp.Space
end

#print axioms Lp.Space.block_ok
#print axioms Lp.Space.blocks
