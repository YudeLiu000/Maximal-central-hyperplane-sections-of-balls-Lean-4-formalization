import ExactArea
import SpaceSumLaw
import SmoothRay
import ArcRegular

/-! Section 3 of the initial manuscript. All formulas are for its original domains. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Space
open Layers
variable {F : E 3 → ℝ}

theorem projection_radius (hr : IsRadial F) (t : ℝ) :
    marginal F t = 2 * π * ∫ r in Ioi |t|, r * F (pt r 0) := by
  let g := (Ioi (t^2)).indicator (kernel F)
  have hs : (∫ x in Ioi (0:ℝ), g x) = ∫ x in Ioi (t^2), kernel F x := by
    rw [show g = (Ioi (t^2)).indicator (kernel F) from rfl, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (sq_nonneg t))]
  have h := integral_comp_rpow_Ioi_of_pos (g := g) (by norm_num : (0:ℝ) < 2)
  norm_num [Real.rpow_two,smul_eq_mul] at h
  rw [projection hr,← hs,← h]
  have hu : (∫ r in Ioi (0:ℝ), (Ioi |t|).indicator (fun x => x * F (pt x 0)) r) =
      ∫ r in Ioi |t|, r * F (pt r 0) := by
    rw [setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi (abs_nonneg t))]
  rw [← hu, mul_comm (2:ℝ) π, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr'
  have hpos : 0 < r := hr'
  have hiff : r^2 ∈ Ioi (t^2) ↔ r ∈ Ioi |t| := by
    rw [mem_Ioi,mem_Ioi,← sq_abs t]
    exact sq_lt_sq₀ (abs_nonneg t) hpos.le
  simp only [g,indicator,hiff,kernel,Real.sqrt_sq hpos.le]
  split <;> ring

variable {p a b : ℝ} {l l' : List ℝ}

theorem block_perm (hp : 2 < p) (ha : 0 < a) (hl : ∀ x ∈ l, 0 < x)
    (h : (a :: l).Perm (b :: l')) : block p l a = block p l' b := by
  have hb := List.forall_mem_cons.mp (show ∀ x ∈ b :: l', 0 < x from fun x hx =>
    (List.forall_mem_cons.mpr ⟨ha,hl⟩ : ∀ y ∈ a :: l, 0 < y) x (h.mem_iff.mpr hx))
  obtain ⟨hf,hu,he⟩ := block_ok hp ha hl
  obtain ⟨hg,hv,hj⟩ := block_ok hp hb.1 hb.2
  have hm : marginal (block p l a) = marginal (block p l' b) :=
    act_unique hf.nice hg.nice fun H hH B hB =>
      (he H hH B hB).symm.trans ((sweep_perm hp h ⟨hH,B,hB⟩).trans (hj H hH B hB))
  have hprim : EqOn (primitive (block p l a)) (primitive (block p l' b)) (Ici 0) := by
    intro y hy
    simpa only [marginal_primitive hf, marginal_primitive hg,Real.sq_sqrt hy] using
      congrFun hm (√y)
  ext1 x
  have hy := sq_nonneg ‖x‖
  have hD := (prim_diff hf.cont _).hasDerivWithinAt.congr
    hprim.symm (hprim.symm hy)
  have hK := (uniqueDiffWithinAt_Ici (‖x‖^2)).eq_deriv _ (hD.mono (Ici_subset_Ici.mpr hy))
    (prim_diff hg.cont _).hasDerivWithinAt
  rw [radial_kernel hf.rad x,radial_kernel hg.rad x]
  exact mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_pos.ne') hK

theorem blocks_permuted (hp : 2 < p) (hl : ∃ L, (a :: l).Perm L ∧ Bundle p L) :
    densityLaw (block p l a) = groupLaw p l a ∧
    Valid (block p l a) ∧ (∫ z, block p l a z) = 1 ∧
    (∀ x y : E 3, ‖x‖ < ‖y‖ → block p l a y < block p l a x) ∧
    StrictConvexOn ℝ (Ici 0) (fun y => marginal (block p l a) (√y)) := by
  obtain ⟨L,h,hL⟩ := hl
  obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp
    (show ∀ x ∈ a :: l, 0 < x from fun x hx => positive_list hL x (h.mem_iff.mp hx))
  refine ⟨groupLaw_eq hp ha ht,?_⟩
  cases L with
  | nil => simp at h
  | cons b l' =>
    rw [block_perm hp ha ht h]
    exact blocks hp hL
end Lp.Space

namespace Lp.Width
variable {p a b M z r c : ℝ} {m : ℕ} {d : Fin m → ℝ} {F : ℝ → ℝ}

theorem paired_derivative_closed (hp : 2 < p) (ha : 0 < a) (hr : 0 < r) (hs : r ≤ a^2)
    (hd : ∀ i, 0 < d i ∧ d i ≤ a) (h : BoundedShape F M) :
    -(Real.pi*a) * deriv (smoothRay p r d F) a =
      ∫ z, ∫ x, contribution Finset.univ F (ratio p a (r/a))
        (fun i => ratio p a (d i)) z x ∂productLaw m p a ∂law p a := by
  have hb := div_pos hr ha
  have hba : r/a ≤ a := (div_le_iff₀ ha).mpr (by nlinarith)
  letI := Layers.width_finite hp ha
  have h₀ : ∀ᵐ z ∂law p a, 0 ≤ ratio p a (r/a) z ∧ ratio p a (r/a) z ≤ (a/(r/a))^(p+1) := by
    filter_upwards [law_positive p a] with z hz
    exact ⟨(ratio_pos ha hb p z).le,ratio_max hp hb hba hz⟩
  rw [h.ray_identity hp ha hr (fun i => (hd i).1), law_change hp ha hb,
    pair_motion (A := averageMotion p d F) (h.average_int hp ha ha (fun i => (hd i).1))
      (h.average_swap p d) (ratio_meas p a (r/a)) h₀]
  apply integral_congr_ae
  filter_upwards [law_positive p a] with z hz
  exact (assembled_motion hp ha hb hba hd h hz).symm
end Lp.Width
end
#print axioms Lp.Space.projection_radius
#print axioms Lp.Space.root_marginal_from_radial
#print axioms Lp.Space.second_from_radial
#print axioms Lp.Space.block_perm
#print axioms Lp.Space.blocks_permuted
#print axioms Lp.Width.paired_derivative_closed
/-! Section 3, lines 355–361. S and its complement are the two classes
of coordinates. Their cardinalities are k and ℓ in the manuscript. -/
noncomputable section
open Real Set MeasureTheory
namespace Lp.TwoClasses
def A {n : ℕ} (p : ℝ) (a : E n) := sectionVol p a / (volume (ballP (n-1) p)).toReal
variable {n : ℕ} {p s : ℝ} {S : Finset (Fin n)} {i j : Fin n}

def denom (S : Finset (Fin n)) (s : ℝ) : ℝ :=
  (S.card:ℝ) + ((Sᶜ).card:ℝ) * s

def squares (S : Finset (Fin n)) (s : ℝ) (i : Fin n) : ℝ :=
  (if i ∈ S then 1 else s) / denom S s

def normal (S : Finset (Fin n)) (s : ℝ) := roots (squares S s)

def basis (i : Fin n) (j : Fin n) : ℝ := if i = j then 1 else 0

theorem drop_basis (h : i ≠ j) : dropDirection i j = basis j - basis i := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [basis,dropDirection,h.symm]
  by_cases hj : k = j
  · subst k
    simp [basis,dropDirection,h,h.symm]
  simp [basis,dropDirection,hi,hj,Ne.symm hi,Ne.symm hj]

theorem denom_pos (hi : i ∈ S) (hs : 0 < s) : 0 < denom S s := by
  have h : 0 < S.card := Finset.card_pos.mpr ⟨_,hi⟩
  unfold denom
  positivity

theorem squares_pos (hi : i ∈ S) (hs : 0 < s) (k : Fin n) : 0 < squares S s k := by
  apply div_pos _ (denom_pos hi hs)
  split <;> positivity

theorem normal_at (hs : 0 < s) (k : Fin n) :
    normal S s k = (if k ∈ S then 1 else √s)/√(denom S s) := by
  simp only [normal,roots,PiLp.toLp_apply,squares]
  split
  · rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  · rw [Real.sqrt_div hs.le]

theorem velocity_sum (S : Finset (Fin n)) (k : Fin n) :
    (∑ a ∈ S, ∑ b ∈ Sᶜ, dropDirection a b) k =
    if k ∈ S then -((Sᶜ).card:ℝ) else (S.card:ℝ) := by
  have hd : (∑ a ∈ S, ∑ b ∈ Sᶜ, dropDirection a b) =
      ∑ a ∈ S, ∑ b ∈ Sᶜ, (basis b - basis a) := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    exact drop_basis fun e => Finset.mem_compl.mp hb (e ▸ ha)
  rw [hd]
  simp only [Finset.sum_apply, Pi.sub_apply, basis]
  simp only [Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.mem_compl]
  split_ifs <;> first | contradiction | ring

theorem velocity (hi : i ∈ S) (hs : 0 < s) :
    HasDerivAt (squares S)
      (((denom S s)^2)⁻¹ • ∑ a ∈ S, ∑ b ∈ Sᶜ, dropDirection a b) s := by
  have hd : HasDerivAt (denom S) ((Sᶜ).card : ℝ) s := by
    simpa only [denom,mul_one] using
      (((hasDerivAt_id' s).const_mul ((Sᶜ).card : ℝ)).const_add (S.card:ℝ))
  apply hasDerivAt_pi.mpr
  intro k
  simp only [Pi.smul_apply,smul_eq_mul,velocity_sum,squares]
  split
  · convert (hasDerivAt_const s (1:ℝ)).fun_div hd (denom_pos hi hs).ne' using 1
    ring
  convert (hasDerivAt_id' s).fun_div hd (denom_pos hi hs).ne' using 1
  unfold denom
  ring

theorem symmetric {x : Fin n → ℝ} (h : DifferentiableAt ℝ (squaredVolume n p) x)
    (he : x i = x j) :
    fderiv ℝ (squaredVolume n p) x (basis i) =
      fderiv ℝ (squaredVolume n p) x (basis j) := by
  rcases eq_or_ne j i with e|e
  · rw [e]
  have ht := Arc.transfer_zero h e he.symm
  rw [drop_basis e,map_sub] at ht
  exact sub_eq_zero.mp ht

theorem speed (hp : 2 < p) (hi : i ∈ S) (hj : j ∈ Sᶜ) (hs : 0 < s) :
    (denom S s)^2 * deriv (fun t => A p (normal S t)) s =
      (S.card:ℝ) * ((Sᶜ).card:ℝ) *
        deriv (fun δ => A p (balance (normal S s) i j δ)) 0 := by
  have hn : normal S s ≠ 0 := by
    have h : 0 < normal S s i := Real.sqrt_pos.mpr (squares_pos hi hs i)
    intro e
    simp [e] at h
  change roots (squares S s) ≠ 0 at hn
  have hf : DifferentiableAt ℝ (squaredVolume n p) (squares S s) :=
    Arc.positive_squared_diff hp (squares_pos hi hs) hn
  let L := fderiv ℝ (squaredVolume n p) (squares S s)
  let D := (volume (ballP (n-1) p)).toReal
  have hij : i ≠ j := fun e => Finset.mem_compl.mp hj (e ▸ hi)
  have he : L (∑ a ∈ S, ∑ b ∈ Sᶜ, dropDirection a b) =
      (S.card:ℝ) * (((Sᶜ).card:ℝ) * L (dropDirection i j)) := by
    rw [map_sum]
    have ht : (∑ a ∈ S, ∑ b ∈ Sᶜ, L (dropDirection i j)) =
        (S.card:ℝ) * (((Sᶜ).card:ℝ) * L (dropDirection i j)) := by simp
    rw [← ht]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have ea : L (basis a) = L (basis i) := symmetric hf (by simp [squares,ha,hi])
    have eb : L (basis b) = L (basis j) :=
      symmetric hf (by simp [squares,Finset.mem_compl.mp hb,Finset.mem_compl.mp hj])
    rw [drop_basis (show a ≠ b from fun e => Finset.mem_compl.mp hb (e ▸ ha)),
      drop_basis hij,map_sub,map_sub,ea,eb]
  have ha := hf.hasFDerivAt.comp_hasDerivAt s (velocity hi hs)
  rw [map_smul,smul_eq_mul] at ha
  unfold L at he
  rw [he] at ha
  have hb := line_derivative hf (dropDirection i j) 0
  have hb' : (fun r : ℝ => squaredVolume n p (squares S s + (r-0) • dropDirection i j)) =
      (fun r => sectionVol p (balance (normal S s) i j r)) := by
    funext r
    rw [sub_zero,squaredVolume,roots_drop (fun k => (squares_pos hi hs k).le)]
    rfl
  rw [hb'] at hb
  have ha' : deriv (fun t => A p (normal S t)) s =
      ((denom S s)^2)⁻¹ * ((S.card:ℝ) * (((Sᶜ).card:ℝ) * L (dropDirection i j))) / D :=
    (ha.div_const D).deriv
  have hb'' : deriv (fun δ => A p (balance (normal S s) i j δ)) 0 =
      L (dropDirection i j) / D := (hb.div_const D).deriv
  rw [ha',hb'',← mul_div_assoc, mul_inv_cancel_left₀ (pow_ne_zero 2 (denom_pos hi hs).ne')]
  ring

end Lp.TwoClasses
end
#print axioms Lp.TwoClasses.velocity
#print axioms Lp.TwoClasses.speed
