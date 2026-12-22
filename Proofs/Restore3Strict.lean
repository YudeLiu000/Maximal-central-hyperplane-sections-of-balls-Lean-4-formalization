import ExactArea
import Exact3Layers
import Restore3Laplace

/-! Section 3, lines 583–593. For any list of further coefficients one
probability law absorbs the remaining summands, independently of the
two scales. Apply the identity principle to the resulting joint Laplace
transform on a fixed-product curve. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Space.Joint
open Layers PairKernel
variable {p a b r c x : ℝ} {ν μ : Measure (E 3)} [IsProbabilityMeasure ν]
  {m : ℕ} {v : Fin m → ℝ} {l : List ℝ}

theorem pair_ray_analytic (hp : 2 < p) (hr : 0 < r) :
    AnalyticOnNhd ℝ (ray (pairOrigin p ν) r) (Ioi 0) := by
  intro x hx
  change 0 < x at hx
  have hc : AnalyticAt ℂ Complex.log (x:ℂ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hx' : (x:ℂ) ∈ Complex.slitPlane := by simp [hx]
    filter_upwards [Complex.isOpen_slitPlane.eventually_mem hx'] with z hz
    exact differentiableAt_id.clog hz
  have hl : AnalyticAt ℝ Real.log x := by
    rw [show Real.log = Complex.reCLM ∘ Complex.log ∘ Complex.ofRealCLM from
      funext (fun y => (Complex.log_ofReal_re y).symm)]
    have hc' : AnalyticAt ℝ Complex.log (Complex.ofRealCLM x) := hc.restrictScalars
    exact (Complex.reCLM.analyticAt _).comp (hc'.comp (Complex.ofRealCLM.analyticAt _))
  have h₀ : AnalyticAt ℝ (fun x => p*log x) x := analyticAt_const.mul hl
  have h₁ : AnalyticAt ℝ (fun x => Real.exp (-(p*log x))) x :=
    h₀.neg.rexp
  have h₂ : AnalyticAt ℝ (fun x => r^(-p)*Real.exp (p*log x)) x :=
    analyticAt_const.mul (h₀.rexp)
  have hz : (Real.exp (-(p*log x)), r^(-p)*Real.exp (p*log x)) ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) :=
    ⟨Real.exp_pos _,mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _)⟩
  have h₃ := (joint_analytic (ν := ν) hp _ hz).comp
    (f := fun x => (Real.exp (-(p*log x)),r^(-p)*Real.exp (p*log x))) (h₁.prod h₂)
  refine ((analyticAt_const (v := amplitude p r * amplitude p 1)).mul h₃).congr ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  change _ = pairOrigin p ν y (r/y)
  rw [pair_transform hp hy (div_pos hr hy),mul_div_cancel₀ r hy.ne',
    ratio_power p hr hy,power_log p hy]
  rfl

private theorem average_add [IsProbabilityMeasure μ] {F : E 3 → ℝ} (hf : Valid F) :
    average ν (average μ F) = average (sumLaw ν μ) F := by
  funext z
  have hm : Measurable (fun y : E 3 × E 3 => y.1 + y.2) := by fun_prop
  have hc := hf.cont
  obtain ⟨B,hB⟩ := hf.bound
  have hi : Integrable (fun y : E 3 × E 3 => F (z-(y.1+y.2))) (ν.prod μ) := by
    apply (integrable_const B).mono' (by fun_prop)
    exact Eventually.of_forall fun _ => hB _
  unfold average sumLaw
  rw [integral_map hm.aemeasurable (by fun_prop),integral_prod _ hi]
  simp only [sub_add_eq_sub_sub]

theorem absorb (hp : 2 < p) (hl : ∀ u ∈ l, 0 < u) (ν : Measure (E 3))
    [IsProbabilityMeasure ν] :
    ∃ μ : Measure (E 3), IsProbabilityMeasure μ ∧ ∀ a b : ℝ, 0 < a → 0 < b →
      average ν (block p (l ++ [b]) a) 0 = pairOrigin p μ a b := by
  induction l generalizing ν with
  | nil => exact ⟨ν,inferInstance,fun _ _ _ _ => rfl⟩
  | cons d l ih =>
    obtain ⟨hd,hl'⟩ := List.forall_mem_cons.mp hl
    let ξ := densityLaw (vector p d)
    letI : IsProbabilityMeasure ξ := densityLaw_prob (vector_valid hp hd) (vector_unit hp hd)
    letI : IsProbabilityMeasure (sumLaw ν ξ) := Measure.isProbabilityMeasure_map
      (show Measurable (fun y : E 3 × E 3 => y.1 + y.2) by fun_prop).aemeasurable
    obtain ⟨μ,hμ,he⟩ := ih hl' (sumLaw ν ξ)
    refine ⟨μ,hμ,?_⟩
    intro a b ha hb
    have hlb : ∀ x ∈ l ++ [b], 0 < x := List.forall_mem_append.mpr ⟨hl',by simp [hb]⟩
    have hf := (block_ok hp ha hlb).1
    have hperm : (a::d::(l ++ [b])).Perm (d::a::(l ++ [b])) := List.Perm.swap _ _ _
    rw [List.cons_append, block_perm hp ha (List.forall_mem_cons.mpr ⟨hd,hlb⟩) hperm,
      block,← average_convolve (vector_valid hp hd),average_add hf]
    exact he a b ha hb

theorem origin_profile (hp : 2 < p) (h : RadialRemainder ν)
    (hv : ∀ i, 0 < v i ∧ v i ≤ c) :
    Profile (fun a b => sumDensity p ν v a b 0) c := by
  have hv' := fun i => (hv i).1
  obtain ⟨μ,hμ,hpair⟩ := absorb hp (pos_scales hv') ν
  letI := hμ
  letI := remainder_prob hp v
  let K' := K p (addLaw (firstCoord ν) (remainder p v))
  have he (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      sumDensity p ν v a b 0 = K' a b / (2*π) :=
    sumDensity_origin h.rotational hp ha hb hv'
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b ha hb
    exact (he a b ha hb).trans ((congrArg (fun z => z/(2*π))
      (K_swap _ hp ha hb)).trans (he b a hb ha).symm)
  · intro r hr x hx
    refine (pair_ray_analytic (ν := μ) hp hr x hx).congr ?_
    filter_upwards [lt_mem_nhds (mem_Ioi.mp hx)] with y hy
    exact (hpair y (r/y) hy (div_pos hr hy)).symm
  · intro r hr
    refine (pair_origin_decay (ν := μ) hp hr).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (hpair x (r/x) hx (div_pos hr hx)).symm
  · intro a b ha hb
    exact (pair_origin_pos (ν := μ) hp ha hb).trans_eq (hpair a b ha hb).symm
  intro r hr x hx hc hs y hxy
  exact spatial_weak hp h hr hx (fun i => ⟨(hv i).1, (hv i).2.trans hc⟩) hs hxy

theorem strict_from_joint (hp : 2 < p) (h : RadialRemainder ν)
    (hv : ∀ i, 0 < v i) (hr : 0 < r) :
    StrictAntiOn (fun a => sumDensity p ν v a (r/a) 0)
      {a | 0 < a ∧ r/a ≤ a ∧ ∀ i, v i ≤ a} := by
  rintro a ⟨ha,hb,hv'⟩ b _ hab
  exact (origin_profile hp h (fun i => ⟨hv i,hv' i⟩)).strict hr ha le_rfl
    (by rw [sq];exact (div_le_iff₀ ha).mp hb) hab

end Lp.Space.Joint
end
#print axioms Lp.Space.Joint.pair_ray_analytic
#print axioms Lp.Space.Joint.absorb
#print axioms Lp.Space.Joint.origin_profile
#print axioms Lp.Space.Joint.strict_from_joint

noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.TwoClasses
variable {n : ℕ} {p s : ℝ} {S : Finset (Fin n)} {i j : Fin n}

theorem normal_unit (hi : i ∈ S) (hs : 0 ≤ s) : ‖normal S s‖ = 1 := by
  have h : 0 < S.card := Finset.card_pos.mpr ⟨_,hi⟩
  have h₀ : 0 < denom S s := by unfold denom; positivity
  have he : ‖normal S s‖ ^ 2 = 1 := by
    rw [norm_sq]
    have hx (k : Fin n) : normal S s k ^ 2 = squares S s k := by
      apply Real.sq_sqrt
      apply div_nonneg _ h₀.le
      split <;> positivity
    simp_rw [hx]
    rw [← Finset.sum_add_sum_compl S]
    have h₁ : (∑ k ∈ S, squares S s k) = (S.card:ℝ) * (1/denom S s) := by
      rw [← nsmul_eq_mul,← Finset.sum_const]
      exact Finset.sum_congr rfl fun k hk => by simp [squares,hk]
    have h₂ : (∑ k ∈ Sᶜ, squares S s k) = ((Sᶜ).card:ℝ) * (s/denom S s) := by
      rw [← nsmul_eq_mul,← Finset.sum_const]
      exact Finset.sum_congr rfl fun k hk => by simp [squares,Finset.mem_compl.mp hk]
    rw [h₁,h₂,← mul_div_assoc,← mul_div_assoc,mul_one,← add_div]
    exact div_self h₀.ne'
  nlinarith [norm_nonneg (normal S s)]

theorem speed_right (hp : 2 < p) (hi : i ∈ S) (hj : j ∈ Sᶜ) (hs : 0 < s) :
    (denom S s)^2 * deriv (fun t => A p (normal S t)) s =
      (S.card:ℝ) * ((Sᶜ).card:ℝ) *
        derivWithin (fun δ => A p (balance (normal S s) i j δ)) (Ici 0) 0 := by
  have hn : roots (squares S s) ≠ 0 := by
    intro h
    have ht := normal_unit hi hs.le
    rw [normal,h,norm_zero] at ht
    exact zero_ne_one ht
  have hf : DifferentiableAt ℝ (squaredVolume n p) (squares S s) :=
    Arc.positive_squared_diff hp (squares_pos hi hs) hn
  have hd := line_derivative hf (dropDirection i j) 0
  have he : (fun r : ℝ => squaredVolume n p (squares S s + (r-0) • dropDirection i j)) =
      (fun r => sectionVol p (balance (normal S s) i j r)) := by
    funext r
    rw [sub_zero,squaredVolume,roots_drop (fun k => (squares_pos hi hs k).le)]
    rfl
  rw [he] at hd
  have hb := hd.div_const (volume (ballP (n-1) p)).toReal
  have hr : derivWithin (fun δ => A p (balance (normal S s) i j δ)) (Ici 0) 0 =
      deriv (fun δ => A p (balance (normal S s) i j δ)) 0 :=
    (hb.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).trans hb.deriv.symm
  rw [hr]
  exact speed hp hi hj hs

end Lp.TwoClasses
end
#print axioms Lp.TwoClasses.normal_unit
#print axioms Lp.TwoClasses.speed_right

noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Space
variable {p a b r : ℝ} {m : ℕ} {v : Fin m → ℝ}
    {l : List ℝ} {ν : Measure (E 3)} [IsProbabilityMeasure ν]

/-- The original fixed-product assertion, with both the independent law
and its continuous radial density explicitly identified. -/
theorem fixed_product (hp : 2 < p) (h : RadialRemainder ν) (hv : ∀ i, 0 < v i) (hr : 0 < r) :
    (∀ a b : ℝ, 0 < a → 0 < b →
      Valid (sumDensity p ν v a b) ∧ (∫ x, sumDensity p ν v a b x) = 1 ∧
      densityLaw (sumDensity p ν v a b) = weightedSumLaw p ν v a b) ∧
    StrictAntiOn (fun a => sumDensity p ν v a (r/a) 0)
      {a | 0 < a ∧ r/a ≤ a ∧ ∀ i, v i ≤ a} := by
  refine ⟨?_,Joint.strict_from_joint hp h hv hr⟩
  intro a b ha hb
  exact sumDensity_law h.rotational hp ha hb hv

end Lp.Space
end
#print axioms Lp.Space.fixed_product
