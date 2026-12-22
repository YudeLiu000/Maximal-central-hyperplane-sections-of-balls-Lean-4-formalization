import ExactConditional
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
noncomputable section
open Set Filter Topology MeasureTheory Real
namespace Lp.Layers.LocalArea
variable {n : ℕ} {p b : ℝ}

theorem Jnormal_cont (hp : 2 < p) : ContinuousAt Overlap.J p := by
  have hp' : 0 < p := by linarith
  have h : ContinuousAt (fun t : ℝ => 1+1/t) p :=
    continuousAt_const.add (continuousAt_const.div continuousAt_id hp'.ne')
  have hc : DifferentiableAt ℝ Real.Gamma (1+1/p) := by
    apply Real.differentiableAt_Gamma
    intro m
    exact ne_of_gt (lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg m)) (by positivity))
  exact hc.continuousAt.comp_of_eq h rfl

theorem c_cont (hp : 2 < p) : ContinuousAt c p := by
  have hp' : 0 < p := by linarith
  have h : 0 < Overlap.J p := Gamma_pos_of_pos (by positivity)
  exact (continuousAt_const.mul (Jnormal_cont hp)).inv₀ (mul_pos two_pos h).ne'

def wide (M x : ℝ) := M * exp 1 * exp (-(1*x^2))

theorem gaussian_control (hp : 2 < p) {M : ℝ} (hm : c p ≤ M) (x : ℝ) :
    f p 1 x ≤ wide M x := by
  have hc := c_pos hp
  have hs : x^2 ≤ 1+|x|^p := by
    rcases le_total 1 |x| with h | h
    · have hu := Real.rpow_le_rpow_of_exponent_le h hp.le
      rw [Real.rpow_two,sq_abs] at hu
      exact hu.trans (le_add_of_nonneg_left zero_le_one)
    have hu : |x|^2 ≤ 1 := pow_le_one₀ (abs_nonneg x) h
    rw [sq_abs] at hu
    exact hu.trans (le_add_of_nonneg_right (by positivity))
  rw [f,div_one,div_one,wide,mul_assoc,← Real.exp_add]
  exact mul_le_mul hm (Real.exp_le_exp.mpr (by linarith)) (exp_pos _).le (hc.le.trans hm)

theorem f_joint {Y : Type*} [TopologicalSpace Y] {y : Y} {r a t : Y → ℝ}
    (hr : ContinuousAt r y) (ha : ContinuousAt a y) (ht : ContinuousAt t y)
    (hp : 2 < r y) (hb : 0 < a y) :
    ContinuousAt (fun z => f (r z) (a z) (t z)) y :=
  ((c_cont hp |>.comp hr).div ha hb.ne').mul
    (((ht.div ha hb.ne').abs.rpow hr (.inr (by linarith))).neg.rexp)

theorem F_majorized (hp : 2 < p) {z : Z n} {M a : ℝ} (ha : 0 < a)
    (ht : a < z.1) (hc : c p < M) (y : X n) :
    ‖F p z y‖ ≤ (∏ i, wide M (y i))*(M/a) := by
  have hm := (c_pos hp).trans hc
  rw [F,norm_mul,Real.norm_of_nonneg (tensor_pos hp y).le]
  refine mul_le_mul ?_ ((f_norm hp (ha.trans ht) _).trans
    (div_le_div₀ hm.le hc.le ha ht.le)) (norm_nonneg _) ?_
  · unfold tensor
    exact Finset.prod_le_prod (fun i _ => (f_pos hp one_pos (y i)).le)
      (fun i _ => gaussian_control hp hc.le (y i))
  exact Finset.prod_nonneg fun _ _ => by unfold wide; positivity

theorem F_joint (hp : 2 < p) {z : Z n} (hz : 0 < z.1) (y : X n) :
    ContinuousAt (fun t : Z n × ℝ => F t.2 t.1 y) (z,p) := by
  have hd : ContinuousAt (fun t : Z n × ℝ => dot t.1.2 y) (z,p) := by unfold dot; fun_prop
  have hh : ContinuousAt (fun t : Z n × ℝ => f t.2 t.1.1 (dot t.1.2 y)) (z,p) :=
    f_joint continuousAt_snd continuousAt_fst.fst hd hp hz
  have hf (i : Fin n) : ContinuousAt (fun t : Z n × ℝ => f t.2 1 (y i)) (z,p) :=
    f_joint continuousAt_snd continuousAt_const continuousAt_const hp one_pos
  have ht : ContinuousAt (fun t : Z n × ℝ => tensor t.2 y) (z,p) := by
    unfold tensor
    suffices ∀ s : Finset (Fin n), ContinuousAt
        (fun t : Z n × ℝ => ∏ i ∈ s, f t.2 1 (y i)) (z,p) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuousAt_const]
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hf i).mul ih
  exact ht.mul hh

theorem wide_int (M : ℝ) (n : ℕ) :
    Integrable (fun y : X n => ∏ i, wide M (y i)) :=
  Integrable.fintype_prod (μ := fun _ => volume)
    (f := fun _ => wide M) (fun _ => by
      unfold wide
      simpa using (integrable_exp_neg_mul_sq one_pos).const_mul (M * exp 1))

theorem J_joint (hp : 2 < p) {z : Z n} (hz : 0 < z.1) :
    ContinuousAt (fun t : Z n × ℝ => J t.2 t.1) (z,p) := by
  let M := c p + 1
  let a := z.1/2
  have ha : 0 < a := half_pos hz
  have h₁ : ∀ᶠ t : Z n × ℝ in 𝓝 (z,p), a < t.1.1 :=
    continuousAt_fst.fst.eventually (lt_mem_nhds (half_lt_self hz))
  have h₂ : ∀ᶠ t : Z n × ℝ in 𝓝 (z,p), 2 < t.2 :=
    continuousAt_snd.eventually (lt_mem_nhds hp)
  have hc : ContinuousAt (fun t : Z n × ℝ => c t.2) (z,p) :=
    (c_cont hp).comp_of_eq continuousAt_snd rfl
  have h₃ : ∀ᶠ t : Z n × ℝ in 𝓝 (z,p), c t.2 < M :=
    hc.eventually (gt_mem_nhds (show c p < M by unfold M; linarith))
  have hm : ∀ᶠ t : Z n × ℝ in 𝓝 (z,p), AEStronglyMeasurable (F t.2 t.1) volume :=
    h₂.mono (fun t ht => (F_cont ht _).aestronglyMeasurable)
  have hb : ∀ᶠ t : Z n × ℝ in 𝓝 (z,p), ∀ᵐ y : X n,
      ‖F t.2 t.1 y‖ ≤ (∏ i, wide M (y i))*(M/a) := by
    filter_upwards [h₁,h₂,h₃] with t ht hp' hc'
    exact Eventually.of_forall (F_majorized hp' ha ht hc')
  exact continuousAt_of_dominated (F := fun t : Z n × ℝ => F t.2 t.1) hm hb
    ((wide_int M n).mul_const (M/a)) (Eventually.of_forall (F_joint hp hz))

open SmoothVolume Introduction
variable {x : E (n+1)} {i : Fin (n+1)}

def coords (i : Fin (n+1)) (x : E (n+1)) : Z n :=
  (|unitDir x i|,omitCoord (unitDir x) i)

theorem has_pivot (hx : x ≠ 0) : ∃ i, 0 < (coords i x).1 := by
  by_contra! h
  have he : unitDir x = 0 := by
    ext i
    exact abs_nonpos_iff.mp (h i)
  simpa [he] using unit_norm hx

theorem coords_C1 (hx : x ≠ 0) (hi : 0 < (coords i x).1) :
    ContDiffAt ℝ 1 (coords i) x := by
  have hc (j : Fin (n+1)) : ContDiffAt ℝ 1 (fun v => unitDir v j) x :=
    (contDiff_piLp_apply 2 (i := j)).contDiffAt.comp x (unit_smooth hx)
  have hn : unitDir x i ≠ 0 := abs_pos.mp hi
  have hb : ContDiffAt ℝ 1 (fun v => |unitDir v i|) x := by
    simpa only [Real.sqrt_sq_eq_abs] using ((hc i).pow 2).sqrt (pow_ne_zero _ hn)
  exact hb.prodMk (contDiffAt_pi.mpr fun j => hc (Equiv.swap 0 i j.succ))

theorem area_eq (hp : 2 < p) (hx : x ≠ 0) (hi : 0 < (coords i x).1) :
    A p x = (2*Overlap.J p)*J p (coords i x) := by
  have h := density_identity hp (unit_norm hx) (show unitDir x i ≠ 0 from abs_pos.mp hi)
  have hd := h.1.trans h.2
  unfold A at hd
  rw [unit_volume hx] at hd
  have h₀ : 2 * Overlap.J p ≠ 0 := fun h0 => (c_pos hp).ne' (by rw [c,h0,inv_zero])
  exact (div_eq_iff h₀).mp hd |>.trans (mul_comm _ _)

theorem A_C1 {x : E n} (hx : x ≠ 0) (hp : 2 < p) : ContDiffAt ℝ 1 (A p) x := by
  cases n with
  | zero => exact (hx (by ext i;exact Fin.elim0 i)).elim
  | succ n =>
    obtain ⟨i,hi⟩ := has_pivot hx
    have hc := coords_C1 hx hi
    apply (contDiffAt_const (c := 2*Overlap.J p) |>.mul
      ((J_C1 hp hi).comp x hc)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hx,hc.continuousAt.fst.eventually
      (lt_mem_nhds hi)] with y hy hyi
    exact area_eq hp hy hyi

set_option maxHeartbeats 900000 in
theorem A_joint {x : E n} (hx : x ≠ 0) (hp : 2 < p) :
    ContinuousAt (fun t : E n × ℝ => A t.2 t.1) (x,p) := by
  cases n with
  | zero => exact (hx (by ext i;exact Fin.elim0 i)).elim
  | succ n =>
    obtain ⟨i,hi⟩ := has_pivot hx
    have hc : ContinuousAt (fun t : E (n+1) × ℝ => coords i t.1) (x,p) :=
      (coords_C1 hx hi).continuousAt.comp_of_eq continuousAt_fst rfl
    have hmap : ContinuousAt (fun t : E (n+1) × ℝ => (coords i t.1,t.2)) (x,p) :=
      hc.prodMk_nhds continuousAt_snd
    have hj : ContinuousAt (fun t : E (n+1) × ℝ => J t.2 (coords i t.1)) (x,p) :=
      by
        exact ContinuousAt.comp (f := fun t : E (n+1) × ℝ => (coords i t.1,t.2))
          (g := fun t : Z n × ℝ => J t.2 t.1) (x := (x,p)) (J_joint hp hi) hmap
    have hg : ContinuousAt (fun t : E (n+1) × ℝ => Overlap.J t.2) (x,p) :=
      (Jnormal_cont hp).comp_of_eq continuousAt_snd rfl
    apply ((continuousAt_const.mul hg).mul hj : ContinuousAt
      (fun t => 2*Overlap.J t.2*J t.2 (coords i t.1)) (x,p)).congr_of_eventuallyEq
    have hne : ∀ᶠ t : E (n+1) × ℝ in 𝓝 (x,p), t.1 ≠ 0 :=
      continuousAt_fst.eventually_ne hx
    have hpp : ∀ᶠ t : E (n+1) × ℝ in 𝓝 (x,p), 2 < t.2 :=
      continuousAt_snd.eventually (lt_mem_nhds hp)
    filter_upwards [hne,hc.fst.eventually (lt_mem_nhds hi),hpp]
      with t ht hi' hp'
    exact area_eq hp' ht hi'

theorem section_C1 {x : E n} (hx : x ≠ 0) (hp : 2 < p) :
    ContDiffAt ℝ 1 (sectionVol p) x := by
  have h : sectionVol p (n := n) =
      fun y : E n => A p y * (volume (ballP (n-1) p)).toReal := by
    funext y
    rw [A,div_mul_cancel₀ _ (ballVolume_pos _ (by linarith : 0 < p)).ne']
  rw [h]
  exact (A_C1 hx hp).mul contDiffAt_const

set_option maxHeartbeats 900000 in
theorem sphere_continuous (n : ℕ) (hp : 2 < p) :
    ContinuousOn (sectionVol p) (Metric.sphere (0 : E n) 1) := by
  intro x hx
  rw [Metric.mem_sphere, dist_zero_right] at hx
  have h := A_joint (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)) hp
  have hf : ContinuousAt (fun b : E n => (b,p)) x :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have ha : ContinuousAt (A p) x := by
    exact ContinuousAt.comp (f := fun b : E n => (b,p))
      (g := fun t : E n × ℝ => A t.2 t.1) (x := x) h hf
  apply ContinuousAt.continuousWithinAt
  have hv : sectionVol p (n := n) =
      fun y : E n => A p y * (volume (ballP (n-1) p)).toReal := by
    funext y
    rw [A,div_mul_cancel₀ _ (ballVolume_pos _ (by linarith : 0 < p)).ne']
  rw [hv]
  exact ha.mul continuousAt_const
end Lp.Layers.LocalArea
end