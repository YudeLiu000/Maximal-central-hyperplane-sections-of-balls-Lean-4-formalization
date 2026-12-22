import BlockKernel
import PairScale

noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Layers

variable {p a b c : ℝ} {T : (ℝ → ℝ) → ℝ → ℝ} {F G w : ℝ → ℝ} {C : ℝ}

theorem three_act : act (f p a) (act (f p b) (f p c)) = Triple.three p a b c := by
  funext t
  rw [act,Triple.three,← integral_sub_left_eq_self _ volume t]
  simp_rw [sub_sub_cancel]
  rfl

theorem triple_kernel (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : Triangle p a b c) :
    ∃ w C, Radial.PairKernel (act (f p a) (act (f p b) (f p c))) w C := by
  letI := width_finite hp ha
  have h₂ : Nice (Triple.two p b c) := (f_nice hp hb).act_nice (f_nice hp hc)
  have h₃ := (f_nice hp ha).act_nice ((f_nice hp hb).act_nice (f_nice hp hc))
  rw [three_act] at h₃ ⊢
  obtain ⟨B,hB⟩ := h₂.bound
  have ht' := h₂.cont
  let M := fun (_ : ℝ) => B+B
  have hm : Integrable M (Width.law p a) := integrable_const _
  have hbound (x : ℝ) : ∀ᵐ r ∂Width.law p a,
      ‖Triple.two p b c (x+r) - Triple.two p b c (x-r)‖ ≤ M r :=
    Eventually.of_forall fun _ => (norm_sub_le _ _).trans (add_le_add (hB _) (hB _))
  refine from_rate h₃ (fun x => Triple.velocity_by_layers hp ha hb hc x) ?_
    (fun t => norm_integral_le_of_norm_le hm (hbound t)) (Triple.velocity_strict hp ha hb hc ht)
  exact continuous_of_dominated
    (F := fun t r => Triple.two p b c (t+r) - Triple.two p b c (t-r))
    (fun _ => by fun_prop) hbound hm (Eventually.of_forall fun _ => by fun_prop)

theorem kernel_convex (hf : Nice F) (hk : Radial.PairKernel F w C) :
    StrictConvexOn ℝ (Ici 0) (fun y => F (√y)) := by
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt (fun z => F (√z)) ((-(1:ℝ)/2) * w (√y)) y := by
    have hs := Real.sqrt_pos.mpr hy
    have hh := (hk.diff (√y)).comp y ((hasDerivAt_id' y).sqrt hy.ne')
    rw [abs_of_pos hs] at hh
    convert hh using 1
    field_simp
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ici _) (hf.cont.comp continuous_sqrt).continuousOn
  rw [interior_Ici]
  intro u hu v hv huv
  have hu₀ : 0 < u := hu
  have hv₀ : 0 < v := hv
  simp only [Function.comp_def]
  rw [(hd u hu₀).deriv,(hd v hv₀).deriv]
  exact mul_lt_mul_of_neg_left (hk.anti
    (Real.sqrt_pos.mpr hu₀) (Real.sqrt_pos.mpr hv₀) (Real.sqrt_lt_sqrt hu₀.le huv)) (by norm_num)

theorem kernel_act (hf : Nice F) (hk : Radial.PairKernel F w C) : Realizes (act F) := by
  refine ⟨_,of_nice hf (kernel_convex hf hk),fun H _ _ _ => ?_⟩
  simp_rw [Real.sqrt_sq_eq_abs,hf.abs]

theorem SquareProfile.nice (h : SquareProfile G) : Nice (fun x => G (x^2)) := by
  have hc := h.cont
  refine ⟨by fun_prop,fun x => by simp,fun x => h.nonneg _ (sq_nonneg _),?_,h.integ,h.bound⟩
  apply h.vanish.comp
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (max 1 b)] with x hx
  nlinarith [(le_max_left (1:ℝ) b).trans hx,(le_max_right (1:ℝ) b).trans hx]

theorem kernel_comp (hf : Nice F) (hk : Radial.PairKernel F w C) (h : Realizes T) :
    Realizes (fun H => act F (T H)) := by
  obtain ⟨G,hG,he⟩ := h
  have hl := hf.act_nice hG.nice
  have hv : StrictConvexOn ℝ (Ici 0) (fun y => act F (fun x => G (x^2)) (√y)) := by
    apply Radial.convolution_strict hk hG.cont hG.strict hG.integ (hl.cont.comp continuous_sqrt)
    intro y
    simp only [Function.comp_def]
    rw [act_comm,act,Radial.conv]
    apply integral_congr_ae
    filter_upwards with x
    exact mul_comm _ _
  refine ⟨_,of_nice hl hv,fun H hH B hB => ?_⟩
  dsimp only
  rw [he H hH B hB,act_assoc hf hG.nice hH hB]
  simp_rw [Real.sqrt_sq_eq_abs,hl.abs]

theorem Realizes.maps (h : Realizes T) {H : ℝ → ℝ} (hc : Continuous H)
    {B : ℝ} (hB : ∀ x, ‖H x‖ ≤ B) :
    Continuous (T H) ∧ ∃ D : ℝ, ∀ x, ‖T H x‖ ≤ D := by
  obtain ⟨G,hG,he⟩ := h
  rw [he H hc B hB]
  exact ⟨act_cont hG.nice hc hB,_,act_bound hG.nice hc hB⟩

theorem pair_realizes (hp : 2 < p) (ha : 0 < a) :
    Realizes (fun H => act (f p a) (act (f p a) H)) := by
  obtain ⟨_,_,hk⟩ := pair_kernel hp ha
  have hf := f_nice hp ha
  obtain ⟨G,hG,he⟩ := kernel_act (hf.act_nice hf) hk
  refine ⟨G,hG,fun H hc B hB => ?_⟩
  dsimp only
  rw [act_assoc hf hf hc hB]
  exact he H hc B hB

theorem triple_realizes (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : Triangle p a b c) :
    Realizes (fun H => act (f p a) (act (f p b) (act (f p c) H))) := by
  obtain ⟨_,_,hk⟩ := triple_kernel hp ha hb hc ht
  have hf := f_nice hp ha
  have hg := f_nice hp hb
  have hi := f_nice hp hc
  obtain ⟨G,hG,he⟩ := kernel_act (hf.act_nice (hg.act_nice hi)) hk
  refine ⟨G,hG,fun H hH B hB => ?_⟩
  dsimp only
  rw [act_assoc hg hi hH hB,act_assoc hf (hg.act_nice hi) hH hB]
  exact he H hH B hB

theorem pair_comp (hp : 2 < p) (ha : 0 < a) (h : Realizes T) :
    Realizes (fun H => act (f p a) (act (f p a) (T H))) := by
  obtain ⟨_,_,hk⟩ := pair_kernel hp ha
  have hf := f_nice hp ha
  obtain ⟨G,hG,he⟩ := kernel_comp (hf.act_nice hf) hk h
  refine ⟨G,hG,fun H hc B hB => ?_⟩
  obtain ⟨ht,_,hC⟩ := h.maps hc hB
  dsimp only
  rw [act_assoc hf hf ht hC]
  exact he H hc B hB

theorem triple_comp (hp : 2 < p) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : Triangle p a b c) (h : Realizes T) :
    Realizes (fun H => act (f p a) (act (f p b) (act (f p c) (T H)))) := by
  obtain ⟨_,_,hk⟩ := triple_kernel hp ha hb hc ht
  have hf := f_nice hp ha
  have hg := f_nice hp hb
  have hi := f_nice hp hc
  obtain ⟨G,hG,he⟩ := kernel_comp (hf.act_nice (hg.act_nice hi)) hk h
  refine ⟨G,hG,fun H hH B hB => ?_⟩
  obtain ⟨hd,_,hC⟩ := h.maps hH hB
  dsimp only
  rw [act_assoc hg hi hd hC,act_assoc hf (hg.act_nice hi) hd hC]
  exact he H hH B hB

end Lp.Layers
end
#print axioms Lp.Layers.triple_comp
#print axioms Lp.Layers.pair_comp
