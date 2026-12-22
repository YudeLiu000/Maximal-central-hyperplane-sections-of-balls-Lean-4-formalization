import SpaceConv
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Space
open Layers
variable {p a : ℝ}

def shell (p a u : ℝ) :=
  p * Layers.c p / (2 * π * a^3) * (√u/a)^(p-2) * exp (-(√u/a)^p)

def vector (p a : ℝ) (z : E 3) := shell p a (‖z‖^2)

theorem vector_formula (p a : ℝ) (z : E 3) :
    vector p a z = p / (4*π*Overlap.J p*a^3) * (‖z‖/a)^(p-2) * exp (-(‖z‖/a)^p) := by
  rw [vector,shell,Real.sqrt_sq (norm_nonneg _),Layers.c]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem vector_rad (p a : ℝ) : IsRadial (vector p a) :=
  fun _ _ h => by rw [vector,vector,h]

theorem shell_nn (hp : 2 < p) (ha : 0 < a) (u : ℝ) : 0 ≤ shell p a u := by
  have := Layers.c_pos hp
  have hp' : 0 < p := by linarith
  unfold shell
  positivity

theorem kernel_vector {u : ℝ} (hu : 0 ≤ u) : kernel (vector p a) u = shell p a u := by
  rw [kernel,vector,pt_norm,Real.sq_sqrt hu,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]

theorem shell_cont (hp : 2 < p) (a : ℝ) : Continuous (shell p a) := by
  have h := Real.continuous_rpow_const (by linarith : 0 ≤ p-2)
  have h' := Real.continuous_rpow_const (by linarith : 0 ≤ p)
  exact (continuous_const.mul (h.comp (continuous_sqrt.div_const a))).mul
    (h'.comp (continuous_sqrt.div_const a)).neg.rexp

theorem vector_bound (hp : 2 < p) (ha : 0 < a) (x : E 3) :
    ‖vector p a x‖ ≤ p * Layers.c p / (2 * π * a^3) := by
  have h := Layers.c_pos hp
  have hp' : 0 < p := by linarith
  rw [vector,Real.norm_of_nonneg (shell_nn hp ha _),shell,mul_assoc]
  apply mul_le_of_le_one_right (by positivity)
  let t := √(‖x‖^2)/a
  have ht : 0 ≤ t := by unfold t; positivity
  have he : t^(p-2) ≤ exp (t^p) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rcases le_total t 1 with ht'|ht'
    · exact (Real.rpow_le_one ht ht' (by linarith)).trans (by linarith [Real.rpow_nonneg ht p])
    exact (Real.rpow_le_rpow_of_exponent_le ht' (by linarith : p-2 ≤ p)).trans (by linarith)
  exact (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq
    (by unfold t;rw [← Real.exp_add,add_neg_cancel,Real.exp_zero])

theorem kernel_antideriv (hp : 2 < p) (ha : 0 < a) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x => f p a (√x)) (-π * kernel (vector p a) u) u := by
  have hs := Real.sqrt_pos.mpr hu
  have h := (f_deriv hp a (√u)).comp u ((hasDerivAt_id' u).sqrt hu.ne')
  convert h using 1
  rw [kernel_vector hu.le,shell,d,Curv.D,abs_of_pos (div_pos hs ha)]
  field_simp

theorem plane_mass (hp : 2 < p) (ha : 0 < a) (t : ℝ) :
    Integrable (fun y => vector p a (pt t y)) ∧ marginal (vector p a) t = f p a t := by
  have hr := vector_rad p a
  have hc : ContinuousWithinAt (fun x => f p a (√x)) (Ici (t^2)) (t^2) :=
    ((f_cont hp a).comp continuous_sqrt).continuousAt.continuousWithinAt
  have ht : Tendsto Real.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b^2)] with x hx
    exact (le_abs_self b).trans ((Real.sqrt_sq_eq_abs b) ▸ Real.sqrt_le_sqrt hx)
  have hl := (f_nice hp ha).vanish.comp ht
  have hd (x : ℝ) (hx : x ∈ Ioi (t^2)) :=
    kernel_antideriv hp ha ((sq_nonneg _).trans_lt hx)
  have hi := integrableOn_Ioi_deriv_of_nonpos
    (g' := fun x => -π * kernel (vector p a) x) hc hd
    (fun x _ => mul_nonpos_of_nonpos_of_nonneg (by have := Real.pi_pos; linarith)
      (shell_nn hp ha _)) hl
  have he := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi hl
  rw [integral_const_mul,Real.sqrt_sq_eq_abs,(f_nice hp ha).abs] at he
  rw [projection_int hr,projection hr]
  refine ⟨?_,by linarith⟩
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by have := Real.pi_pos; linarith : -π ≠ 0)) (kernel (vector p a))).mp hi

theorem vector_valid (hp : 2 < p) (ha : 0 < a) : Valid (vector p a) := by
  refine ⟨vector_rad _ _,(shell_cont hp a).comp (by fun_prop : Continuous (fun x : E 3 => ‖x‖^2)),
    fun _ => shell_nn hp ha _,⟨_,vector_bound hp ha⟩,fun _ => (plane_mass hp ha _).1,?_⟩
  rw [show marginal (vector p a) = f p a from funext (fun t => (plane_mass hp ha t).2)]
  exact f_nice hp ha

end Lp.Space
end
#print axioms Lp.Space.vector_valid
