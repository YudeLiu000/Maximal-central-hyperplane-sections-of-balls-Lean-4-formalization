import SpaceConv
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Space
open Layers
variable {F G : E 3 → ℝ}

theorem Valid.combine (hf : Valid F) (hg : Valid G) : Valid (convolve F G) := by
  obtain ⟨B,hB⟩ := hg.bound
  have hc := hf.cont
  have hc' := hg.cont
  have hb (x : E 3) : ∀ᵐ z : E 3, ‖F z * G (x-z)‖ ≤ ‖F z‖*B := by
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  refine ⟨radial_conv hf hg,?_,fun _ => integral_nonneg
    (fun x => mul_nonneg (hf.nn x) (hg.nn _)),⟨_,
    fun x => norm_integral_le_of_norm_le (hf.integ.norm.mul_const B) (hb x)⟩,
    fun t => (conv_int hf hg t).integral_prod_right,?_⟩
  · exact continuous_of_dominated (F := fun x z => F z * G (x-z))
      (fun _ => by fun_prop) hb (hf.integ.norm.mul_const B)
      (Eventually.of_forall fun _ => by fun_prop)
  rw [marginal_convolve hf hg]
  exact hf.nice.act_nice hg.nice

theorem Valid.mass (hf : Valid F) : (∫ z, F z) = ∫ t, marginal F t :=
  split_integral _ hf.integ

theorem act_mass {f g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) :
    (∫ x, act f g x) = (∫ x, f x) * ∫ y, g y := by
  have h := bounded_convolution hf.integ hg.integ (H := fun _ => 1)
    (B := 1) measurable_const (fun _ => by norm_num)
  simp only [mul_one,integral_mul_const] at h
  exact h

theorem Valid.unit (hf : Valid F) (hg : Valid G) (h₁ : (∫ z, F z) = 1)
    (h₂ : (∫ z, G z) = 1) : (∫ z, convolve F G z) = 1 := by
  rw [(hf.combine hg).mass,marginal_convolve hf hg,act_mass hf.nice hg.nice,
    ← hf.mass,← hg.mass,h₁,h₂,one_mul]

theorem act_unique {f g : ℝ → ℝ} (hf : Nice f) (hg : Nice g)
    (he : ∀ H : ℝ → ℝ, Continuous H → ∀ B : ℝ, (∀ x, ‖H x‖ ≤ B) → act f H = act g H) :
    f = g := by
  let h := f-g
  have hc : Continuous h := hf.cont.sub hg.cont
  obtain ⟨A,hA⟩ := hf.bound
  obtain ⟨B,hB⟩ := hg.bound
  have hd (x : ℝ) : ‖h x‖ ≤ A+B := (norm_sub_le _ _).trans (add_le_add (hA _) (hB _))
  have hhi {k : ℝ → ℝ} (hk : Nice k) : Integrable (fun x => k x * h x) := by
    have := hk.cont
    refine (hk.integ.norm.mul_const (A+B)).mono' (by fun_prop) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hd _) (norm_nonneg _)
  have hi := (hhi hf).sub (hhi hg)
  have he' : (fun x => f x*h x) - (fun x => g x*h x) = fun x => (h x)^2 := by
    ext x
    simp only [Pi.sub_apply,h]
    ring
  rw [he'] at hi
  have hz : (∫ x, (h x)^2) = 0 := by
    have hq := congrFun (he h hc _ hd) 0
    simp only [act,zero_sub,h,Pi.sub_apply,hf.even,hg.even] at hq
    rw [← he']
    change (∫ x, f x*h x - g x*h x) = 0
    rw [integral_sub (hhi hf) (hhi hg),sub_eq_zero]
    exact hq
  ext x
  by_contra hx
  have hh : h x ≠ 0 := sub_ne_zero.mpr hx
  exact hz.not_gt (integral_pos_of_integrable_nonneg_nonzero (hc.pow 2) hi
    (fun _ => sq_nonneg _) (pow_ne_zero 2 hh))

end Lp.Space
end
