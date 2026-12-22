import CriticalBeta
import Secant

/-! Initial copy, lines 1459–1478. The strict secant comparison for the two
Beta laws, using the manuscript's integral representation of ψ. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap.Manuscript

variable {q r s t x y z : ℝ}

def d : ℝ := 13/17
def psi (x : ℝ) := (1-x^d)/(1-x)
def kernel (x t : ℝ) := (1-t+t*x)^(d-1)

theorem d_pos : 0 < d := by norm_num [d]

theorem inside_pos (hx : 0 < x) (ht : t ∈ Icc (0:ℝ) 1) : 0 < 1-t+t*x := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]; norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h hx)

theorem kernel_integrable (hx : 0 < x) :
    IntegrableOn (kernel x) (Ioo 0 1) := by
  have hc : ContinuousOn (kernel x) (Icc 0 1) :=
    ((continuousOn_const.sub (continuousOn_id' _)).add
      ((continuousOn_id' _).mul continuousOn_const)).rpow_const fun t ht =>
        Or.inl (inside_pos hx ht).ne'
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem psi_integral (hx : x ∈ Ioo (0:ℝ) 1) :
    psi x = d * ∫ t in Ioo (0:ℝ) 1, kernel x t := by
  let f := fun t : ℝ => (1-t+t*x)^d
  have hc : Continuous f := (Real.continuous_rpow_const d_pos.le).comp
    ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const))
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt f ((d*(x-1))*kernel x t) t := by
    have h := (((hasDerivAt_id' t).const_sub 1).add
      ((hasDerivAt_id' t).mul_const x)).rpow_const (p := d)
      (Or.inl (inside_pos hx.1 (Ioo_subset_Icc_self ht)).ne')
    convert h using 1
    simp only [kernel,Pi.add_apply]
    ring
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    ((kernel_integrable hx.1).integrable.const_mul (d*(x-1)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn hd hi
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    integral_const_mul,show f 0 = 1 by simp [f],show f 1 = x^d by simp [f]] at he
  rw [psi,div_eq_iff (sub_pos.mpr hx.2).ne']
  linarith only [he]

theorem kernel_convex (ht : t ∈ Ioo (0:ℝ) 1) :
    StrictConvexOn ℝ (Ioo (0:ℝ) 1) (fun x => kernel x t) := by
  have hp (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) := inside_pos hx.1 (Ioo_subset_Icc_self ht)
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :=
    (((hasDerivAt_id' x).const_mul t).const_add (1-t)).rpow_const (p := d-1)
      (Or.inl (hp x hx).ne')
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo _ _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  rw [interior_Ioo]
  intro x hx y hy hxy
  unfold kernel
  rw [(hd x hx).deriv,(hd y hy).deriv]
  have hl := Real.rpow_lt_rpow_of_neg (hp x hx)
    (add_lt_add_left (mul_lt_mul_of_pos_left hxy ht.1) (1-t))
    (by norm_num [d] : d-1-1 < 0)
  exact mul_lt_mul_of_neg_left hl (mul_neg_of_pos_of_neg (by simpa using ht.1 : 0 < t*1)
    (by norm_num [d] : d-1 < 0))

theorem psi_convex : StrictConvexOn ℝ (Ioo (0:ℝ) 1) psi := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hz := (convex_Ioo (0:ℝ) 1) hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at *
  let z := a*x+b*y
  have hi := (kernel_integrable hx.1).integrable.const_mul a
  have hj := (kernel_integrable hy.1).integrable.const_mul b
  have hk := (kernel_integrable hz.1).integrable
  have hp (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      0 < a*kernel x t+b*kernel y t-kernel z t := by
    apply sub_pos.mpr
    exact (kernel_convex ht).2 hx hy hxy ha hb hab
  have he := integral_positive (f := fun t => a*kernel x t+b*kernel y t-kernel z t)
    ((hi.add hj).sub hk) (fun t ht => (hp t ht).le) zero_lt_one (Subset.refl _) hp
  have hij : Integrable (fun t => a*kernel x t+b*kernel y t)
      (volume.restrict (Ioo (0:ℝ) 1)) := hi.add hj
  dsimp only [z] at he
  rw [integral_sub hij hk,integral_add hi hj,integral_const_mul,integral_const_mul] at he
  rw [psi_integral hx,psi_integral hy,psi_integral hz]
  linarith only [mul_pos d_pos he]

variable {P : ℝ → ℝ} {a b x : ℝ}

theorem subtract_line (h : StrictConvexOn ℝ (Ioo (0:ℝ) 1) P) (u v : ℝ) :
    StrictConvexOn ℝ (Ioo (0:ℝ) 1) (fun y => P y - u*y - v) := by
  refine ⟨h.1,?_⟩
  intro y hy z hz hyz c d hc hd hcd
  have he := h.2 hy hz hyz hc hd hcd
  simp only [smul_eq_mul] at *
  linarith only [he, congrArg (fun r => r*v) hcd]

theorem chord (h : StrictConvexOn ℝ (Ioo (0:ℝ) 1) P) (hab : a < b) :
    ∃ u v, (fun y => P y - u*y - v) a = 0 ∧ (fun y => P y - u*y - v) b = 0 ∧
      StrictConvexOn ℝ (Ioo (0:ℝ) 1) (fun y => P y - u*y - v) := by
  let u := (P b-P a)/(b-a)
  refine ⟨u,P a-u*a,sub_self _,?_,subtract_line h _ _⟩
  have he : u*(b-a) = P b-P a := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  dsimp
  linarith

theorem convex_sign (h : StrictConvexOn ℝ (Ioo (0:ℝ) 1) P)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) (hab : a < b) (h₁ : P a = 0) (h₂ : P b = 0)
    (hx : x ∈ Ioo (0:ℝ) 1) :
    (x < a → 0 < P x) ∧ (a < x → x < b → P x < 0) ∧ (b < x → 0 < P x) := by
  refine ⟨?_,?_,?_⟩
  · intro hlt
    have hs := h.slope_strict_mono_adjacent hx hb hlt hab
    rw [h₁,h₂,sub_self,zero_div, div_lt_iff₀ (sub_pos.mpr hlt)] at hs
    linarith
  · intro hlt hgt
    have hs := h.slope_strict_mono_adjacent ha hb hlt hgt
    rw [h₁,h₂,sub_zero,zero_sub,div_lt_div_iff₀ (sub_pos.mpr hlt) (sub_pos.mpr hgt)] at hs
    by_contra! hn
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hab.le)]
  · intro hlt
    have hs := h.slope_strict_mono_adjacent ha hx hab hlt
    rw [h₁,h₂,sub_self,zero_div, lt_div_iff₀ (sub_pos.mpr hlt)] at hs
    linarith

end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.psi_convex
