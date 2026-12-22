import ActLemma
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp.Layers
open Density Diagonal PairOverlap

variable {p a k : ℝ} {P w : ℝ → ℝ} {C : ℝ}

theorem scale_spec (h : Radial.PairKernel P w C) (hk : 0 < k) :
    Radial.PairKernel (fun x => P (x/k)/k) (fun s => w (s/k)/k^3)
      (max (C/k) (C/k^2)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    exact div_lt_div_of_pos_right
      (h.anti (div_pos (show 0 < x from hx) hk) (div_pos (show 0 < y from hy) hk)
        (div_lt_div_of_pos_right hxy hk)) (by positivity)
  · intro x hx
    have hx' := div_pos (show 0 < x from hx) hk
    apply ContinuousAt.continuousWithinAt
    exact ((h.cont.continuousAt (Ioi_mem_nhds hx')).comp
      (f := fun y : ℝ => y/k) (by fun_prop)).div_const _
  · have ht : Tendsto (fun x : ℝ => x/k) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop (b*k)] with x hx
      exact (le_div_iff₀ hk).mpr hx
    simpa only [Function.comp_def,zero_div] using (h.vanish.comp ht).div_const (k^3)
  · have := h.meas
    fun_prop
  · intro s
    dsimp only
    have he := h.positive (s/k)
    rw [abs_div,abs_of_pos hk] at he
    exact div_nonneg he (by positivity)

  · intro s
    have hd := ((h.diff (s/k)).comp (h := fun y : ℝ => y/k) s
      ((hasDerivAt_id' s).div_const k)).div_const k
    rw [abs_div,abs_of_pos hk] at hd
    convert hd using 1
    ring
  · intro s
    apply le_max_of_le_right
    have he := h.bounded (s/k)
    rw [abs_div,abs_of_pos hk] at he
    rw [show w (|s|/k)/k^3*s = (w (|s|/k)*(s/k))/k^2 by ring,norm_div,
      Real.norm_of_nonneg (sq_nonneg _)]
    exact div_le_div_of_nonneg_right he (sq_nonneg _)
  · intro s
    rw [norm_div,Real.norm_of_nonneg hk.le]
    exact le_max_of_le_left (div_le_div_of_nonneg_right (h.bound _) hk.le)

def scaled (k : ℝ) (F : ℝ → ℝ) (x : ℝ) := F (x/k)/k

theorem act_scaled (hk : 0 < k) (F : ℝ → ℝ) :
    act (scaled k F) (scaled k F) = scaled k (act F F) := by
  funext t
  let A y := scaled k F y * scaled k F (t-y)
  have he := Measure.integral_comp_mul_left A k
  rw [smul_eq_mul,abs_inv,abs_of_pos hk] at he
  change (∫ y, A y) = (∫ y, F y * F (t/k-y))/k
  calc
    _ = k * ∫ y, A (k*y) := by rw [he,← mul_assoc,mul_inv_cancel₀ hk.ne',one_mul]
    _ = _ := by
      rw [← integral_const_mul,← integral_div]
      apply integral_congr_ae
      filter_upwards with y
      simp only [A,scaled,mul_div_cancel_left₀ _ hk.ne',
        show (t-k*y)/k = t/k-y by field_simp]
      field_simp

theorem pair_kernel (hp : 2 < p) (ha : 0 < a) :
    ∃ w C, Radial.PairKernel (act (f p a) (f p a)) w C := by
  have hq : 1/p ∈ Ioo (0:ℝ) (1/2) :=
    ⟨one_div_pos.mpr (by linarith),one_div_lt_one_div_of_lt (by norm_num) hp⟩
  have hs := Diagonal.sigma_pos hq.1
  have he : f p a = scaled (a*sigma (1/p)) (g (1/p)) := by
    rw [Triple.scaled_standard hq,one_div_one_div]
    funext x
    simp only [scaled,Layers.f,show x/(a*sigma (1/p))/(1/sigma (1/p)) = x/a by field_simp]
    field_simp
  have hd : profile 1 (1/p) = act (g (1/p)) (g (1/p)) := by
    funext t
    rw [profile_succ 0 hq]
    simp_rw [profile_zero hq]
    rfl
  obtain ⟨C,h⟩ := pair_spec hq
  rw [he,act_scaled (mul_pos ha hs),← hd]
  exact ⟨_,_,scale_spec h (mul_pos ha hs)⟩

end Lp.Layers
end
