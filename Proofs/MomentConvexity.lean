import FourthParameter

/-! Moment convexity on the closed interval, including the values at zero. -/
noncomputable section
open Set Real Filter Topology
namespace Lp.Moments
open Arc.Fourier LogDerivative
variable {q : ℝ}

theorem C_eq (hq : 0 < q) : C q = sigma q / Gamma (1+q) := by
  have h₁ := Real.Gamma_pos_of_pos hq
  have h₃a := Real.Gamma_pos_of_pos (by positivity : 0 < 3*q+1)
  have h₃ := Real.Gamma_pos_of_pos (by positivity : 0 < 3*q)
  have ha := Real.Gamma_pos_of_pos (by positivity : 0 < q+1)
  rw [add_comm (1:ℝ) q]
  apply (sq_eq_sq₀ (C_pos hq.le).le (by unfold sigma; positivity)).mp
  rw [C,sigma,div_pow,Real.sq_sqrt (by positivity :
    0 ≤ Gamma (3*q+1) / (3*Gamma (q+1)^3)),Real.sq_sqrt (by positivity),
    Gamma_add_one (by positivity : 3*q ≠ 0),Gamma_add_one hq.ne']
  field_simp

theorem endpoints : C 0 = 1 / √3 ∧ C (1/2) = √(2/π) ∧
    theta 0 = 2/5 ∧ theta (1/2) = 0 := by
  have hp := Real.pi_pos
  have he : Gamma (1/2+1) = (1/2) * √π := by
    rw [Real.Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),Real.Gamma_one_half_eq]
  have h₃ : Gamma (3*(1/2)+1) = (1/2+1)*((1/2)*√π) := by
    rw [show (3:ℝ)*(1/2)+1=1/2+1+1 by norm_num,Gamma_add_one (by norm_num : (1:ℝ)/2+1 ≠ 0),he]
  have h₅ : Gamma (5*(1/2)+1) = (1/2+1+1)*((1/2+1)*((1/2)*√π)) := by
    rw [show (5:ℝ)*(1/2)+1 = 3*(1/2)+1+1 by norm_num,
      Gamma_add_one (by norm_num : (3:ℝ)*(1/2)+1 ≠ 0),h₃]
    norm_num
  refine ⟨?_,?_,?_,?_⟩
  · simp [C]
  · rw [C,h₃,he]
    congr 1
    field_simp
    nlinarith [Real.sq_sqrt hp.le]
  · norm_num [theta,momentRatio]
  · rw [theta,momentRatio,h₅,h₃,he]
    field_simp
    ring

theorem theta_strict : StrictAntiOn theta (Icc (0:ℝ) (1/2)) := by
  intro x hx y hy hxy
  unfold theta
  linarith only [momentRatio_mono hx hy hxy]

theorem rate_strict (k : ℕ) : StrictMonoOn (fun q => term q k) (Icc (0:ℝ) (1/2)) := by
  intro x hx y hy hxy
  have hx' := hx.1
  have hy' := hy.1
  have h : 0 < ((k:ℝ)+1)^2-3*x*y := by
    nlinarith [mul_le_mul hx.2 hy.2 hy' (by norm_num),Nat.cast_nonneg (α := ℝ) k]
  simp only [term]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (sub_pos.mpr hxy) h]

theorem log_cont : ContinuousOn (fun q => log (C q)) (Icc (0:ℝ) (1/2)) := by
  intro x hx
  have hx' := hx.1
  have h3 := (psi_deriv (by positivity : 0 < 3*x+1)).comp x
    (((hasDerivAt_id' x).const_mul 3).add_const 1)
  have h1 := (psi_deriv (by positivity : 0 < x+1)).comp x ((hasDerivAt_id' x).add_const 1)
  exact ((((h3.sub (h1.const_mul 3)).sub_const (log 3)).div_const 2).continuousAt.continuousWithinAt).congr
    (fun _ hy => log_formula hy.1) (log_formula hx')

theorem C_strict : StrictMonoOn C (Icc (0:ℝ) (1/2)) := by
  have hh : StrictMonoOn (fun q => log (C q)) (Icc (0:ℝ) (1/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) log_cont
    rw [interior_Icc]
    intro q hq
    rw [(log_deriv hq).deriv]
    have h₀ := hq.1
    have hv (n : ℕ) : 0 < term q n := by unfold term; positivity
    rw [← (term_sum hq).tsum_eq]
    exact (term_sum hq).summable.tsum_pos (fun i => (hv i).le) 0 (hv 0)
  intro x hx y hy hxy
  exact (Real.log_lt_log_iff (C_pos hx.1) (C_pos hy.1)).mp (hh hx hy hxy)

theorem log_strict : StrictConvexOn ℝ (Icc (0:ℝ) (1/2)) (fun x => log (C x)) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) log_cont
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(log_deriv hx).deriv,(log_deriv hy).deriv]
  have hh (k : ℕ) : term x k < term y k :=
    rate_strict k ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩ hxy
  exact hasSum_lt (fun k => (hh k).le) (hh 0) (term_sum hx) (term_sum hy)

theorem series (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (fun x => log (C x)) (∑' k, term q k) q := by
  rw [(term_sum hq).tsum_eq]
  exact log_deriv hq

end Lp.Moments
end
#print axioms Lp.Moments.endpoints
#print axioms Lp.Moments.log_strict
#print axioms Lp.Moments.C_strict
#print axioms Lp.Moments.series
