import ProfileRec
import RadialConvex
noncomputable section
open Set Real MeasureTheory Filter
namespace Lp.Density
open Diagonal
variable {q : ℝ}

theorem profile_int (n : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    Integrable (profile n q) := by
  induction n with
  | zero =>
    rw [funext (profile_zero hq)]
    exact (g_density hq).integrable
  | succ n ih =>
    rw [funext (profile_succ n hq)]
    exact ((g_density hq).integrable.convolution_integrand
      (ContinuousLinearMap.mul ℝ ℝ) ih).integral_prod_left

theorem profile_step (n : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    profile (n+2) q x = Radial.conv (profile 1 q) (test n q) x := by
  let F := fun u w => g q u * g q (x-w-u) * profile n q w
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply ((((g_density hq).integrable.norm.mul_prod (profile_int n hq).norm).mul_const
      (Real.exp (logNormal q)))).mono'
    · have hg := (g_density hq).cont
      have ht := test_continuous n hq
      apply Continuous.aestronglyMeasurable
      unfold Function.uncurry F profile
      fun_prop
    filter_upwards with p
    dsimp only [Function.uncurry,F]
    rw [norm_mul,norm_mul,mul_right_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.norm_of_nonneg ((g_density hq).pos _).le]
    exact g_maximum hq _
  rw [profile_succ (n+1) hq]
  apply Eq.trans _ ((integral_integral_swap (f := F) hi).trans ?_)
  · apply integral_congr_ae
    filter_upwards with u
    rw [profile_succ n hq,← integral_const_mul,
      ← integral_sub_left_eq_self _ volume (x-u)]
    apply integral_congr_ae
    filter_upwards with w
    dsimp only [F]
    rw [sub_sub_cancel,show x-u-w=x-w-u by ring,mul_assoc]
  · apply integral_congr_ae
    filter_upwards with w
    dsimp only [F,Radial.conv]
    rw [profile_succ 0 hq,integral_mul_const]
    simp_rw [profile_zero hq]
    rfl

end Lp.Density
end
#print axioms Lp.Density.profile_step
