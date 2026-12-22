import LowFormulas
noncomputable section
open MeasureTheory Real
namespace Lp.Low.Cubic
variable {f g : ℝ → ℝ} {p : ℝ}

theorem pow_growth (n : ℕ) (hn : n ≤ 4) : Growth (fun x : ℝ => x^n) := by
  refine ⟨by fun_prop,1,zero_le_one,fun x => ?_⟩
  rw [norm_pow,Real.norm_eq_abs,one_mul]
  exact (pow_le_pow_left₀ (abs_nonneg x) (show |x| ≤ 1+|x| by linarith) n).trans
    (pow_le_pow_right₀ (by linarith [abs_nonneg x]) hn)

theorem cube_growth : Growth (fun x : ℝ => |x|^3) := by
  refine ⟨by fun_prop,1,zero_le_one,fun x => ?_⟩
  rw [norm_pow,Real.norm_eq_abs,abs_abs,one_mul]
  exact (pow_le_pow_left₀ (abs_nonneg x) (show |x| ≤ 1+|x| by linarith) 3).trans
    (pow_le_pow_right₀ (by linarith [abs_nonneg x]) (by decide : 3 ≤ 4))

theorem const_growth (c : ℝ) : Growth (fun _ : ℝ => c) := by
  have h := (pow_growth 0 (by decide)).scale c
  rwa [show c • (fun x : ℝ => x^0) = fun _ => c by ext;simp] at h

theorem shift_growth (hf : Growth f) (a : ℝ) : Growth (fun x => f (a+x)) := by
  obtain ⟨C,hC,h⟩ := hf.translate 1
  refine ⟨hf.cont.comp (continuous_const.add continuous_id),C*(1+|a|)^4,by positivity,fun t => ?_⟩
  simpa only [one_mul] using h a t

theorem signed_shift (p : ℝ) (f : ℝ → ℝ) (a : ℝ) :
    signed p 1 1 (fun x => f (a+x)) 0 = signed p 1 1 f a := by
  change move p 1 (move p (-1) (fun x => f (a+x))) 0 = move p 1 (move p (-1) f) a
  unfold move
  simp only [zero_add,add_assoc]

theorem signed_scalar (p : ℝ) (f : ℝ → ℝ) (a : ℝ) (i j : ℕ) :
    signed p i j (a • f) = a • signed p i j f := by
  have h (b : ℝ) (g : ℝ → ℝ) (n : ℕ) :
      (move p b)^[n] (a • g) = a • (move p b)^[n] g := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,move_scale,Function.iterate_succ_apply']
  rw [signed,signed,h,h]

theorem signed_const (hp : 2 < p) (d : ℝ) (i j : ℕ) :
    signed p i j (fun _ => d) = fun _ => d := by
  letI := prob hp
  have h (a : ℝ) : move p a (fun _ => d) = fun _ => d := by
    funext x
    simp [move]
  rw [signed,Function.iterate_fixed (h (-1)) j,Function.iterate_fixed (h 1) i]

theorem move_le (hp : 2 < p) (hf : Growth f) (hg : Growth g) (hle : f ≤ g) (a : ℝ) :
    move p a f ≤ move p a g :=
  fun x => integral_mono (hf.int hp a x) (hg.int hp a x) (fun _ => hle _)

theorem signed_le (hp : 2 < p) (hf : Growth f) (hg : Growth g) (hle : f ≤ g) (i j : ℕ) :
    signed p i j f ≤ signed p i j g := by
  induction i with
  | zero =>
    induction j with
    | zero => exact hle
    | succ j ih =>
      rw [← move_neg hp hf,← move_neg hp hg]
      exact move_le hp (signed_growth hp hf _ _) (signed_growth hp hg _ _) ih _
  | succ i ih =>
    rw [← move_pos,← move_pos]
    exact move_le hp (signed_growth hp hf _ _) (signed_growth hp hg _ _) ih _

end Lp.Low.Cubic
end
