import LowGrowth

/-! Commuting translations and reflection of the signed sums. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Low
variable {p a b : ℝ} {f g : ℝ → ℝ}

theorem move_comm (hp : 2 < p) (hf : Growth f) (a b : ℝ) :
    move p a (move p b f) = move p b (move p a f) := by
  funext x
  letI := prob hp
  obtain ⟨C,hC,h⟩ := hf.translate b
  let w := fun r : ℝ => (1+|r|)^4
  have hw : Growth w := ⟨by unfold w; fun_prop,1,one_pos.le,fun t => by
    simp [w,Real.norm_of_nonneg (by positivity : 0 ≤ (1+|t|)^4)]⟩
  have hf' := hf.cont
  have hi : Integrable (Function.uncurry (fun r s => f (x+a*r+b*s)))
      ((radii p).prod (radii p)) := by
    refine (((hw.int hp a x).const_mul C).mul_prod (fourth_int hp)).mono' ?_ ?_
    · unfold Function.uncurry; fun_prop
    exact Eventually.of_forall fun z => h _ _
  unfold move
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with s
  apply integral_congr_ae
  filter_upwards with r
  rw [add_right_comm]

theorem move_flip (p a : ℝ) (f : ℝ → ℝ) :
    move p a (fun x => f (-x)) = fun x => move p (-a) f (-x) := by
  ext1 x
  unfold move
  apply integral_congr_ae
  filter_upwards with r
  congr 1
  ring

theorem move_growth (hp : 2 < p) (hf : Growth f) (a : ℝ) (n : ℕ) :
    Growth ((move p a)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.moved hp a

def signed (p : ℝ) (i j : ℕ) (f : ℝ → ℝ) := (move p 1)^[i] ((move p (-1))^[j] f)

theorem signed_growth (hp : 2 < p) (hf : Growth f) (i j : ℕ) :
    Growth (signed p i j f) := move_growth hp (move_growth hp hf _ _) _ _

theorem move_pos (p : ℝ) (i j : ℕ) (f : ℝ → ℝ) :
    move p 1 (signed p i j f) = signed p (i+1) j f := by
  rw [signed,signed,Function.iterate_succ_apply']

theorem move_neg (hp : 2 < p) (hf : Growth f) (i j : ℕ) :
    move p (-1) (signed p i j f) = signed p i (j+1) f := by
  induction i with
  | zero => simp [signed,Function.iterate_succ_apply']
  | succ i ih =>
    rw [← move_pos,move_comm hp (signed_growth hp hf _ _),ih,move_pos]

theorem signed_sub (hp : 2 < p) (hf : Growth f) (hg : Growth g) (i j : ℕ) :
    signed p i j (f-g) = signed p i j f - signed p i j g := by
  induction i with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← move_neg hp (hf.sub hg),ih,move_sub hp (signed_growth hp hf _ _)
        (signed_growth hp hg _ _),move_neg hp hf,move_neg hp hg]
  | succ i ih =>
    rw [← move_pos,ih,move_sub hp (signed_growth hp hf _ _) (signed_growth hp hg _ _),
      move_pos,move_pos]

theorem Growth.flip (hf : Growth f) : Growth (fun x => f (-x)) := by
  obtain ⟨C,hC,h⟩ := hf.bound
  exact ⟨hf.cont.comp continuous_neg,C,hC,fun x => by simpa using h (-x)⟩

theorem signed_flip (hp : 2 < p) (hf : Growth f) (i j : ℕ) :
    signed p i j (fun x => f (-x)) = fun x => signed p j i f (-x) := by
  induction i with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← move_neg hp hf.flip,ih,move_flip,neg_neg,move_pos]
  | succ i ih =>
    rw [← move_pos,ih,move_flip,move_neg hp hf]

theorem negative_zero (hp : 2 < p) {j : ℕ} (hj : j ≠ 0) (i : ℕ) :
    ∀ x ≤ 0, signed p 0 i (cut j) x = 0 := by
  induction i with
  | zero =>
    intro x hx
    change cut j x = _
    rw [cut,max_eq_right hx,zero_pow hj]
  | succ i ih =>
    intro x hx
    have he : signed p 0 (i+1) (cut j) = move p (-1) (signed p 0 i (cut j)) := by
      simp [signed,Function.iterate_succ_apply']
    rw [he,move]
    exact integral_eq_zero_of_ae (by
      filter_upwards [radii_pos hp] with r hr
      exact ih _ (by linarith))

theorem signed_even (hp : 2 < p) {k : ℕ} (hk : k ≤ 4) (hk' : k ≠ 0) (he : Even k) (i j : ℕ) :
    signed p i j (cut k) 0 = signed p i j (fun x => x^k) 0 - signed p j i (cut k) 0 := by
  have h : Growth (fun x : ℝ => x^k) := by
    refine ⟨by fun_prop,1,one_pos.le,fun x => ?_⟩
    rw [norm_pow,Real.norm_eq_abs,one_mul]
    exact (pow_le_pow_left₀ (abs_nonneg _) (show |x| ≤ 1+|x| by linarith) _).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg x]) hk)
  have hc := cut_grows k hk
  have hc' : cut k = (fun x : ℝ => x^k) - fun x => cut k (-x) := by
    ext1 x
    rw [Pi.sub_apply,cut,cut]
    rcases le_total 0 x with hx|hx
    · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),zero_pow hk',sub_zero]
    rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),zero_pow hk',he.neg_pow,sub_self]
  conv_lhs => rw [hc',signed_sub hp h hc.flip, signed_flip hp hc,Pi.sub_apply,neg_zero]

theorem signed_odd (hp : 2 < p) {k : ℕ} (hk : k ≤ 4) (he : Odd k) (i j : ℕ) :
    signed p i j (cut k) 0 = signed p i j (fun x => x^k) 0 + signed p j i (cut k) 0 := by
  have hn : k ≠ 0 := by obtain ⟨n,hn⟩ := he; omega
  have hc := cut_grows k hk
  have hc' : (fun x : ℝ => x^k) = cut k - fun x => cut k (-x) := by
    ext1 x
    rw [Pi.sub_apply,cut,cut]
    rcases le_total 0 x with hx|hx
    · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),zero_pow hn,sub_zero]
    rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),zero_pow hn,
      he.neg_pow,zero_sub,neg_neg]
  rw [hc',signed_sub hp hc hc.flip,signed_flip hp hc,Pi.sub_apply,neg_zero,sub_add_cancel]

theorem step_sub (hp : 2 < p) (hf : Growth f) (hg : Growth g) :
    step p (f-g) = step p f - step p g := by
  rw [step,step,step,move_sub hp hf hg,move_sub hp hf hg]
  abel

theorem step_add (hp : 2 < p) (hf : Growth f) (hg : Growth g) :
    step p (f+g) = step p f + step p g := by
  rw [step,step,step,move_add hp hf hg,move_add hp hf hg]
  abel

theorem step_signed (hp : 2 < p) (hf : Growth f) (i j : ℕ) :
    step p (signed p i j f) = signed p (i+1) j f - signed p i (j+1) f := by
  rw [step,move_pos,move_neg hp hf]

end Lp.Low
end
