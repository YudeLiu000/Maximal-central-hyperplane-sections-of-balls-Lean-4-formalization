import LowRadii

/-! Translation operators on continuous functions of at most quartic growth. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Low
variable {p : ℝ} {f g : ℝ → ℝ}

structure Growth (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1+|x|)^4

def move (p a : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ r, f (x+a*r) ∂radii p
def step (p : ℝ) (f : ℝ → ℝ) := move p 1 f - move p (-1) f
def cut (j : ℕ) (x : ℝ) := max x 0 ^ j

theorem cut_grows (j : ℕ) (hj : j ≤ 4) : Growth (cut j) := by
  refine ⟨by unfold cut; fun_prop, 1,one_pos.le,fun x => ?_⟩
  rw [cut, Real.norm_of_nonneg (by positivity),one_mul]
  exact (pow_le_pow_left₀ (le_max_right x 0)
    (max_le ((le_abs_self x).trans (by linarith)) (by positivity)) j).trans
    (pow_le_pow_right₀ (by linarith [abs_nonneg x]) hj)

theorem Growth.sub (hf : Growth f) (hg : Growth g) : Growth (f-g) := by
  obtain ⟨A,hA,ha⟩ := hf.bound
  obtain ⟨B,hB,hb⟩ := hg.bound
  refine ⟨hf.cont.sub hg.cont,A+B,by positivity,fun x => ?_⟩
  rw [Pi.sub_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ha x) (hb x))

theorem Growth.add (hf : Growth f) (hg : Growth g) : Growth (f+g) := by
  obtain ⟨A,hA,ha⟩ := hf.bound
  obtain ⟨B,hB,hb⟩ := hg.bound
  refine ⟨hf.cont.add hg.cont,A+B,by positivity,fun x => ?_⟩
  rw [Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha x) (hb x))

theorem Growth.scale (hf : Growth f) (c : ℝ) : Growth (c • f) := by
  obtain ⟨A,hA,ha⟩ := hf.bound
  refine ⟨(continuous_const (y := c)).smul hf.cont,‖c‖*A,by positivity,fun x => ?_⟩
  rw [Pi.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha _) (norm_nonneg _)

theorem Growth.translate (hf : Growth f) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x r, ‖f (x+a*r)‖ ≤ C * (1+|x|)^4 * (1+|r|)^4 := by
  obtain ⟨A,hA,ha⟩ := hf.bound
  refine ⟨A * (1+|a|)^4,by positivity,fun x r => (ha _).trans ?_⟩
  rw [mul_assoc,mul_assoc,← mul_pow,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hA
  apply pow_le_pow_left₀ (by positivity)
  have h := abs_add_le x (a*r)
  rw [abs_mul] at h
  nlinarith [abs_nonneg a,abs_nonneg r,show 0 ≤ |a| * |x| by positivity,
    show 0 ≤ |x| * |r| by positivity,show 0 ≤ |a| * |x| * |r| by positivity]

theorem Growth.int (hf : Growth f) (hp : 2 < p) (a x : ℝ) :
    Integrable (fun r => f (x+a*r)) (radii p) := by
  obtain ⟨C,_,h⟩ := hf.translate a
  have := hf.cont
  exact ((fourth_int hp).const_mul (C * (1+|x|)^4)).mono' (by fun_prop)
    (Eventually.of_forall (h x))

theorem Growth.local_bound (hf : Growth f) (hp : 2 < p) (a x : ℝ) :
    ∃ g, Integrable g (radii p) ∧ ∀ r t, t ∈ Metric.ball x 1 → ‖f (t+a*r)‖ ≤ g r := by
  obtain ⟨C,hC,h⟩ := hf.translate a
  refine ⟨_,(fourth_int hp).const_mul (C * (2+|x|)^4), fun r t ht => (h _ _).trans ?_⟩
  have hh := dist_triangle t x 0
  rw [dist_zero_right,dist_zero_right,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  rw [Metric.mem_ball] at ht
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC

theorem Growth.moved (hf : Growth f) (hp : 2 < p) (a : ℝ) : Growth (move p a f) := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨w,hi,hw⟩ := hf.local_bound hp a x
    have := hf.cont
    refine continuousAt_of_dominated (μ := radii p) (F := fun x r => f (x+a*r))
      (Eventually.of_forall fun x => (hf.int hp _ x).aestronglyMeasurable) ?_ hi
      (Eventually.of_forall fun r => by fun_prop)
    filter_upwards [Metric.ball_mem_nhds x one_pos] with t ht
    exact Eventually.of_forall fun r => hw r t ht
  obtain ⟨C,hC,h⟩ := hf.translate a
  let M := ∫ r, (1+|r|)^4 ∂radii p
  have : 0 ≤ M := integral_nonneg fun _ => by positivity
  refine ⟨C*M,by positivity,fun x => ?_⟩
  apply (norm_integral_le_of_norm_le ((fourth_int hp).const_mul (C * (1+|x|)^4))
    (Eventually.of_forall (h x))).trans
  unfold M
  rw [integral_const_mul]
  exact le_of_eq (by ring)

theorem Growth.stepped (hf : Growth f) (hp : 2 < p) : Growth (step p f) :=
  (hf.moved hp 1).sub (hf.moved hp (-1))

theorem move_deriv (hp : 2 < p) (hf : Growth f) (hg : Growth g)
    (hd : ∀ x, HasDerivAt f (g x) x) (a x : ℝ) :
    HasDerivAt (move p a f) (move p a g x) x := by
  obtain ⟨w,hi,hw⟩ := hg.local_bound hp a x
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x r => f (x+a*r)) (F' := fun x r => g (x+a*r)) one_pos
    (Eventually.of_forall fun t => (hf.int hp a t).aestronglyMeasurable)
    (hf.int hp a x) (hg.int hp a x).aestronglyMeasurable
    (Eventually.of_forall hw) hi ?_).2
  refine Eventually.of_forall fun r t _ => ?_
  simpa [Function.comp_def] using (hd (t+a*r)).comp t ((hasDerivAt_id' t).add_const (a*r))

theorem move_scale (p a c : ℝ) (f : ℝ → ℝ) : move p a (c • f) = c • move p a f := by
  ext1 x
  simp only [move,Pi.smul_apply,smul_eq_mul,integral_const_mul]

theorem move_sub (hp : 2 < p) (hf : Growth f) (hg : Growth g) (a : ℝ) :
    move p a (f-g) = move p a f - move p a g := by
  ext1 x
  exact integral_sub (hf.int hp a x) (hg.int hp a x)

theorem move_add (hp : 2 < p) (hf : Growth f) (hg : Growth g) (a : ℝ) :
    move p a (f+g) = move p a f + move p a g := by
  ext1 x
  exact integral_add (hf.int hp a x) (hg.int hp a x)

theorem step_scale (p c : ℝ) (f : ℝ → ℝ) : step p (c • f) = c • step p f := by
  rw [step,move_scale,move_scale,step,smul_sub]

theorem step_deriv (hp : 2 < p) (hf : Growth f) (hg : Growth g)
    (hd : ∀ x, HasDerivAt f (g x) x) (x : ℝ) :
    HasDerivAt (step p f) (step p g x) x :=
  (move_deriv hp hf hg hd 1 x).sub (move_deriv hp hf hg hd (-1) x)

end Lp.Low
end
