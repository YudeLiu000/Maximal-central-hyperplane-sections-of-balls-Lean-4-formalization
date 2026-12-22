import ExactHalfLine
import LowMove
import LowGrowth
import BundleDensity
import OffsetBoxes
import DiagonalDensity

/-! Evaluation of a diagonal section by finite differences of the
positive-part power. This is the half-line indicator formula in lowdiag. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Low
open Layers
open Overlap (J)
variable {p : ℝ} {i j : ℕ}

theorem cut_deriv (hj : 1 ≤ j) (x : ℝ) :
    HasDerivAt (cut (j+1)) (((j:ℝ)+1) * cut j x) x := by
  have hpos (x : ℝ) : HasDerivAt (fun t => t^(j+1)) (((j:ℝ)+1) * x^j) x := by
    simpa using (hasDerivAt_id' x).pow (j+1)
  have he (x : ℝ) (hx : 0 ≤ x) : cut (j+1) x = x^(j+1) := by
    rw [cut,max_eq_left hx]
  have he' (x : ℝ) (hx : x ≤ 0) : cut (j+1) x = 0 := by
    rw [cut,max_eq_right hx,zero_pow (by omega)]
  rcases lt_trichotomy 0 x with h|h|h
  · rw [cut,max_eq_left h.le]
    exact (hpos x).congr_of_eventuallyEq
      ((eventually_gt_nhds h).mono fun t ht => he t ht.le)
  · subst x
    rw [cut,max_self,zero_pow (by omega),mul_zero]
    have ha : HasDerivWithinAt (cut (j+1)) 0 (Ici 0) 0 := by
      have hd := hpos 0
      rw [zero_pow (by omega),mul_zero] at hd
      exact hd.hasDerivWithinAt.congr (fun t ht => he t ht) (he _ le_rfl)
    have hb : HasDerivWithinAt (cut (j+1)) 0 (Iic 0) 0 :=
      (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
        (fun t ht => he' t ht) (he' _ le_rfl)
    exact (ha.union hb).hasDerivAt (Eventually.of_forall fun t => le_total 0 t)
  rw [cut,max_eq_right h.le,zero_pow (by omega),mul_zero]
  exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    ((eventually_lt_nhds h).mono fun t ht => he' t ht.le)

theorem iter_growth (hp : 2 < p) (hj : j ≤ 4) (i : ℕ) : Growth ((step p)^[i] (cut j)) := by
  induction i with
  | zero => exact cut_grows j hj
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.stepped hp

theorem iter_deriv (hp : 2 < p) (hj : j ∈ Icc 1 3) (i : ℕ) (x : ℝ) :
    HasDerivAt ((step p)^[i] (cut (j+1))) (((j:ℝ)+1) * (step p)^[i] (cut j) x) x := by
  induction i generalizing x with
  | zero => exact cut_deriv hj.1 x
  | succ i ih =>
    have h := step_deriv hp (iter_growth hp (show j+1 ≤ 4 from Nat.succ_le_succ hj.2) i)
      ((iter_growth hp (hj.2.trans (by decide)) i).scale ((j:ℝ)+1)) ih x
    rw [step_scale] at h
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact h

def raw (p : ℝ) (i : ℕ) := sweep p (List.replicate i 1) (f p 1)

theorem raw_control (hp : 2 < p) (i : ℕ) : TestControl (raw p i) :=
  sweep_control hp _ ⟨f_cont hp 1,_,f_norm hp one_pos⟩

theorem raw_succ (p : ℝ) (i : ℕ) : raw p (i+1) = plus p 1 (raw p i) := by
  rw [raw,List.replicate_succ,sweep_cons]; rfl

theorem raw_one (hp : 2 < p) (x : ℝ) :
    raw p 1 x = c p ^ 2 * step p (step p (cut 1)) x := by
  have he : raw p 1 x = ∫ y, f p 1 y * f p 1 (-x-y) := by
    change plus p 1 (f p 1) x = _
    unfold plus
    simp_rw [one_mul,show ∀ y, -x-y = -(x+y) from fun y => by ring, f_even]
  rw [he,Triple.pair_boxes hp one_pos one_pos,to_width hp]
  have hr := cut_grows 1 (by decide)
  have hs := hr.stepped hp
  rw [step, Pi.sub_apply,move,move, ← integral_sub (hs.int hp _ _) (hs.int hp _ _),
    sq,mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with b
  rw [to_width hp]
  congr 1
  simp only [step,Pi.sub_apply,move]
  have hd (u : ℝ) : Integrable (fun r => cut 1 (u+1*r)-cut 1 (u+ -1*r)) (radii p) :=
    (hr.int hp _ _).sub (hr.int hp _ _)
  rw [← integral_sub (hr.int hp _ _) (hr.int hp _ _),
    ← integral_sub (hr.int hp _ _) (hr.int hp _ _),
    ← integral_sub (hd _) (hd _)]
  apply integral_congr_ae
  filter_upwards with d
  simp only [Triple.length,cut,pow_one,one_mul,neg_one_mul,sub_neg_eq_add]
  ring_nf

theorem raw_step (hp : 2 < p) (hj : j ∈ Icc 1 3) {K : ℝ}
    (h : ∀ x, raw p j x = K * (step p)^[j+1] (cut j) x) (x : ℝ) :
    raw p (j+1) x = (c p * (K/((j:ℝ)+1))) * (step p)^[j+2] (cut (j+1)) x := by
  let F := (step p)^[j+1] (cut (j+1))
  let k := K/((j:ℝ)+1)
  have hd (x : ℝ) : HasDerivAt (fun x => k * F x) (raw p j x) x := by
    rw [h]
    convert (iter_deriv hp hj (j+1) x).const_mul k using 1
    dsimp [k]
    field_simp
  obtain ⟨M,hM⟩ := (raw_control hp j).bounded
  have hF : Growth F := iter_growth hp (Nat.succ_le_succ hj.2) (j+1)
  have hb (w : ℝ) : Width.box w (raw p j) x = k * (F (x+1*w)-F (x+ -1*w)) := by
    rw [Width.box,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((raw_control hp j).cont.intervalIntegrable _ _),mul_sub,one_mul,neg_one_mul,
      ← sub_eq_add_neg]
  rw [raw_succ,plus_box hp one_pos (raw_control hp j).cont hM,to_width hp,
    Function.iterate_succ_apply',step,Pi.sub_apply,move,move]
  change _ = c p * k * ((∫ r, F (x+1*r) ∂radii p) - ∫ r, F (x+ -1*r) ∂radii p)
  rw [← integral_sub (hF.int hp _ _) (hF.int hp _ _),mul_assoc,← integral_const_mul k]
  simp_rw [hb]

theorem raw_formula (hp : 2 < p) {j : ℕ} (hj : j ∈ Icc 1 4) (x : ℝ) :
    raw p j x = c p ^ (j+1) / j.factorial * (step p)^[j+1] (cut j) x := by
  induction j generalizing x with
  | zero => have := hj.1; omega
  | succ j ih =>
    cases j with
    | zero => simpa using raw_one hp x
    | succ j =>
      have h : j+1 ∈ Icc 1 3 := ⟨by omega, Nat.le_of_succ_le_succ hj.2⟩
      rw [raw_step hp h (ih ⟨h.1,h.2.trans (by decide)⟩),
        Nat.factorial_succ (j+1), Nat.cast_mul, Nat.cast_succ (j+1), pow_succ (c p) (j+1+1),div_mul_eq_div_div]
      ring

theorem raw_diag (hp : 2 < p) (i : ℕ) :
    √((i:ℝ)+1) * raw p i 0 = Layers.factor p i * sectionVol p (diag (i+1) (i+1)) := by
  let b : ℝ := 1 / √((i:ℝ)+1)
  let w := fun _ : Fin i => b
  have hb : 0 < b := by unfold b; positivity
  have hw : b^2 + ∑ k, w k^2 = 1 := by
    simp only [w,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,b,div_pow,
      Real.sq_sqrt (by positivity : 0 ≤ (i:ℝ)+1)]
    field_simp
    ring
  have he : diag (i+1) (i+1) = prepend b w := by
    ext j
    simp only [diag,prepend,Nat.cast_succ]
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [b,w]
  have hs : List.replicate i (1:ℝ) = List.ofFn (fun _ : Fin i => (1:ℝ)) := by
    simp
  rw [he,← (section_density hp hb hw).2,raw,hs,sweep_eq hp _ ⟨f_cont hp 1,_,f_norm hp one_pos⟩,
    offset_remainder hp _ _ (f_cont hp 1).measurable,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have ht : dot w y / b = dot (fun _ => 1) y := by
    simp only [dot,w,← Finset.mul_sum,one_mul,mul_div_cancel_left₀ _ hb.ne']
  rw [zero_add,f,f,ht,div_one,div_one]
  unfold b
  field_simp

def D (p : ℝ) (n : ℕ) := W n (1/p) * G p
def F (p : ℝ) (j : ℕ) := 2^j * (j.factorial:ℝ) / √((j:ℝ)+1) * D p (j+1)

theorem D_raw (hp : 2 < p) (i : ℕ) :
    D p (i+1) = √((i:ℝ)+1) * raw p i 0 / c p := by
  have hq := (Overlap.reciprocal hp).1
  have hu := Density.ball_volume_formula i hq
  rw [one_div_one_div,add_comm (1/p) 1] at hu
  have hj := Jpos hp
  have hg := G_pos hp
  have hg' := Real.Gamma_pos_of_pos (by positivity : 0 < 1+(i:ℝ)*(1/p))
  rw [D,W,one_div_one_div,scale,raw_diag hp,Layers.factor]
  change (sectionVol p (diag (i+1) (i+1)) / ((volume (ballP i p)).toReal * G p)) * G p = _
  rw [hu]
  change (sectionVol p (diag (i+1) (i+1)) / ((2*J p)^i / Gamma (1+i*(1/p)) * G p)) * G p = _
  rw [c,pow_succ,inv_pow]
  field_simp

theorem F_step (hp : 2 < p) (hj : j ∈ Icc 1 4) :
    F p j = (step p)^[j+1] (cut j) 0 / J p ^ j := by
  have hj' := Jpos hp
  have hf : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [F,D_raw hp,raw_formula hp hj,c,pow_succ,inv_pow,mul_pow]
  field_simp

end Lp.Low
end

/-! Appendix, lines 1834–1842. Raise the polynomial growth envelope with
the dimension so the argument also applies beyond the first five powers. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Low.AllDim
open Layers
open Overlap (J)
variable {p : ℝ} {f g : ℝ → ℝ} {i j k : ℕ}

theorem envelope_int (hp : 2 < p) (k : ℕ) :
    Integrable (fun r => (1+|r|)^k) (radii p) := by
  letI := prob hp
  refine ((integrable_const ((2:ℝ)^k)).add ((power_int hp k).const_mul (2^k))).mono'
    (by fun_prop) ?_
  filter_upwards [radii_pos hp] with x hx
  rw [Pi.add_apply,Real.norm_of_nonneg (by positivity),abs_of_pos hx]
  rcases le_total x 1 with h|h
  · exact (pow_le_pow_left₀ (by positivity) (show 1+x ≤ 2 by linarith) k).trans
      (le_add_of_nonneg_right (by positivity))
  have h' := pow_le_pow_left₀ (by positivity) (show 1+x ≤ 2*x by linarith) k
  rw [mul_pow] at h'
  exact h'.trans (le_add_of_nonneg_left (by positivity))

structure Growth (k : ℕ) (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1+|x|)^k

theorem cut_grows (j : ℕ) (hj : j ≤ k) : Growth k (cut j) := by
  refine ⟨by unfold cut; fun_prop, 1,one_pos.le,fun x => ?_⟩
  rw [cut, Real.norm_of_nonneg (by positivity),one_mul]
  exact (pow_le_pow_left₀ (le_max_right x 0)
    (max_le ((le_abs_self x).trans (by linarith)) (by positivity)) j).trans
    (pow_le_pow_right₀ (by linarith [abs_nonneg x]) hj)

theorem Growth.sub (hf : Growth k f) (hg : Growth k g) : Growth k (f-g) := by
  obtain ⟨A,hA,ha⟩ := hf.bound
  obtain ⟨B,hB,hb⟩ := hg.bound
  refine ⟨hf.cont.sub hg.cont,A+B,by positivity,fun x => ?_⟩
  rw [Pi.sub_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ha x) (hb x))

theorem Growth.add (hf : Growth k f) (hg : Growth k g) : Growth k (f+g) := by
  obtain ⟨A,hA,ha⟩ := hf.bound
  obtain ⟨B,hB,hb⟩ := hg.bound
  refine ⟨hf.cont.add hg.cont,A+B,by positivity,fun x => ?_⟩
  rw [Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha x) (hb x))

theorem Growth.scale (hf : Growth k f) (c : ℝ) : Growth k (c • f) := by
  obtain ⟨A,hA,ha⟩ := hf.bound
  refine ⟨(continuous_const (y := c)).smul hf.cont,‖c‖*A,by positivity,fun x => ?_⟩
  rw [Pi.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha _) (norm_nonneg _)

theorem Growth.translate (hf : Growth k f) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x r, ‖f (x+a*r)‖ ≤ C * (1+|x|)^k * (1+|r|)^k := by
  obtain ⟨A,hA,ha⟩ := hf.bound
  refine ⟨A * (1+|a|)^k,by positivity,fun x r => (ha _).trans ?_⟩
  rw [mul_assoc,mul_assoc,← mul_pow,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hA
  apply pow_le_pow_left₀ (by positivity)
  have h := abs_add_le x (a*r)
  rw [abs_mul] at h
  nlinarith [abs_nonneg a,abs_nonneg r,show 0 ≤ |a| * |x| by positivity,
    show 0 ≤ |x| * |r| by positivity,show 0 ≤ |a| * |x| * |r| by positivity]

theorem Growth.int (hf : Growth k f) (hp : 2 < p) (a x : ℝ) :
    Integrable (fun r => f (x+a*r)) (radii p) := by
  obtain ⟨C,_,h⟩ := hf.translate a
  have := hf.cont
  exact ((envelope_int hp k).const_mul (C * (1+|x|)^k)).mono' (by fun_prop)
    (Eventually.of_forall (h x))

theorem Growth.local_bound (hf : Growth k f) (hp : 2 < p) (a x : ℝ) :
    ∃ g, Integrable g (radii p) ∧ ∀ r t, t ∈ Metric.ball x 1 → ‖f (t+a*r)‖ ≤ g r := by
  obtain ⟨C,hC,h⟩ := hf.translate a
  refine ⟨_,(envelope_int hp k).const_mul (C * (2+|x|)^k), fun r t ht => (h _ _).trans ?_⟩
  have hh := dist_triangle t x 0
  rw [dist_zero_right,dist_zero_right,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  rw [Metric.mem_ball] at ht
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC

theorem Growth.moved (hf : Growth k f) (hp : 2 < p) (a : ℝ) : Growth k (move p a f) := by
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
  let M := ∫ r, (1+|r|)^k ∂radii p
  have : 0 ≤ M := integral_nonneg fun _ => by positivity
  refine ⟨C*M,by positivity,fun x => ?_⟩
  apply (norm_integral_le_of_norm_le ((envelope_int hp k).const_mul (C * (1+|x|)^k))
    (Eventually.of_forall (h x))).trans
  unfold M
  rw [integral_const_mul]
  exact le_of_eq (by ring)

theorem Growth.stepped (hf : Growth k f) (hp : 2 < p) : Growth k (step p f) :=
  (hf.moved hp 1).sub (hf.moved hp (-1))

theorem move_deriv (hp : 2 < p) (hf : Growth k f) (hg : Growth k g)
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


theorem move_sub (hp : 2 < p) (hf : Growth k f) (hg : Growth k g) (a : ℝ) :
    move p a (f-g) = move p a f - move p a g := by
  ext1 x
  exact integral_sub (hf.int hp a x) (hg.int hp a x)

theorem move_add (hp : 2 < p) (hf : Growth k f) (hg : Growth k g) (a : ℝ) :
    move p a (f+g) = move p a f + move p a g := by
  ext1 x
  exact integral_add (hf.int hp a x) (hg.int hp a x)


theorem step_deriv (hp : 2 < p) (hf : Growth k f) (hg : Growth k g)
    (hd : ∀ x, HasDerivAt f (g x) x) (x : ℝ) :
    HasDerivAt (step p f) (step p g x) x :=
  (move_deriv hp hf hg hd 1 x).sub (move_deriv hp hf hg hd (-1) x)

theorem move_comm (hp : 2 < p) (hf : Growth k f) (a b : ℝ) :
    move p a (move p b f) = move p b (move p a f) := by
  funext x
  letI := prob hp
  obtain ⟨C,hC,h⟩ := hf.translate b
  let w := fun r : ℝ => (1+|r|)^k
  have hw : Growth k w := ⟨by unfold w; fun_prop,1,one_pos.le,fun t => by
    simp [w,Real.norm_of_nonneg (by positivity : 0 ≤ (1+|t|)^k)]⟩
  have hf' := hf.cont
  have hi : Integrable (Function.uncurry (fun r s => f (x+a*r+b*s)))
      ((radii p).prod (radii p)) := by
    refine (((hw.int hp a x).const_mul C).mul_prod (envelope_int hp k)).mono' ?_ ?_
    · unfold Function.uncurry; fun_prop
    exact Eventually.of_forall fun z => h _ _
  unfold move
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with s
  apply integral_congr_ae
  filter_upwards with r
  rw [add_right_comm]

theorem iter_growth (hp : 2 < p) (hj : j ≤ k) (i : ℕ) : Growth k ((step p)^[i] (cut j)) := by
  induction i with
  | zero => exact cut_grows j hj
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.stepped hp


theorem iter_deriv (hp : 2 < p) (hj : 1 ≤ j) (i : ℕ) (x : ℝ) :
    HasDerivAt ((step p)^[i] (cut (j+1))) (((j:ℝ)+1) * (step p)^[i] (cut j) x) x := by
  induction i generalizing x with
  | zero => exact cut_deriv hj x
  | succ i ih =>
    have h := step_deriv hp (iter_growth hp (le_refl (j+1)) i)
      ((iter_growth hp (Nat.le_succ j) i).scale ((j:ℝ)+1)) ih x
    rw [step_scale] at h
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact h


/-- The random shifts have the Fubini property on every bounded box. -/
theorem Growth.box_fubini (hp : 2 < p) (hf : Growth k f) : BoxFubini p f := by
  intro x w a _
  letI := prob hp
  obtain ⟨C,_,h⟩ := hf.translate a
  have hi : IntegrableOn (fun y : ℝ => C * (1+|y|)^k) (Ioc (x-w) (x+w)) :=
    (Continuous.integrableOn_Icc (by fun_prop : Continuous (fun y : ℝ => C*(1+|y|)^k))).mono_set
      Ioc_subset_Icc_self
  have hfc := hf.cont
  apply (hi.integrable.mul_prod (envelope_int hp k)).mono'
  · unfold Function.uncurry; fun_prop
  exact Eventually.of_forall fun z => h z.1 z.2

theorem iter_step_scale (p a : ℝ) (i : ℕ) (g : ℝ → ℝ) :
    (step p)^[i] (a • g) = a • (step p)^[i] g := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih,step_scale,Function.iterate_succ_apply']

theorem ray_growth (hp : 2 < p) (hj : 1 ≤ j) (i : ℕ) :
    Growth j ((step p)^[i] (rayPower j)) := by
  rw [ray_convolution j hj,iter_step_scale]
  exact (iter_growth hp le_rfl _).scale _

theorem step_translate (hp : 2 < p) (hf : Growth k f) (w : ℝ) :
    step p (fun x => f (x+w)-f (x-w)) =
      fun x => step p f (x+w) - step p f (x-w) := by
  have he (a x : ℝ) :
      move p a (fun t => f (t+w)-f (t-w)) x = move p a f (x+w) - move p a f (x-w) := by
    unfold move
    rw [← integral_sub (hf.int hp a _) (hf.int hp a _)]
    apply integral_congr_ae
    filter_upwards with r
    rw [show x+a*r+w=x+w+a*r by ring,show x+a*r-w=x-w+a*r by ring]
  ext x
  simp only [step,Pi.sub_apply,he]
  ring

/-- A further interval contributes one more difference of translates.
The hypothesis i ≤ j+1 includes the discontinuous one-factor base case. -/
theorem box_ray_expansion (hp : 2 < p) {w : ℝ} (hw : 0 ≤ w)
    (i j : ℕ) (hij : i ≤ j+1) :
    Width.box w ((step p)^[i] (rayPower j)) =
      fun x => (step p)^[i] (rayPower (j+1)) (x+w) -
        (step p)^[i] (rayPower (j+1)) (x-w) := by
  induction i with
  | zero => exact funext (ray_box hw j)
  | succ i ih =>
    have hi : BoxFubini p ((step p)^[i] (rayPower j)) := by
      by_cases hj : 1 ≤ j
      · exact (ray_growth hp hj i).box_fubini hp
      have hj' : j = 0 := by omega
      have hi' : i = 0 := by omega
      subst i; subst j
      exact ray_fubini hp
    rw [Function.iterate_succ_apply',box_step hp hi hw,ih (by omega),
      step_translate hp (ray_growth hp (by omega) i)]
    simp only [Function.iterate_succ_apply']

theorem raw_ray (hp : 2 < p) (j : ℕ) :
    raw p j = (c p)^(j+1) • (step p)^[j+1] (rayPower j) := by
  induction j with
  | zero =>
    funext x
    simpa only [zero_add,pow_one,Pi.smul_apply,smul_eq_mul] using first_box hp x
  | succ j ih =>
    funext x
    obtain ⟨M,hM⟩ := (raw_control hp j).bounded
    let H := (step p)^[j+1] (rayPower (j+1))
    have hH : Growth (j+1) H := ray_growth hp (by omega) _
    have hb (w : ℝ) (hw : 0 < w) :
        Width.box w (raw p j) x = c p^(j+1) * (H (x+1*w) - H (x+ -1*w)) := by
      rw [ih,one_mul,neg_one_mul,← sub_eq_add_neg]
      change (∫ y in x-w..x+w, c p^(j+1) * (step p)^[j+1] (rayPower j) y) = _
      rw [intervalIntegral.integral_const_mul]
      exact congrArg (fun y => c p^(j+1)*y)
        (congrFun (box_ray_expansion hp hw.le (j+1) j le_rfl) x)
    rw [raw_succ,plus_box hp one_pos (raw_control hp j).cont hM,to_width hp,
      Pi.smul_apply,smul_eq_mul,Function.iterate_succ_apply']
    change _ = c p^(j+1+1) * ((∫ r, H (x+1*r) ∂radii p) - ∫ r, H (x+ -1*r) ∂radii p)
    rw [← integral_sub (hH.int hp _ _) (hH.int hp _ _),pow_succ' (c p) (j+1),mul_assoc,
      ← integral_const_mul (c p^(j+1))]
    exact congrArg (fun y => c p*y)
      (integral_congr_ae ((radii_pos hp).mono fun r hr => hb r hr))

theorem raw_formula (hp : 2 < p) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    raw p j x = c p ^ (j+1) / j.factorial * (step p)^[j+1] (cut j) x := by
  rw [raw_ray hp,ray_convolution j hj,iter_step_scale,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul]
  ring


def scaledSum (p : ℝ) : ℕ → ℝ → ℝ
  | 0, x => (1/2) * exponential.real {e | |x| ≤ R p e}
  | j+1, x => ∫ t : ℝ, ((1/2) * exponential.real {e | |t| ≤ R p e}) * scaledSum p j (x-t)

theorem scaledSum_raw (hp : 2 < p) (i : ℕ) (x : ℝ) :
    scaledSum p i x = J p * raw p i (J p*x) := by
  have hj := Jpos hp
  induction i generalizing x with
  | zero => exact (scaled_density hp x).symm
  | succ i ih =>
    let H := fun y => f p 1 y * raw p i (J p*x+y)
    have he : raw p (i+1) (J p*x) = ∫ y, H y := by
      rw [raw_succ,plus]
      simp only [one_mul,H]
    have hs := Measure.integral_comp_mul_left H (J p)
    rw [smul_eq_mul,abs_inv,abs_of_pos hj,← he] at hs
    rw [scaledSum,← MeasureTheory.integral_neg_eq_self]
    calc
      _ = J p * (J p * ∫ y, H (J p*y)) := by
        rw [← integral_const_mul,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with t
        rw [← scaled_density hp,ih,mul_neg,f_even,sub_neg_eq_add,mul_add]
        unfold H
        ring
      _ = _ := by rw [hs,mul_inv_cancel_left₀ hj.ne']

theorem D_normalized (hp : 2 < p) (i : ℕ) :
    D p (i+1) = 2*√((i:ℝ)+1) * scaledSum p i 0 := by
  rw [D_raw hp,scaledSum_raw hp,mul_zero,c,div_inv_eq_mul]
  ring

theorem F_step (hp : 2 < p) (hj : 1 ≤ j) :
    F p j = (step p)^[j+1] (cut j) 0 / J p ^ j := by
  have hj' := Jpos hp
  have hf : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [F,D_normalized hp,scaledSum_raw hp,mul_zero,raw_formula hp hj,c,pow_succ,inv_pow,mul_pow]
  field_simp

def spaces (k : ℕ) : Submodule ℝ (ℝ → ℝ) where
  carrier := { f | Growth k f }
  zero_mem' := ⟨continuous_const,0,le_rfl,fun x => by simp⟩
  add_mem' := fun {_ _} h g => Growth.add h g
  smul_mem' := fun c _ h => Growth.scale h c

def shift (hp : 2 < p) (a : ℝ) : Module.End ℝ (spaces k) where
  toFun f := ⟨move p a f.val, Growth.moved f.property hp a⟩
  map_add' f g := Subtype.ext (move_add hp (k:=k) f.property g.property a)
  map_smul' c f := Subtype.ext (move_scale p a c f.val)

theorem shift_pow (hp : 2 < p) (a : ℝ) (i : ℕ) (u : spaces k) :
    (((shift hp a)^i) u).val = (move p a)^[i] u.val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply,Function.iterate_succ_apply']
    exact congrArg (move p a) ih

theorem step_pow (hp : 2 < p) (i : ℕ) (u : spaces k) :
    (((shift (k:=k) hp 1 - shift (k:=k) hp (-1))^i) u).val = (step p)^[i] u.val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply,Function.iterate_succ_apply']
    exact congrArg (step p) ih

theorem signed_expansion (hp : 2 < p) (hf : Growth k f) (n : ℕ) (x : ℝ) :
    (step p)^[n] f x = ∑ j ∈ Finset.range (n+1),
      (-1:ℝ)^j * (n.choose j:ℝ) * signed p (n-j) j f x := by
  let u : spaces k := ⟨f,hf⟩
  let A : Module.End ℝ (spaces k) := shift hp 1
  let B : Module.End ℝ (spaces k) := shift hp (-1)
  have hc : Commute B A := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (move_comm hp (k:=k) v.property (-1) 1)
  have hc' : Commute (-B) A := by
    apply LinearMap.ext
    intro z
    simp only [Module.End.mul_apply,LinearMap.neg_apply,map_neg]
    exact congrArg Neg.neg (DFunLike.congr_fun hc.eq z)
  have he : A-B = -B + A := by abel
  change (step p)^[n] u.val x = _
  rw [← step_pow hp n u,he,hc'.add_pow,LinearMap.sum_apply,Submodule.coe_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hc'.pow_pow j (n-j)).eq, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ,
    LinearMap.smul_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,smul_eq_mul,
    Module.End.mul_apply]
  have negB : -B = (-1:ℝ) • B := (neg_one_smul ℝ B).symm
  rw [negB,smul_pow,LinearMap.smul_apply,map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul]
  change _ * (_ * (((shift (k:=k) hp 1)^(n-j)) (((shift hp (-1))^j) u)).val x) = _
  rw [shift_pow,shift_pow]
  change _ * (_ * signed p (n-j) j f x) = _
  ring

/-- Here n=j+1 and signed uses the unnormalized radii. -/
theorem F_binomial (hp : 2 < p) (hj : 1 ≤ j) :
    F p j = ∑ i ∈ Finset.range (j+2),
      (-1:ℝ)^i * ((j+1).choose i:ℝ) *
      (signed p (j+1-i) i (cut j) 0 / (J p)^j) := by
  rw [F_step hp hj, signed_expansion hp (cut_grows j le_rfl), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _)

end Lp.Low.AllDim
end
#print axioms Lp.Low.AllDim.F_step
#print axioms Lp.Low.AllDim.F_binomial

/-! The reflected terms in the alternating sum. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Low.AllDim
variable {p : ℝ} {k : ℕ} {f g : ℝ → ℝ}

theorem move_growth (hp : 2 < p) (hf : Growth k f) (a : ℝ) (n : ℕ) :
    Growth k ((move p a)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.moved hp a


theorem signed_growth (hp : 2 < p) (hf : Growth k f) (i j : ℕ) :
    Growth k (signed p i j f) := move_growth hp (move_growth hp hf _ _) _ _


theorem move_neg (hp : 2 < p) (hf : Growth k f) (i j : ℕ) :
    move p (-1) (signed p i j f) = signed p i (j+1) f := by
  induction i with
  | zero => simp [signed,Function.iterate_succ_apply']
  | succ i ih =>
    rw [← move_pos,move_comm hp (signed_growth hp hf _ _),ih,move_pos]

theorem signed_sub (hp : 2 < p) (hf : Growth k f) (hg : Growth k g) (i j : ℕ) :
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

theorem Growth.flip (hf : Growth k f) : Growth k (fun x => f (-x)) := by
  obtain ⟨C,hC,h⟩ := hf.bound
  exact ⟨hf.cont.comp continuous_neg,C,hC,fun x => by simpa using h (-x)⟩

theorem signed_flip (hp : 2 < p) (hf : Growth k f) (i j : ℕ) :
    signed p i j (fun x => f (-x)) = fun x => signed p j i f (-x) := by
  induction i with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← move_neg hp hf.flip,ih,move_flip,neg_neg,move_pos]
  | succ i ih =>
    rw [← move_pos,ih,move_flip,move_neg hp hf]

theorem signed_add (hp : 2 < p) (hf : Growth k f) (hg : Growth k g) (i j : ℕ) :
    signed p i j (f+g) = signed p i j f + signed p i j g := by
  induction i with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← move_neg hp (hf.add hg),ih,move_add hp (signed_growth hp hf _ _)
        (signed_growth hp hg _ _),move_neg hp hf,move_neg hp hg]
  | succ i ih =>
    rw [← move_pos,ih,move_add hp (signed_growth hp hf _ _) (signed_growth hp hg _ _),
      move_pos,move_pos]

theorem signed_even (hp : 2 < p) {k : ℕ} (hk' : k ≠ 0) (he : Even k) (i j : ℕ) :
    signed p i j (cut k) 0 = signed p i j (fun x => x^k) 0 - signed p j i (cut k) 0 := by
  have h : Growth k (fun x : ℝ => x^k) := by
    refine ⟨by fun_prop,1,one_pos.le,fun x => ?_⟩
    rw [norm_pow,Real.norm_eq_abs,one_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (show |x| ≤ 1+|x| by linarith) k
  have hc := cut_grows k le_rfl
  have hc' : cut k = (fun x : ℝ => x^k) - fun x => cut k (-x) := by
    ext1 x
    rw [Pi.sub_apply,cut,cut]
    rcases le_total 0 x with hx|hx
    · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),zero_pow hk',sub_zero]
    rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),zero_pow hk',he.neg_pow,sub_self]
  conv_lhs => rw [hc',signed_sub hp h hc.flip, signed_flip hp hc,Pi.sub_apply,neg_zero]

theorem signed_odd (hp : 2 < p) {k : ℕ} (he : Odd k) (i j : ℕ) :
    signed p i j (cut k) 0 = signed p i j (fun x => x^k) 0 + signed p j i (cut k) 0 := by
  have hn : k ≠ 0 := by obtain ⟨n,hn⟩ := he; omega
  have hc := cut_grows k le_rfl
  have hc' : (fun x : ℝ => x^k) = cut k - fun x => cut k (-x) := by
    ext1 x
    rw [Pi.sub_apply,cut,cut]
    rcases le_total 0 x with hx|hx
    · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),zero_pow hn,sub_zero]
    rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),zero_pow hn,
      he.neg_pow,zero_sub,neg_neg]
  rw [hc',signed_sub hp hc hc.flip,signed_flip hp hc,Pi.sub_apply,neg_zero,sub_add_cancel]


theorem middle (hp : 2 < p) (hk : k ≠ 0) (i : ℕ) :
    signed p i i (cut k) 0 = signed p i i (fun x : ℝ => |x|^k) 0 / 2 := by
  have h : (fun x : ℝ => |x|^k) = cut k + fun x => cut k (-x) := by
    ext x
    rw [Pi.add_apply,cut,cut]
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),zero_pow hk,add_zero]
    rw [abs_of_nonpos hx,max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),zero_pow hk,zero_add]
  have hc := cut_grows k le_rfl
  rw [h,signed_add hp hc hc.flip,signed_flip hp hc,Pi.add_apply,neg_zero]
  ring

theorem pair_reflected (hp : 2 < p) (hk : k ≠ 0) (i j : ℕ) :
    signed p i j (cut k) 0 + (-1:ℝ)^(k+1)*signed p j i (cut k) 0 =
    signed p i j (fun x => x^k) 0 + 2*(-1:ℝ)^(k+1)*signed p j i (cut k) 0 := by
  rcases Nat.even_or_odd k with he|ho
  · rw [signed_even hp hk he i j,pow_succ,he.neg_one_pow]
    ring
  rw [signed_odd hp ho i j,pow_succ,ho.neg_one_pow]
  ring

end Lp.Low.AllDim
end
#print axioms Lp.Low.AllDim.pair_reflected
#print axioms Lp.Low.AllDim.middle
