import LowSimplex
import LowScale
import LowWeight
import LowFormulas

/-! Ordering and convex comparison of the signed tails. -/
noncomputable section
open MeasureTheory Filter Set Real
namespace Lp.Low
variable {p : ℝ} {f : ℝ → ℝ}

theorem signed_nonneg (hf : ∀ x, 0 ≤ f x) (p : ℝ) (i j : ℕ) (x : ℝ) :
    0 ≤ signed p i j f x := by
  induction i generalizing x with
  | zero =>
    induction j generalizing x with
    | zero => exact hf x
    | succ j ih =>
      have he : signed p 0 (j+1) f = move p (-1) (signed p 0 j f) := by
        simp [signed,Function.iterate_succ_apply']
      rw [he,move]
      exact integral_nonneg fun _ => ih _
  | succ i ih =>
    rw [← move_pos,move]
    exact integral_nonneg fun _ => ih _

theorem L_nonneg (hp : 2 < p) {n j : ℕ} : 0 ≤ L p n j := by
  exact div_nonneg (signed_nonneg (f := cut (n-1)) (fun _ => by unfold cut; positivity)
    p j (n-j) 0) (pow_nonneg (Jpos hp).le _)

theorem signed_mono (hp : 2 < p) (hf : Growth f) (hm : Monotone f) (i j : ℕ) :
    Monotone (signed p i j f) := by
  induction i with
  | zero =>
    induction j with
    | zero => exact hm
    | succ j ih =>
      rw [← move_neg hp hf]
      intro x y h
      have hc := signed_growth hp hf 0 j
      exact integral_mono (hc.int hp _ _) (hc.int hp _ _)
        (fun _ => ih (add_le_add h le_rfl))
  | succ i ih =>
    rw [← move_pos]
    intro x y h
    have hc := signed_growth hp hf i j
    exact integral_mono (hc.int hp _ _) (hc.int hp _ _)
      (fun _ => ih (add_le_add h le_rfl))

namespace AllDim

theorem signed_mono (hp : 2 < p) {k : ℕ} (hf : Growth k f) (hm : Monotone f) (i j : ℕ) :
    Monotone (signed p i j f) := by
  induction i with
  | zero =>
    induction j with
    | zero => exact hm
    | succ j ih =>
      rw [← move_neg hp hf]
      intro x y h
      have hc := signed_growth hp hf 0 j
      exact integral_mono (hc.int hp _ _) (hc.int hp _ _)
        (fun _ => ih (add_le_add h le_rfl))
  | succ i ih =>
    rw [← move_pos]
    intro x y h
    have hc := signed_growth hp hf i j
    exact integral_mono (hc.int hp _ _) (hc.int hp _ _)
      (fun _ => ih (add_le_add h le_rfl))

end AllDim

theorem U_step (p : ℝ) {n : ℕ} (hn : 2 ≤ n) (e : Fin n → ℝ) :
    AllDim.U p 2 e = AllDim.U p 1 e - 2 * R p (e ⟨1,hn⟩) := by
  let i : Fin n := ⟨1,hn⟩
  have hs : (Finset.univ.filter fun j : Fin n => j.val < 2) =
      insert i (Finset.univ.filter fun j : Fin n => j.val < 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ,true_and,Finset.mem_insert,
      Fin.ext_iff,i]
    omega
  have hi : i ∉ (Finset.univ.filter fun j : Fin n => j.val < 1) := by simp [i]
  rw [AllDim.U,AllDim.U,hs,Finset.sum_insert hi]
  unfold i
  ring

theorem negative_cut_int (hp : 2 < p) {n j : ℕ} (hj : j ≤ n) :
    Integrable (fun e => cut (n-1) (-AllDim.U p j e)) (AllDim.samples n) := by
  have ht := Jpos hp
  have hc := AllDim.cut_grows (n-1) le_rfl
  have he := (AllDim.sample_integral hp hc.flip (fun _ => by unfold cut; positivity) hj 0).1
  refine (he.div_const (Overlap.J p^(n-1))).congr ?_
  filter_upwards with e
  change cut (n-1) (-(0+AllDim.signedSum p j e)) / Overlap.J p^(n-1) = _
  rw [AllDim.U_eq,zero_add,cut,cut,← div_pow,← neg_div]
  congr 1
  rcases le_total 0 (-AllDim.signedSum p j e) with h|h
  · rw [max_eq_left h,max_eq_left (div_nonneg h ht.le)]
  rw [max_eq_right h,zero_div,max_eq_right (div_nonpos_of_nonpos_of_nonneg h ht.le)]

theorem L_order (hp : 2 < p) {n : ℕ} (hn : 2 ≤ n) : L p n 1 ≤ L p n 2 := by
  have hn' : 1 ≤ n := by omega
  rw [L_expectation hp hn',L_expectation hp hn]
  refine integral_mono_ae (negative_cut_int hp hn') (negative_cut_int hp hn) ?_
  have hae : ∀ᵐ e ∂AllDim.samples n, 0 < e ⟨1,hn⟩ :=
    (measurePreserving_eval (fun _ : Fin n => exponential) ⟨1,hn⟩).quasiMeasurePreserving.ae
      exponential_pos
  filter_upwards [hae] with e he
  have hr : 0 < R p (e ⟨1,hn⟩) := div_pos (Real.rpow_pos_of_pos he _) (Jpos hp)
  change cut _ (-AllDim.U p 1 e) ≤ cut _ (-AllDim.U p 2 e)
  rw [U_step p hn e,cut,cut]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) _

/-- Both corrections lie between explicit multiples of the larger tail and zero. -/
theorem correction_interval (hp : 2 < p) :
    (-8 * L p 4 2 ≤ -8 * L p 4 1 ∧ -8 * L p 4 1 ≤ 0) ∧
    (-20 * L p 5 2 ≤ 10 * L p 5 1 - 20 * L p 5 2 ∧ 10 * L p 5 1 - 20 * L p 5 2 ≤ 0) := by
  have h₄ := L_order hp (n := 4) (by decide)
  have h₅ := L_order hp (n := 5) (by decide)
  refine ⟨⟨by linarith only [h₄],by linarith only [L_nonneg (n := 4) (j := 1) hp]⟩,
    ⟨by linarith only [L_nonneg (n := 5) (j := 1) hp],?_⟩⟩
  linarith only [h₅,L_nonneg (n := 5) (j := 2) hp]

theorem corrections_upper (hp : 2 < p) :
    (L p 4 1 ≤ L p 4 2 ∧ -8 * L p 4 1 ≤ 0) ∧
    (L p 5 1 ≤ L p 5 2 ∧ 10 * L p 5 1 - 20 * L p 5 2 ≤ 0) := by
  have h₄ := L_order hp (n := 4) (by decide)
  have h₅ := L_order hp (n := 5) (by decide)
  exact ⟨⟨h₄,(correction_interval hp).1.2⟩,⟨h₅,(correction_interval hp).2.2⟩⟩

theorem corrections_lower (h₄ : L 7.5 4 1 < 1/100000) (h₅ : L 9.048 5 2 < 1/100000) :
    -20/100000 < -8 * L 7.5 4 1 ∧
    -20/100000 < 10 * L 9.048 5 1 - 20 * L 9.048 5 2 := by
  constructor
  · linarith only [h₄]
  linarith only [h₅,L_nonneg (n := 5) (j := 1) (by norm_num : (2:ℝ) < 9.048)]

def Mid (f : ℝ → ℝ) := ∀ x y : ℝ, f ((x+y)/2) ≤ (f x+f y)/2

theorem mid_cut : Mid (cut 4) := by
  intro x y
  have h : max ((x+y)/2) 0 ≤ (max x 0 + max y 0)/2 :=
    max_le (by linarith [le_max_left x 0,le_max_left y 0]) (by positivity)
  apply (pow_le_pow_left₀ (le_max_right _ _) h 4).trans
  unfold cut
  generalize max x 0 = a
  generalize max y 0 = b
  have e : 0 ≤ (a-b)^2 * (7*a^2 + 10*a*b + 7*b^2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (a+b)])
  nlinarith

theorem mid_move (hp : 2 < p) (hf : Growth f) (hm : Mid f) (a : ℝ) : Mid (move p a f) := by
  intro x y
  unfold move
  rw [← integral_add (hf.int hp _ _) (hf.int hp _ _),← integral_div]
  apply integral_mono (hf.int hp _ _) (((hf.int hp _ _).add (hf.int hp _ _)).div_const 2)
  intro r
  change f ((x+y)/2+a*r) ≤ (f (x+a*r)+f (y+a*r))/2
  rw [show (x+y)/2+a*r = ((x+a*r)+(y+a*r))/2 by ring]
  exact hm _ _

theorem mid_signed (hp : 2 < p) (i : ℕ) : Mid (signed p 0 i (cut 4)) := by
  have hc := cut_grows 4 le_rfl
  induction i with
  | zero => exact mid_cut
  | succ i ih =>
    rw [← move_neg hp hc]
    exact mid_move hp (signed_growth hp hc 0 i) ih _

theorem pair_jensen (hp : 2 < p) (hf : Growth f) (hm : Mid f) :
    move p 1 (move p 1 f) 0 ≤ ∫ r, f (2*r) ∂radii p := by
  letI := prob hp
  have hi : Integrable (fun r => f (2*r)) (radii p) := by
    simpa only [zero_add] using hf.int hp 2 0
  let K := ∫ r, f (2*r) ∂radii p
  have hc (b : ℝ) : (∫ _x, b ∂radii p) = b := by simp
  have he : (∫ r, (f (2*r)+K)/2 ∂radii p) = K := by
    rw [integral_div,integral_add hi (integrable_const _),hc]
    unfold K; ring
  change _ ≤ K
  apply le_trans _ he.le
  refine integral_mono ((hf.moved hp 1).int hp 1 0)
    ((hi.add (integrable_const K)).div_const 2) ?_
  intro r
  change move p 1 f (0+1*r) ≤ (f (2*r)+K)/2
  rw [zero_add,one_mul]
  have he' : (∫ s, (f (2*r)+f (2*s))/2 ∂radii p) = (f (2*r)+K)/2 := by
    rw [integral_div,integral_add (integrable_const _) hi,hc]
  apply le_trans _ he'.le
  refine integral_mono (hf.int hp 1 r) (((integrable_const (f (2*r))).add hi).div_const 2) ?_
  intro s
  change f (r+1*s) ≤ (f (2*r)+f (2*s))/2
  rw [show r+1*s = (2*r+2*s)/2 by ring]
  exact hm _ _

end Lp.Low
end

/-! Appendix, lines 1858–1868. The positive-part comparison for every
number of positive and negative signs. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Low.AllDim
open Overlap (J)
variable {p : ℝ} {k h : ℕ} {f : ℝ → ℝ}

def Conv (f : ℝ → ℝ) := ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
  f (a*x+b*y) ≤ a*f x+b*f y

theorem conv_cut (h : ℕ) : Conv (cut h) := by
  intro x y a b ha hb hab
  have l : max (a*x+b*y) 0 ≤ a * max x 0 + b * max y 0 :=
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) (by positivity)
  exact (pow_le_pow_left₀ (le_max_right _ _) l h).trans
    ((convexOn_pow h).2 (show max x 0 ∈ Ici (0:ℝ) from le_max_right x 0)
      (show max y 0 ∈ Ici (0:ℝ) from le_max_right y 0) ha hb hab)

/-- Jensen with all j equal weights in a single finite sum. -/
theorem finite_jensen (hc : Conv f) {j : ℕ} (hj : 0 < j) (x : ℝ) (a : Fin j → ℝ) :
    f (x + ∑ i, a i) ≤ ∑ i, (1/(j:ℝ)) * f (x + (j:ℝ)*a i) := by
  have hcn : ConvexOn ℝ Set.univ f :=
    ⟨convex_univ,fun x _ y _ a b ha hb hab => hc x y a b ha hb hab⟩
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hw : (∑ _ : Fin j, 1/(j:ℝ)) = 1 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have he : (∑ i, (1/(j:ℝ))*(x+(j:ℝ)*a i)) = x + ∑ i, a i := by
    simp_rw [mul_add,← mul_assoc,one_div_mul_cancel hj'.ne',one_mul]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,hw,one_mul]
  have h := hcn.map_sum_le (fun _ _ => (one_div_pos.mpr hj').le) hw
    (p := fun i => x+(j:ℝ)*a i) (fun _ _ => mem_univ _)
  simpa only [smul_eq_mul,he] using h

theorem collapse (hp : 2 < p) (hf : Growth k f) (hc : Conv f) (j : ℕ) (x : ℝ) :
    (move p 1)^[j] f x ≤ move p (j:ℝ) f x := by
  letI := prob hp
  rcases j.eq_zero_or_pos with hj|hj
  · subst j; simp [move]
  let G := fun t : ℝ => f (x+(j:ℝ)*t^(1/p))
  have hi : Integrable G exponential := by
    have ht := hf.int hp (j:ℝ) x
    rw [← exp_power_map hp] at ht
    exact (integrable_map_measure ht.aestronglyMeasurable
      (by fun_prop : AEMeasurable (fun t : ℝ => t^(1/p)) exponential)).mp ht
  have hi' (i : Fin j) : Integrable (fun e : Fin j → ℝ => G (e i)) (samples j) :=
    integrable_comp_eval (μ := fun _ : Fin j => exponential) (i := i) hi
  have he (i : Fin j) : (∫ e, G (e i) ∂samples j) = move p (j:ℝ) f x := by
    rw [move,exponential_radii hp]
    exact integral_comp_eval (μ := fun _ : Fin j => exponential) (i := i) hi.aestronglyMeasurable
  have h₁ := sample_signed hp hf (show 0 ≤ j from Nat.zero_le _) x
  simp only [Nat.sub_zero,signedSum,Nat.not_lt_zero,if_false,one_mul] at h₁
  let H := fun i : Fin j => fun e : Fin j → ℝ => 1/(j:ℝ)*G (e i)
  have hH (i : Fin j) (_ : i ∈ Finset.univ) : Integrable (H i) (samples j) :=
    (hi' i).const_mul _
  have h₂ : (∫ e, ∑ i, H i e ∂samples j) = move p (j:ℝ) f x := by
    rw [integral_finset_sum _ hH]
    simp only [H,integral_const_mul,he,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
    field_simp
  have hscaled : Conv (fun z => f (z * J p)) := by
    intro a b u v hu hv huv
    dsimp only
    rw [add_mul,mul_assoc,mul_assoc]
    exact hc _ _ _ _ hu hv huv
  have hjens (e : Fin j → ℝ) :
      f (x + ∑ i, (e i)^(1/p)) ≤ ∑ i, H i e := by
    have h := finite_jensen hscaled hj (x / J p) (fun i => R p (e i))
    simp only [add_mul,Finset.sum_mul,div_mul_cancel₀ _ (Jpos hp).ne',
      mul_assoc,R] at h
    exact h
  have h₃ : (∫ e, f (x + ∑ i, (e i)^(1/p)) ∂samples j) ≤ (∫ e, ∑ i, H i e ∂samples j) :=
    integral_mono h₁.1 (integrable_finset_sum _ hH)
      hjens
  rw [h₁.2,h₂] at h₃
  exact h₃

/-- Apply Jensen to the positive radii at fixed negative shift, then
integrate over the remaining independent radii. -/
theorem jensen_shifted (hp : 2 < p) (h j r : ℕ) (x : ℝ) :
    signed p j r (cut h) x ≤ move p (j:ℝ) (signed p 0 r (cut h)) x := by
  have hf := cut_grows h le_rfl
  induction r generalizing x with
  | zero => exact collapse hp hf (conv_cut h) j x
  | succ r ih =>
    have hg := signed_growth hp hf 0 r
    rw [← move_neg hp hf,← move_neg hp hf,move_comm hp hg (j:ℝ) (-1)]
    exact integral_mono ((signed_growth hp hf j r).int hp (-1) x)
      ((hg.moved hp (j:ℝ)).int hp (-1) x) (fun _ => ih _)

theorem L_jensen (hp : 2 < p) (n j : ℕ) :
    L p n j ≤ (∫ r, signed p 0 (n-j) (cut (n-1)) (j*r) ∂radii p) / J p^(n-1) := by
  have h := jensen_shifted hp (n-1) j (n-j) 0
  simp only [move,zero_add] at h
  exact div_le_div_of_nonneg_right h (pow_nonneg (Jpos hp).le _)

theorem L_one_exact (p : ℝ) (n : ℕ) :
    L p n 1 = (∫ r, signed p 0 (n-1) (cut (n-1)) (1*r) ∂radii p) / J p^(n-1) := by
  simp [L,signed,move]

end Lp.Low.AllDim
end
#print axioms Lp.Low.AllDim.L_jensen
#print axioms Lp.Low.AllDim.L_one_exact


/-! Appendix, Step 2. The simultaneous integral is used for the
ratio estimate. Its nested form is used for the numerical bounds. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Low.AllDim
open Overlap (J)
open Curv
variable {p t a u : ℝ} {h : ℕ}
set_option maxHeartbeats 800000

def simplex (p t : ℝ) (h : ℕ) (M : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, u => cut h u / (1+a)^M
  | k+1, a, u => ∫ x, x^(p-1) * simplex p t h M k (a+x^p) (u-x) ∂slab t

theorem pref_product (p : ℝ) (h k : ℕ) :
    pref p h k = ∏ i ∈ Finset.range k, ((h:ℝ)+(i+1)*p) := by
  induction k with
  | zero => simp [pref]
  | succ k ih => rw [pref, Finset.prod_range_succ, ih]

def ratioBound (p : ℝ) (n j : ℕ) :=
  let h := n-1
  let k := n-j
  (∏ i ∈ Finset.range k, ((h:ℝ)+(i+1)*p)) *
    simplex p j h (1+(h:ℝ)/p+k) k 0 j

def ratioIntegral (p : ℝ) (n j : ℕ) :=
  let h := n-1
  let r := n-j
  (∏ i ∈ Finset.range r, ((h:ℝ)+(i+1)*p)) *
    ratio_simplex p j h (1+(h:ℝ)/p+r) r

theorem L_integral (hp : 2 < p) {n j : ℕ} (hn : 2 ≤ n) :
    ((∫ r, signed p 0 (n-j) (cut (n-1)) (j*r) ∂radii p) / J p^(n-1)) / m p (n-1) =
    ratioIntegral p n j := by
  have hh : n-1 ≠ 0 := by omega
  have he := ratios_after_time hp hh (j:ℝ) (n-j)
  rw [finite_simplex hh,pref_product] at he
  have hm := m_pos hp (n-1)
  have hj := Jpos hp
  rw [he]
  have iden (A B : ℝ) : A * (m p (n-1)*J p^(n-1)) * B / J p^(n-1) / m p (n-1) = A*B := by
    field_simp
  exact iden _ _

theorem original_ratio (hp : 2 < p) {n j : ℕ} (hj : 1 ≤ j) (hj' : 2*j < n) :
    L p n j / m p (n-1) ≤ ratioIntegral p n j ∧
    (j = 1 → L p n j / m p (n-1) = ratioIntegral p n j) := by
  rw [← L_integral hp (by omega : 2 ≤ n)]
  constructor
  · exact div_le_div_of_nonneg_right (L_jensen hp n j) (m_pos hp _).le
  intro h
  subst j
  rw [L_one_exact, Nat.cast_one]

end Lp.Low.AllDim
end
noncomputable section
open MeasureTheory Set Real
namespace Lp.Low.AllDim
variable {p t a u M : ℝ} {h : ℕ}

theorem slack_zero (hh : h ≠ 0) (hu : u ≤ 0) (k : ℕ) :
    simplex p t h M k a u = 0 := by
  induction k generalizing a u with
  | zero => rw [simplex,cut,max_eq_right hu,zero_pow hh,zero_div]
  | succ k ih =>
    rw [simplex]
    apply integral_eq_zero_of_ae
    filter_upwards [slab_pos t] with x hx
    rw [ih (by linarith : u-x ≤ 0),mul_zero]
    rfl

theorem simplex_open (hh : h ≠ 0) (hu : 0 ≤ u) (ht : u ≤ t) (k : ℕ) :
    simplex p t h M k a u = openSimplex p h M k a u := by
  induction k generalizing a u with
  | zero => rw [simplex,openSimplex,cut,max_eq_left hu]
  | succ k ih =>
    rw [simplex,openSimplex,slab_shrink ht (fun x hx => by
      rw [slack_zero hh (sub_nonpos.mpr hx),mul_zero]),slab,
      integral_Icc_eq_integral_Ioc,integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [ih (sub_nonneg.mpr hx.2.le) (by linarith [hx.1] : u-x ≤ t)]

/-- Ratio estimate, including equality for j=1. The r-fold integral uses
nested variables x∈[0,j]. The final positive-part power vanishes wherever
the sum is at least j. -/
theorem L_ratio (hp : 2 < p) {n j : ℕ} (hj : 1 ≤ j) (hj' : 2*j < n) :
    L p n j / m p (n-1) ≤ ratioBound p n j ∧
    (j = 1 → L p n j / m p (n-1) = ratioBound p n j) := by
  have hh : n-1 ≠ 0 := by omega
  have eq : ratioBound p n j = ratioIntegral p n j := by
    have hp₀ : 0 < p := by linarith
    unfold ratioBound ratioIntegral
    dsimp only
    rw [simplex_open hh (Nat.cast_nonneg j) le_rfl,← finite_simplex hh,
      nested_simplex hp hh le_rfl (Nat.cast_nonneg j) (by positivity)]
  rw [eq]
  exact original_ratio hp hj hj'

end Lp.Low.AllDim
end
#print axioms Lp.Low.AllDim.L_ratio

#print axioms Lp.Low.AllDim.original_ratio



noncomputable section
open MeasureTheory Filter Set Real
namespace Lp.Low
variable {p : ℝ}
theorem L5_jensen (hp : 2 < p) :
    L p 5 2 ≤ (∫ r, signed p 0 3 (cut 4) (2*r) ∂radii p) / Overlap.J p^4 := by
  simpa using AllDim.L_jensen hp 5 2

end Lp.Low
end
