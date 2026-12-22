import Restore4Exact

/-! # Estimating the remainder beyond the first zero

The lobe envelope controls the main part of the tail via a Laplace integral.
The residual part is estimated separately in dimensions four and above four.
-/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail

variable {m : ℕ} {q θ s ρ : ℝ}

theorem k_range (hθ : θ ∈ Ioo (0:ℝ) (2/5)) : k θ ∈ Ioo (5/9:ℝ) 1 := by
  have hd : 0 < 1+2*θ := by linarith [hθ.1]
  constructor
  · rw [k,lt_div_iff₀ hd]
    linarith [hθ.2]
  rw [k,div_lt_iff₀ hd]
  linarith [hθ.1]

def lam := 1 / √21

def Y (ρ t : ℝ) := min (t ^ 2 / 2 - ρ ^ 2 / 2 + 4 / 5 * (ρ ^ 2 / 2 - 1)) 3

def laplace (m : ℕ) (q ρ s : ℝ) :=
  expectation q ρ (fun t => exp (-(m : ℝ) * s * Y ρ t))

def J (m : ℕ) (q ρ θ s : ℝ) :=
  √(U m s) * invWeight m θ s * (1 - s) ^ m * laplace m q ρ s

structure TailControl (m : ℕ) (q ρ θ : ℝ) : Prop where
  radius : 0 < ρ
  cutoff : 1 ≤ ρ ^ 2 / 2
  oscillation : ∀ t ∈ Ioi ρ, |chi q t| ≤ lam
  envelope : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioi ρ, s ≤ 1 / 3 ∨ √s * t ≤ ρ →
    |chi q (√s * t)| ≤ (1 - s) * exp (-s * Y ρ t)
  small : ∀ s ∈ Ioo (0 : ℝ) 1, m + 2 = 4 ∨ s ≤ 1 / 2 →
    J m q ρ θ s < 1 - budget (m + 2) s

theorem lam_pos : 0 < lam := by unfold lam; positivity

theorem lam_sq : lam ^ 2 = 1 / 21 := by
  rw [lam, div_pow, Real.sq_sqrt (by norm_num), one_pow]

/-- Monotonicity of m^(5/2) λ^m, with the factor √3 absorbed. -/
private theorem decay_step (hm : 3 ≤ m) :
    ((m:ℝ)+1)^2 * √(((m:ℝ)+1)/3) * lam <
    (m:ℝ)^2 * √((m:ℝ)/3) := by
  have hm' : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp := lam_pos
  have h : ((m:ℝ)+1)^5 ≤ (4/3*(m:ℝ))^5 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,mul_pow,lam_sq,sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
  linarith only [h,show 0 < (m:ℝ)^5 by positivity]

private theorem fifth_decay (hm : 3 ≤ m) : (m:ℝ)^2 * √((m:ℝ)/3) * lam^m ≤ 9*lam^3 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    push_cast
    rw [pow_succ lam, ← mul_assoc, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (decay_step hm).le (pow_nonneg lam_pos.le _)).trans ih

private theorem invWeight_nonneg (hm : 2 ≤ m) (hθ : θ ∈ Ioo (0 : ℝ) (2/5))
    (hs : s ∈ Ioo (0 : ℝ) 1) : 1 ≤ invWeight m θ s := by
  have hs0 := hs.1
  have hs1 := sub_pos.mpr hs.2
  have hθ0 := hθ.1
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 := sub_nonneg.mpr hm'
  unfold invWeight k
  exact le_add_of_nonneg_right (by positivity)

private theorem invWeight_bound (hm : 3 ≤ m) (hθ : θ ∈ Ioo (0 : ℝ) (2/5))
    (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    invWeight m θ s - 1 ≤ 4 * (m : ℝ) ^ 2 * s := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hk : k θ ≤ 1 := (k_range hθ).2.le
  have hp : 0 < k θ := one_div_pos.mpr (by linarith [hθ.1])
  have hm0 : 0 ≤ (m : ℝ) - 2 := by linarith
  have hd : 0 < 1 - s := by linarith
  unfold invWeight
  rw [add_sub_cancel_left, div_le_iff₀ (by positivity)]
  have hquad : (1 + (m : ℝ)) * (2 + ((m : ℝ) - 2) * (1 / 2) / 2) ≤ (m : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((m : ℝ) - 3)]
  calc
    _ ≤ (1 + 1 * (m : ℝ)) * (2 + ((m : ℝ) - 2) * (1 / 2) / 2) * s := by gcongr
    _ ≤ (m : ℝ) ^ 2 * s := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hquad hs.le
    _ ≤ _ := by
      have he : (1 / 4 : ℝ) ≤ (1 - s) ^ 2 := by nlinarith [sq_nonneg (1 / 2 - s)]
      nlinarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 4 * (m : ℝ) ^ 2 * s by positivity)]

theorem weight_normalized {n : ℕ} (hn : 3 ≤ n) (hm : n < m)
    (hθ : θ ∈ Ioo (0 : ℝ) (2/5)) (hs : s ∈ Ioo (0:ℝ) 1) :
    (invWeight m θ s - 1) / (m:ℝ)^2 < (invWeight n θ s - 1) / (n:ℝ)^2 ∧
    invWeight m θ s / (m:ℝ)^2 < invWeight n θ s / (n:ℝ)^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm' : (n:ℝ) < m := by exact_mod_cast hm
  have ha := hn'.trans hm'
  have hs' := sub_pos.mpr hs.2
  have hs0 := hs.1
  have hk : 0 < k θ := one_div_pos.mpr (by linarith [hθ.1])
  have h2 : 0 < 2-s := by linarith
  have he (i : ℕ) (hi : 0 < (i:ℝ)) :
      (invWeight i θ s - 1)/(i:ℝ)^2 =
        s/(1-s)^2 * (k θ + 1/i) * (s/2+(2-s)/i) := by
    unfold invWeight
    field_simp
    ring
  have h : (invWeight m θ s - 1)/(m:ℝ)^2 < (invWeight n θ s - 1)/(n:ℝ)^2 := by
    rw [he m ha, he n hn']
    have h₀ : 1/(m:ℝ) < 1/(n:ℝ) := one_div_lt_one_div_of_lt hn' hm'
    have h₁ : (2-s)/(m:ℝ) < (2-s)/(n:ℝ) := by
      simpa only [mul_one_div] using mul_lt_mul_of_pos_left h₀ h2
    calc
      _ < s/(1-s)^2 * (k θ + 1/m) * (s/2+(2-s)/n) :=
        mul_lt_mul_of_pos_left (by linarith only [h₁]) (by positivity)
      _ < _ := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left (by linarith only [h₀]) (by positivity)) (by positivity)
  refine ⟨h,?_⟩
  rw [sub_div,sub_div] at h
  have hi : 1/(m:ℝ)^2 < 1/(n:ℝ)^2 := by gcongr
  linarith


def chordError (m : ℕ) (θ s : ℝ) :=
  (invWeight m θ s - 1) * (√(U m 1) * lam ^ m) +
    (if s ≤ 1 / 3 then 0 else invWeight m θ s * √(U m s) * lam ^ m)

private def normalizedError (m : ℕ) (θ s : ℝ) :=
  ((invWeight m θ s - 1)/(m:ℝ)^2) * √(U m 1 / ((m:ℝ)/3)) +
    (if s ≤ 1 / 3 then 0 else invWeight m θ s/(m:ℝ)^2 * √(U m s / ((m:ℝ)/3)))

theorem U_normalized {n : ℕ} (hn : 3 ≤ n) (hm : n < m) (y : ℝ) :
    U m y / (m:ℝ) < U n y / (n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm' : (n:ℝ) < m := by exact_mod_cast hm
  rw [div_lt_div_iff₀ (hn'.trans hm') hn',U,U]
  linarith

private theorem error_factor (hm : 3 ≤ m) (h : 0 < s) :
    chordError m θ s = normalizedError m θ s * ((m:ℝ)^2 * √((m:ℝ)/3) * lam^m) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp : 0 < √((m:ℝ)/3) := by positivity
  have h₀ : 0 ≤ U m 1 := by unfold U; positivity
  have h₁ : 0 ≤ U m s := by unfold U; positivity
  unfold chordError normalizedError
  rw [Real.sqrt_div h₀,Real.sqrt_div h₁]
  split <;> field_simp
  ring

theorem chordError_step (hm : 3 ≤ m) (hθ : θ ∈ Ioo (0:ℝ) (2/5))
    (hs : s ∈ Ioo (0:ℝ) 1) : chordError (m+1) θ s < chordError m θ s := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have he (n : ℕ) (hn : 3 ≤ n) : 0 < invWeight n θ s - 1 := by
    have hn' : 0 < (n:ℝ)-2 := sub_pos.mpr (by exact_mod_cast (show 2 < n by omega))
    have h₀ := hθ.1
    have h₁ := hs.1
    have h₂ := sub_pos.mpr hs.2
    rw [invWeight,add_sub_cancel_left,k]
    positivity
  have hn : 3 ≤ m+1 := by omega
  have hu (y : ℝ) : √(U (m+1) y / (((m+1:ℕ):ℝ)/3)) ≤ √(U m y / ((m:ℝ)/3)) := by
    apply Real.sqrt_le_sqrt
    rw [div_div_eq_mul_div,div_div_eq_mul_div]
    have hv := mul_le_mul_of_nonneg_right (U_normalized hm (Nat.lt_succ_self m) y).le
      (show (0:ℝ) ≤ 3 by norm_num)
    rwa [div_mul_eq_mul_div,div_mul_eq_mul_div] at hv
  obtain ⟨ha,hb⟩ := weight_normalized hm (Nat.lt_succ_self m) hθ hs
  have ho : normalizedError (m+1) θ s ≤ normalizedError m θ s := by
    unfold normalizedError
    apply add_le_add
    · exact mul_le_mul ha.le (hu 1) (sqrt_nonneg _) (div_nonneg (he m hm).le (sq_nonneg _))
    split
    · exact le_rfl
    exact mul_le_mul hb.le (hu s) (sqrt_nonneg _) (div_nonneg (by linarith [he m hm]) (sq_nonneg _))
  have hs' : 0 < normalizedError (m+1) θ s := by
    unfold normalizedError
    have h₀ := he (m+1) hn
    have h₁ : 0 < invWeight (m+1) θ s := by linarith
    unfold U
    split <;> positivity
  have hl := lam_pos
  rw [error_factor hn hs.1,error_factor hm hs.1]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right ho (by positivity))
  apply mul_lt_mul_of_pos_left _ hs'
  rw [pow_succ lam,← mul_assoc,mul_right_comm]
  push_cast
  exact mul_lt_mul_of_pos_right (decay_step hm) (by positivity)

theorem chordError_decreasing (hθ : θ ∈ Ioo (0:ℝ) (2/5)) (hs : s ∈ Ioo (0:ℝ) 1) :
    StrictAntiOn (fun n => chordError n θ s) (Ici 3) := by
  intro n hn m hm hnm
  clear hm
  change 3 ≤ n at hn
  change chordError m θ s < chordError n θ s
  induction m, hnm using Nat.le_induction with
  | base => exact chordError_step hn hθ hs
  | succ m h ih => exact (chordError_step (by omega) hθ hs).trans ih

theorem high_error (hm : 3 ≤ m) (hθ : θ ∈ Ioo (0 : ℝ) (2/5))
    (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s ≤ 1 / 2) :
    (invWeight m θ s - 1) * (√(U m 1) * lam ^ m) +
      (if s ≤ 1 / 3 then 0 else invWeight m θ s * √(U m s) * lam ^ m) <
        budget (m+2) s := by

  have h := (chordError_decreasing hθ hs).antitoneOn
    (left_mem_Ici : (3:ℕ) ∈ Ici 3) (show m ∈ Ici 3 from hm) hm
  refine h.trans_lt ?_
  have h₀ := hs.1
  have hl := lam_pos
  have hi := invWeight_bound (m:=3) le_rfl hθ h₀ hs'
  norm_num at hi
  have he : invWeight 3 θ s - 1 ≤ 36*s := by linarith
  have h₁ : √(U 3 1) < 5/3 := by
    rw [Real.sqrt_lt (by unfold U; positivity) (by norm_num)]
    norm_num [U]
  have h₂ : √(U 3 s) < 4/3 := by
    rw [Real.sqrt_lt (by unfold U; positivity) (by norm_num)]
    norm_num [U];linarith
  have hb := mul_le_mul he (mul_le_mul_of_nonneg_right h₁.le (pow_nonneg hl.le 3))
    (by positivity) (by positivity)
  have hc : 112*lam^3 < 7/6 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [mul_pow,← pow_mul,show 3*2=2*3 by decide,pow_mul,lam_sq]
    rw [← mul_lt_mul_iff_right₀ (show (0:ℝ) < 756 by norm_num)]
    convert (show (1024:ℝ) < 1029 by norm_num) using 1 <;> norm_num
  have hd := mul_lt_mul_of_pos_right hc h₀
  rw [chordError,budget,if_neg (by omega : m+2 ≠ 4)]
  split
  · have h60 : 60*lam^3*s < s := by linarith only [hd,h₀]
    linarith only [hb,h60]
  next hx =>
    have hz : invWeight 3 θ s ≤ 39*s := by linarith
    have hu := mul_le_mul hz h₂.le (sqrt_nonneg _) (by positivity)
    linarith only [hd,hb,mul_le_mul_of_nonneg_right hu (pow_nonneg hl.le 3)]
private def lap (m : ℕ) (q ρ s t : ℝ) :=
  chi q t ^ 2 * exp (-(m : ℝ) * s * Y ρ t)

private theorem lap_int (h : TailControl m q ρ θ) (hq : 0 < q) (hs : 0 < s) :
    IntegrableOn (lap m q ρ s) (Ioi ρ) := by
  have hc : Continuous (chi q) := (standard_density hq).transform_cont
  have hl : Continuous (lap m q ρ s) := by unfold lap Y; fun_prop
  refine Integrable.mono' (chi_square_integrable hq).integrableOn hl.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hY : 0 ≤ Y ρ t := by
    unfold Y
    exact le_min (by nlinarith [h.radius, h.cutoff, show ρ < t from ht]) (by norm_num)
  have he : exp (-(m : ℝ) * s * Y ρ t) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul, neg_mul]
    exact neg_nonpos.mpr (by positivity)
  unfold lap
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (sq_nonneg _) he

private theorem envelope_pow (h : TailControl m q ρ θ) (hs : s ∈ Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Ioi ρ) (hc : s ≤ 1 / 3 ∨ √s * t ≤ ρ) :
    F m q s t ≤ (1 - s) ^ m * lap m q ρ s t := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (h.envelope s hs t ht hc) m
  rw [← abs_pow, mul_pow, ← Real.exp_nat_mul,
    show (m : ℝ) * (-s * Y ρ t) = -(m : ℝ) * s * Y ρ t by ring] at he
  unfold lap F
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) (sq_nonneg _)

/- TeX 1108–1110. Isolate the first part even for s > 1/3. -/
theorem first_piece_bound (hm : 2 ≤ m) (h : TailControl m q ρ θ)
    (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hθ : θ ∈ Ioo (0 : ℝ) (2/5)) (hs : s ∈ Ioo (0 : ℝ) 1) :
    invWeight m θ s * (√(U m s) *
      (∫ t in Ioc ρ (ρ / √s), F m q s t) / R m q ρ 0) ≤ J m q ρ θ s := by
  have hs0 := hs.1
  have hs1 := sub_pos.mpr hs.2
  have hi : (∫ t in Ioc ρ (ρ / √s), F m q s t) ≤
      ∫ t in Ioi ρ, (1-s)^m * lap m q ρ s t := by
    have hg := (lap_int h hq.1 hs.1).const_mul ((1 - s) ^ m)
    have hin : Ioc ρ (ρ / √s) ⊆ Ioi ρ := fun _ ht => ht.1
    refine le_trans (setIntegral_mono_on (F_integrable m hq.1 s).integrableOn
      (IntegrableOn.mono_set hg hin) measurableSet_Ioc ?_) ?_
    · intro t ht
      exact envelope_pow h hs ht.1 (.inr (by
        rw [mul_comm]
        exact (le_div_iff₀ (Real.sqrt_pos.mpr hs.1)).mp ht.2))
    · apply setIntegral_mono_set hg _ (ae_of_all _ (fun _ ht => hin ht))
      filter_upwards with t
      change 0 ≤ (1-s)^m * lap m q ρ s t
      unfold lap
      positivity
  rw [integral_const_mul] at hi
  have he : laplace m q ρ s = (∫ t in Ioi ρ, lap m q ρ s t) / R m q ρ 0 := by
    rw [tail_zero m hq.1]
    rfl
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg (U m s))) (tail_pos m hq ρ).le)
    (zero_le_one.trans (invWeight_nonneg hm hθ hs))).trans_eq ?_
  rw [J, he]
  ring

/-- Normalize before splitting, with the law of √(2Q) on the whole tail. -/
theorem tail_ratio_integral (m : ℕ) (hq : 0 < q) (s ρ : ℝ) :
    R m q ρ s / R m q ρ 0 = √(U m s) *
      ((∫ t in Ioi ρ, F m q s t) / R m q ρ 0) := by
  rw [ratio m hq s ρ, tail_zero m hq]
  rfl

theorem tail_after_first_piece (hm : 2 ≤ m) (h : TailControl m q ρ θ)
    (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hθ : θ ∈ Ioo (0 : ℝ) (2/5))
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    invWeight m θ s * (R m q ρ s / R m q ρ 0) ≤ J m q ρ θ s +
      invWeight m θ s * (√(U m s) *
        (∫ t in Ioi (ρ / √s), F m q s t) / R m q ρ 0) := by
  have hr := (le_div_iff₀ (Real.sqrt_pos.mpr hs.1)).mpr
    (mul_le_of_le_one_right h.radius.le (Real.sqrt_le_one.mpr hs.2.le))
  have hf := F_integrable m hq.1 s
  have hd : Disjoint (Ioc ρ (ρ / √s)) (Ioi (ρ / √s)) :=
    disjoint_left.mpr fun _ ha hb => (not_lt.mpr ha.2) hb
  rw [tail_ratio_integral m hq.1,
    ← Ioc_union_Ioi_eq_Ioi hr,
    setIntegral_union hd measurableSet_Ioi hf.integrableOn hf.integrableOn]
  refine le_trans ?_ (add_le_add (first_piece_bound hm h hq hθ hs) le_rfl)
  exact le_of_eq (by ring)

private theorem comparison_error (hm : 2 ≤ m) (h : TailControl m q ρ θ)
    (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hθ : θ ∈ Ioo (0 : ℝ) (2/5))
    (hs : s ∈ Ioo (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi ρ))
    (hb : ∀ t ∈ Ioi ρ, F m q s t ≤ (1 - s) ^ m * lap m q ρ s t + g t) :
    invWeight m θ s * (R m q ρ s / R m q ρ 0) ≤
      J m q ρ θ s + invWeight m θ s * (√(U m s) * (∫ t in Ioi ρ, g t) / R m q ρ 0) := by
  rw [tail_ratio_integral m hq.1, ← mul_div_assoc]
  have hl := (lap_int h hq.1 hs.1).const_mul ((1 - s) ^ m)
  have hi := setIntegral_mono_on (F_integrable m hq.1 s).integrableOn
    (hl.add hg) measurableSet_Ioi hb
  have hE := invWeight_nonneg hm hθ hs
  have hR := tail_pos m hq ρ
  change (∫ t in Ioi ρ, F m q s t) ≤
    ∫ t in Ioi ρ, (1 - s) ^ m * lap m q ρ s t + g t at hi
  rw [integral_add hl hg, integral_const_mul] at hi
  have he : laplace m q ρ s = (∫ t in Ioi ρ, lap m q ρ s t) / R m q ρ 0 := by
    rw [tail_zero m hq.1]
    rfl
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg (U m s))) hR.le)
    (zero_le_one.trans hE)).trans_eq ?_
  rw [J, he]
  ring

private theorem first_error (hm : 2 ≤ m) (h : TailControl m q ρ θ)
    (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hθ : θ ∈ Ioo (0 : ℝ) (2/5))
    (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s ≤ 1 / 3) :
    invWeight m θ s * (R m q ρ s / R m q ρ 0) ≤ J m q ρ θ s := by
  have hh := comparison_error hm h hq hθ hs (g := fun _ => 0)
    (integrable_zero _ _ _) (fun t ht => by simpa using envelope_pow h hs ht (.inl hs'))
  simpa using hh

private theorem second_error (hm : 2 ≤ m) (h : TailControl m q ρ θ)
    (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hθ : θ ∈ Ioo (0 : ℝ) (2/5))
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    invWeight m θ s * (R m q ρ s / R m q ρ 0) ≤
      J m q ρ θ s + invWeight m θ s * √(U m s) * lam ^ m := by
  refine (tail_after_first_piece hm h hq hθ hs).trans (add_le_add le_rfl ?_)
  have hr := Real.sqrt_pos.mpr hs.1
  have hsub : Ioi (ρ / √s) ⊆ Ioi ρ := Ioi_subset_Ioi
    ((le_div_iff₀ hr).mpr (mul_le_of_le_one_right h.radius.le (Real.sqrt_le_one.mpr hs.2.le)))
  have hg := (chi_square_integrable hq.1).const_mul (lam ^ m)
  have hi : (∫ t in Ioi (ρ / √s), F m q s t) ≤ lam^m * R m q ρ 0 := by
    rw [tail_zero m hq.1, ← integral_const_mul]
    refine le_trans (setIntegral_mono_on (F_integrable m hq.1 s).integrableOn
      hg.integrableOn measurableSet_Ioi ?_) ?_
    · intro t ht
      change F m q s t ≤ lam ^ m * chi q t ^ 2
      unfold F
      rw [mul_comm (lam ^ m)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine (le_abs_self _).trans ?_
      rw [abs_pow]
      apply pow_le_pow_left₀ (abs_nonneg _)
      apply h.oscillation
      rw [mem_Ioi,mul_comm]
      exact (div_lt_iff₀ hr).mp ht
    · apply setIntegral_mono_set hg.integrableOn _ (ae_of_all _ (fun _ ht => hsub ht))
      filter_upwards with t
      exact mul_nonneg (pow_nonneg lam_pos.le _) (sq_nonneg _)
  have hp := tail_pos m hq ρ
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg _)) hp.le)
      (zero_le_one.trans (invWeight_nonneg hm hθ hs))) ?_
  exact le_of_eq (by field_simp)

/-! ## The two-small-coordinates case -/

private def d (s : ℝ) := (1 - s) / (1 + s)

private theorem two_geom (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : 1 / 3 < s) :
    √(U 2 s) / √(√s) ≤ (1 + d s ^ 2 / 3) * √(U 2 1) :=
  TailFactor.two_geom hs hs'

private theorem two_weight (hθ : θ ∈ Ioo (0 : ℝ) (2/5))
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    invWeight 2 θ s * d s ^ 2 ≤ 3 / 2 := by
  have hs0 := hs.1
  have hs1 := sub_pos.mpr hs.2
  have hk : k θ ≤ 1 := (k_range hθ).2.le
  have he : invWeight 2 θ s * d s ^ 2 = 1 + (4*k θ-2)*s/(1+s)^2 := by
    unfold invWeight d
    push_cast
    field_simp
    ring
  rw [he]
  field_simp
  nlinarith [sq_nonneg (1 - s), mul_le_mul_of_nonneg_right hk hs0.le]

private theorem fourth_int (hq : 0 < q) : Integrable (fun t => chi q t ^ 4) := by
  have he : F 2 q 1 = fun t => chi q t ^ 4 := by
    funext t
    rw [F, Real.sqrt_one, one_mul, ← pow_add]
  exact he ▸ F_integrable 2 hq 1

private theorem square_integrable_memLp {ν : Measure ℝ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f ν) (hi : Integrable (fun x => f x ^ 2) ν) :
    MemLp f 2 ν := by
  apply (memLp_norm_rpow_iff hf two_ne_zero ENNReal.ofNat_ne_top).mp
  rw [div_eq_mul_inv, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
    memLp_one_iff_integrable]
  simpa using hi

private theorem two_residual (hq : 0 < q) (hρ : 0 < ρ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Ioi (ρ / √s), F 2 q s t) ≤
      (∫ t in Ioi ρ, chi q t ^ 4) / √(√s) := by
  have hr := Real.sqrt_pos.mpr hs.1
  have hb := Real.sqrt_pos.mpr hr
  have hf := F_integrable 2 hq s
  have h4 := fourth_int hq
  have hg : Integrable (fun t => √s * chi q (√s * t) ^ 4) :=
    (h4.comp_smul hr.ne').const_mul _
  have hscaled : (∫ t in Ioi (ρ / √s), √s * chi q (√s * t) ^ 4) =
      ∫ t in Ioi ρ, chi q t ^ 4 := by
    rw [integral_const_mul, integral_comp_mul_left_Ioi (fun t => chi q t ^ 4) _ hr,
      mul_div_cancel₀ _ hr.ne', smul_eq_mul, mul_inv_cancel_left₀ hr.ne']
  have hsub : Ioi (ρ / √s) ⊆ Ioi ρ := Ioi_subset_Ioi
    ((le_div_iff₀ hr).mpr (mul_le_of_le_one_right hρ.le (Real.sqrt_le_one.mpr hs.2.le)))
  have hmono := setIntegral_mono_set (h4.integrableOn (s := Ioi ρ))
    (Eventually.of_forall fun t => by exact show 0 ≤ chi q t ^ 4 by positivity)
    (show Ioi (ρ / √s) ≤ᶠ[ae volume] Ioi ρ from Eventually.of_forall fun _ ht => hsub ht)

  let ν := volume.restrict (Ioi (ρ/√s))
  let f := fun t => chi q t ^ 2
  let g := fun t => chi q (√s*t) ^ 2
  have hh : Continuous (chi q) := (standard_density hq).transform_cont
  have hff : Integrable (fun t => f t ^ 2) ν := by
    simp only [f,← pow_mul]
    exact h4.integrableOn
  have hgg : Integrable (fun t => g t ^ 2) ν := by
    simp only [g,← pow_mul]
    exact (h4.comp_smul hr.ne').integrableOn
  have hf₂ : MemLp f 2 ν := (square_integrable_memLp
    (show Continuous f by unfold f;fun_prop).aestronglyMeasurable) hff
  have hg₂ : MemLp g 2 ν := (square_integrable_memLp
    (show Continuous g by unfold g;fun_prop).aestronglyMeasurable) hgg
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=ν) (f:=f) (g:=g)
    Real.HolderConjugate.two_two (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ => sq_nonneg _)
    (by norm_num;exact hf₂) (by norm_num;exact hg₂)
  have ha : (∫ t, f t ^ 2 ∂ν) ≤ ∫ t in Ioi ρ, chi q t ^ 4 := by
    simpa only [f,ν,← pow_mul,Nat.reduceMul] using hmono
  have he : (∫ t, g t ^ 2 ∂ν) = (∫ t in Ioi ρ, chi q t ^ 4) / √s := by
    rw [integral_const_mul] at hscaled
    simp only [g,ν,← pow_mul,Nat.reduceMul]
    exact (eq_div_iff hr.ne').mpr (by rw [mul_comm]; exact hscaled)
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hc
  simp only [Real.rpow_two] at hc
  rw [he] at hc
  refine hc.trans ?_
  have hn : 0 ≤ ∫ t in Ioi ρ, chi q t ^ 4 := integral_nonneg fun t => by positivity
  rw [Real.sqrt_div hn]
  refine (mul_le_mul_of_nonneg_right (sqrt_le_sqrt ha) (by positivity)).trans_eq ?_
  rw [← mul_div_assoc,Real.mul_self_sqrt hn]

private theorem two_error (h : TailControl 2 q ρ θ)
    (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hθ : θ ∈ Ioo (0 : ℝ) (2/5))
    (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : 1 / 3 < s) :
    invWeight 2 θ s * (R 2 q ρ s / R 2 q ρ 0) ≤ J 2 q ρ θ s +
      invWeight 2 θ s * ((1 + d s ^ 2 / 3) * (R 2 q ρ 1 / R 2 q ρ 0)) := by
  refine (tail_after_first_piece le_rfl h hq hθ hs).trans ?_
  have he : R 2 q ρ 1 = √(U 2 1) * ∫ t in Ioi ρ, chi q t ^ 4 := by
    unfold R
    simp only [F, Real.sqrt_one, one_mul, ← pow_add]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (zero_le_one.trans (invWeight_nonneg le_rfl hθ hs)))
  rw [← mul_div_assoc, he]
  refine div_le_div_of_nonneg_right ?_ (tail_pos 2 hq ρ).le
  refine (mul_le_mul_of_nonneg_left (two_residual hq.1 h.radius hs)
    (Real.sqrt_nonneg _)).trans ?_
  rw [← mul_div_assoc, mul_div_right_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (two_geom hs hs') (integral_nonneg fun _ => by positivity)

private theorem two_estimate (h : TailControl 2 q ρ θ)
    (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hθ : θ ∈ Ioo (0 : ℝ) (2/5))
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    invWeight 2 θ s * (R 2 q ρ s / R 2 q ρ 0) -
      (invWeight 2 θ s - 1) * (R 2 q ρ 1 / R 2 q ρ 0) ≤
      J 2 q ρ θ s + budget 4 s := by
  have hr : 0 ≤ R 2 q ρ 1 / R 2 q ρ 0 :=
    div_nonneg (endpoint_nonneg even_two q ρ) (tail_pos 2 hq ρ).le
  rw [budget, if_pos (rfl : 4 = 4)]
  by_cases hs3 : s ≤ 1 / 3
  · rw [if_pos hs3, add_zero]
    exact (sub_le_self _ (mul_nonneg (sub_nonneg.mpr (invWeight_nonneg le_rfl hθ hs))
      hr)).trans (first_error le_rfl h hq hθ hs hs3)
  · rw [if_neg hs3]
    apply le_of_lt
    have he := (le_abs_self _).trans (endpoint_bound 2 hq h.oscillation)
    rw [lam_sq, show U 2 1 = 2 by norm_num [U]] at he
    have hu : R 2 q ρ 1 / R 2 q ρ 0 < 2 / 27 := by
      have h2 : √2 < 14 / 9 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      linarith
    linarith only [hu, two_error h hq hθ hs (lt_of_not_ge hs3),
      mul_le_mul_of_nonneg_right (two_weight hθ hs) hr]

theorem tailData (hm : 2 ≤ m) (h : TailControl m q ρ θ)
    (hq : q ∈ Ioo (0 : ℝ) (1/2)) (hθ : θ ∈ Ioo (0 : ℝ) (2/5))
    (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (hr : m + 2 = 4 ∨ s ≤ 1/2) :
    TailData (m+2) s (weight m θ s) (R m q ρ) (J m q ρ θ s) := by
  refine ⟨?_, h.small s hs hr⟩
  rw [weight_inv (by omega : 0 < m) hθ hs]
  rcases eq_or_lt_of_le hm with htwo | hthree
  · subst m
    exact two_estimate h hq hθ hs
  have hs2 : s ≤ 1/2 := hr.resolve_left (by omega)
  have he := high_error hthree hθ hs hs2
  have he1 := mul_le_mul_of_nonneg_left
    ((neg_le_abs _).trans (endpoint_bound m hq h.oscillation))
    (sub_nonneg.mpr (invWeight_nonneg hm hθ hs))
  by_cases hs3 : s ≤ 1 / 3
  · rw [if_pos hs3, add_zero] at he
    linarith only [he1, he, first_error hm h hq hθ hs hs3]
  · rw [if_neg hs3] at he
    linarith only [he1, he, second_error hm h hq hθ hs]

/-- The remaining shape and Laplace estimates, without an assumed split,
endpoint identity, positivity of the tail, or interpolation step. -/
structure Shape (m : ℕ) (q ρ θ : ℝ) : Prop extends TailControl m q ρ θ where
  moment : θ ∈ Ioo (0 : ℝ) (2/5)
  positive : ∀ t ∈ Ioo (0 : ℝ) ρ, 0 < chi q t
  potential_convex : ConvexOn ℝ (Ioo 0 (ρ ^ 2)) (potential q)
  strict : StrictConvexOn ℝ (Icc (coord m θ 1) (coord m θ 0)) (major q ρ θ)

theorem Shape.chord (h : Shape m q ρ θ) (hm : 2 ≤ m) (hq : q ∈ Ioo (0 : ℝ) (1/2)) :
    ChordEstimates (m+2) (fun s => sectionVol (1/q) (arc (m+2) s))
      m θ (C m q) (P m q ρ) (R m q ρ) (major q ρ θ) (J m q ρ θ) where
  dim := by push_cast; ring
  moment := h.moment
  norm_pos := C_pos m hq
  split := split m hq h.radius
  majorant := fun _ hs => majorant m hq.1 h.radius h.moment hs h.positive h.potential_convex
  left := major_left hq.1 h.moment
  right := major_right h.moment
  convex := h.strict
  tail_pos := tail_pos m hq ρ
  tail := tailData hm h.toTailControl hq h.moment

theorem chord_estimates {n : ℕ} {p : ℝ} (hn : 4 ≤ n) (hp : 2 < p)
    (h : ∃ ρ θ, Shape (n - 2) (1/p) ρ θ) :
    ∃ m θ C P R B J, ChordEstimates n (fun s => sectionVol p (arc n s)) m θ C P R B J := by
  have hq : 1/p ∈ Ioo (0 : ℝ) (1/2) :=
    ⟨one_div_pos.mpr (by linarith), one_div_lt_one_div_of_lt two_pos hp⟩
  obtain ⟨ρ, θ, hs⟩ := h
  have hh := hs.chord (by omega) hq
  rw [Nat.sub_add_cancel (by omega : 2 ≤ n), one_div_one_div] at hh
  exact ⟨_, _, _, _, _, _, _, hh⟩

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.tail_pos
#print axioms Lp.Arc.Fourier.chord_estimates
