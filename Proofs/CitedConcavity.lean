import CitedStatements

/-! Original copy, lines 276–278. A separate proof of the cited concavity
assertion, with no external assumptions. Group Euler's products for Γ(5q+1),
Γ(q+1) and Γ(3q+1) into blocks of sizes 5, 1 and 3 respectively. -/

noncomputable section
open Set Real Filter Topology
namespace Lp.Cited
open Arc.Fourier Moments.Euler

namespace MomentBlocks
variable {x y q a b : ℝ}

def block (x : ℝ) :=
  2*log (x+1/3) + 2*log (x+2/3) -
  log (x+1/5) - log (x+2/5) - log (x+3/5) - log (x+4/5)

def slope (x : ℝ) :=
  2*(1/(x+1/3)) + 2*(1/(x+2/3)) -
  1/(x+1/5) - 1/(x+2/5) - 1/(x+3/5) - 1/(x+4/5)

def curvature (x : ℝ) :=
  2*(-1/(x+1/3)^2) + 2*(-1/(x+2/3)^2) -
  (-1/(x+1/5)^2) - (-1/(x+2/5)^2) - (-1/(x+3/5)^2) - (-1/(x+4/5)^2)

theorem block_deriv (hx : -(1:ℝ)/5 < x) :
    HasDerivAt block (slope x) x := by
  have h (s : ℝ) (hs : 0 < x+s) : HasDerivAt (fun t => log (t+s)) (1/(x+s)) x :=
    ((hasDerivAt_id' x).add_const s).log hs.ne'
  exact ((((((h (1/3) (by linarith)).const_mul 2).add
    ((h (2/3) (by linarith)).const_mul 2)).sub (h (1/5) (by linarith))).sub
    (h (2/5) (by linarith))).sub (h (3/5) (by linarith))).sub (h (4/5) (by linarith))

theorem block_second (hx : 0 ≤ x) :
    HasDerivAt (deriv block) (curvature x) x := by
  have h (s : ℝ) (hs : 0 < x+s) : HasDerivAt (fun t => 1/(t+s)) (-1/(x+s)^2) x := by
    simpa using (hasDerivAt_const x (1:ℝ)).fun_div ((hasDerivAt_id' x).add_const s) hs.ne'
  have hd : HasDerivAt slope (curvature x) x :=
    ((((((h (1/3) (by linarith)).const_mul 2).add
      ((h (2/3) (by linarith)).const_mul 2)).sub (h (1/5) (by linarith))).sub
      (h (2/5) (by linarith))).sub (h (3/5) (by linarith))).sub (h (4/5) (by linarith))
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show -(1:ℝ)/5 < x by linarith)] with t ht
  exact (block_deriv ht).deriv

/-- Supporting line of s ↦ (x+s)⁻² at s = m. -/
theorem tangent (hx : 0 ≤ x) {m s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    1/(x+m)^2 + 2*(m-s)*(1/(x+m)^3) ≤ 1/(x+s)^2 := by
  have hp : 0 ≤ ((x+m)-(x+s))^2*((x+m)+2*(x+s)) := by positivity
  field_simp
  nlinarith only [hp]

/-- The three supporting lines have weights (1, 2/3, 1/3) on the
left and the reverse weights on the right. Each first-order term cancels. -/
theorem block_convex : ConvexOn ℝ (Ici 0) block := by
  refine convexOn_of_deriv2_nonneg' (convex_Ici _) (fun x hx =>
    (block_deriv (show -(1:ℝ)/5 < x by linarith [mem_Ici.mp hx])).differentiableAt.differentiableWithinAt)
    (fun _ hx => (block_second hx).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  change 0 ≤ deriv (deriv block) x
  rw [(block_second hx).deriv,curvature]
  simp only [neg_div]
  linarith only [
    tangent hx (by norm_num : (0:ℝ)<1/3) (by norm_num : (0:ℝ)<1/5),
    tangent hx (by norm_num : (0:ℝ)<1/3) (by norm_num : (0:ℝ)<2/5),
    tangent hx (by norm_num : (0:ℝ)<1/3) (by norm_num : (0:ℝ)<3/5),
    tangent hx (by norm_num : (0:ℝ)<2/3) (by norm_num : (0:ℝ)<2/5),
    tangent hx (by norm_num : (0:ℝ)<2/3) (by norm_num : (0:ℝ)<3/5),
    tangent hx (by norm_num : (0:ℝ)<2/3) (by norm_num : (0:ℝ)<4/5)]

def segment (m k : ℕ) (q : ℝ) :=
  ∑ i ∈ Finset.range (m*k), log (piece ((m:ℝ)*q) i)

def grouped (k : ℕ) (q : ℝ) := 2 * segment 3 k q - segment 5 k q - segment 1 k q

theorem segment_step (hq : 0 ≤ q) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    segment m (k+1) q = segment m k q +
    ∑ i ∈ Finset.range m, (log (q+k+((i:ℝ)+1)/m) - log ((k:ℝ)+((i:ℝ)+1)/m)) := by
  unfold segment
  rw [Nat.mul_succ,Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hm' : 0 < (m:ℝ) := by positivity
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  unfold piece
  push_cast
  field_simp
  ring

theorem grouped_step (hq : 0 ≤ q) (k : ℕ) :
    grouped (k+1) q = grouped k q + block (q+k) - block k := by
  rw [grouped,grouped,segment_step hq (by decide : 0 < 3) k,
    segment_step hq (by decide : 0 < 5) k,segment_step hq (by decide : 0 < 1) k]
  norm_num [Finset.sum_range_succ,block]
  ring

theorem grouped_convex (k : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    grouped k (a*x+b*y) ≤ a*grouped k x + b*grouped k y := by
  induction k with
  | zero => simp [grouped,segment]
  | succ k ih =>
    rw [grouped_step (by positivity : 0 ≤ a*x+b*y),grouped_step hx,grouped_step hy]
    have h := block_convex.2 (x := x+k) (y := y+k)
      (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity)) ha hb hab
    simp only [smul_eq_mul] at h
    rw [show a*(x+k)+b*(y+k) = a*x+b*y+k by
      linear_combination (k:ℝ) * hab] at h
    linarith only [ih,h,congrArg (fun t => t*block k) hab]

def index (m k : ℕ) := m*(k+1)-1
def term (m k : ℕ) (q : ℝ) := log (seq ((m:ℝ)*q) (index m k))
def approx (k : ℕ) (q : ℝ) := term 5 k q + term 1 k q - 2*term 3 k q

theorem term_eq (hq : 0 ≤ q) {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : 0 < k) :
    term m k q = (m:ℝ)*q*log (index m k) - segment m (k+1) q := by
  have hle : k+1 ≤ m*(k+1) := by simpa using Nat.mul_le_mul_right (k+1) hm
  have hp : 0 < index m k := by unfold index; omega
  have hi : index m k + 1 = m*(k+1) := by unfold index; omega
  have h := piece_pos (show 0 ≤ (m:ℝ)*q by positivity)
  rw [term,Moments.Euler.seq,segment,hi,Real.log_div (by positivity) (Finset.prod_pos fun i _ => h i).ne',
    Real.log_rpow (by positivity),Real.log_prod _ _ (fun i _ => (h i).ne')]

theorem approx_eq (hq : 0 ≤ q) {k : ℕ} (hk : 0 < k) :
    approx k q =
      q*(5*log (index 5 k) + log (index 1 k) - 6*log (index 3 k)) + grouped (k+1) q := by
  rw [approx,term_eq hq (by decide : 0 < 5) hk,term_eq hq (by decide : 0 < 1) hk,
    term_eq hq (by decide : 0 < 3) hk,grouped]
  push_cast
  ring

theorem approx_convex (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    ∀ᶠ k : ℕ in atTop, approx k (a*x+b*y) ≤ a*approx k x + b*approx k y := by
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [approx_eq (by positivity : 0 ≤ a*x+b*y) hk,approx_eq hx hk,approx_eq hy hk]
  linarith only [grouped_convex (k+1) hx hy ha hb hab]

theorem term_limit (hq : 0 ≤ q) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun k => term m k q) atTop (𝓝 (log (Gamma ((m:ℝ)*q+1)))) := by
  have hi : Tendsto (index m) atTop atTop := by
    refine tendsto_atTop_mono (fun k => show k ≤ index m k from ?_) tendsto_id
    have hle : k+1 ≤ m*(k+1) := by simpa using Nat.mul_le_mul_right (k+1) hm
    unfold index
    omega
  have hg := gamma_limit (show 0 ≤ (m:ℝ)*q by positivity)
  have hp := Gamma_pos_of_pos (show 0 < (m:ℝ)*q+1 by positivity)
  exact (Real.continuousAt_log hp.ne').tendsto.comp (hg.comp hi)

theorem approx_limit (hq : 0 ≤ q) :
    Tendsto (fun k => approx k q) atTop (𝓝 (log (momentRatio q))) := by
  have h₁ := Gamma_pos_of_pos (show 0 < q+1 by positivity)
  have h₃ := Gamma_pos_of_pos (show 0 < 3*q+1 by positivity)
  have h₅ := Gamma_pos_of_pos (show 0 < 5*q+1 by positivity)
  have h := ((term_limit hq (by decide : 0 < 5)).add (term_limit hq (by decide : 0 < 1))).sub
    ((term_limit hq (by decide : 0 < 3)).const_mul (2:ℝ))
  rw [momentRatio,Real.log_div (by positivity) (by positivity),Real.log_mul h₅.ne' h₁.ne',Real.log_pow]
  simp only [Nat.cast_ofNat,Nat.cast_one,one_mul] at h ⊢
  exact h

theorem ratio_pos (hq : 0 ≤ q) : 0 < momentRatio q :=
  div_pos (mul_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos (by positivity)))
    (sq_pos_of_pos (Gamma_pos_of_pos (by positivity)))

theorem ratio_convex : ConvexOn ℝ (Ici 0) momentRatio := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hz : 0 ≤ a*x+b*y := by positivity
  have hl := le_of_tendsto_of_tendsto (approx_limit hz)
    (((approx_limit hx).const_mul a).add ((approx_limit hy).const_mul b))
    (approx_convex hx hy ha hb hab)
  have he := convexOn_exp.2 (mem_univ (log (momentRatio x)))
    (mem_univ (log (momentRatio y))) ha hb hab
  simp only [smul_eq_mul,exp_log (ratio_pos hx),exp_log (ratio_pos hy)] at he
  have h := (exp_le_exp.mpr hl).trans he
  rw [exp_log (ratio_pos hz)] at h
  exact h

end MomentBlocks

/-- The cited concavity on the entire closed interval, including q = 0. -/
theorem brazitikos_eskenazis_concavity : BrazitikosEskenazisConcavity := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have h := MomentBlocks.ratio_convex.2 (mem_Ici.mpr hx.1) (mem_Ici.mpr hy.1) ha hb hab
  simp only [theta,smul_eq_mul] at h ⊢
  linarith only [h,hab]

end Lp.Cited
end

#print axioms Lp.Cited.brazitikos_eskenazis_concavity

