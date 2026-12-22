import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
### The three-dimensional model in symmetric coordinates

Put y₁=x+tz/2, y₂=−x+tz/2 and y₃=−z. The exponent is even in
each of x,z. Its first t derivative vanishes pointwise at t=0.
-/
open Real Set MeasureTheory Filter Topology
noncomputable section
namespace Lp.Curv

def D (p x : ℝ) := p*x*|x|^(p-2)
def DD (p x : ℝ) := p*(p-1)*|x|^(p-2)

private theorem sq_rpow (x r : ℝ) : (x^2) ^ r = |x| ^ (2*r) := by
  rw [Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]

theorem pow_deriv {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (fun y => |y| ^ p) (D p x) x := by
  have h := ((hasDerivAt_id' x).fun_pow 2).rpow_const
    (p := p/2) (Or.inr (by linarith))
  simp only [sq_rpow, show 2*(p/2) = p by ring, show 2*(p/2-1) = p-2 by ring] at h
  convert h using 1
  unfold D
  rw [Nat.cast_ofNat, show (2:ℕ)-1 = 1 by decide, pow_one]
  ring

theorem D_deriv {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (D p) (DD p x) x := by
  have hc : Continuous (fun y : ℝ => |y|^(p-2)) :=
    continuous_id.abs.rpow_const (fun _ => Or.inr (by linarith))
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) ?_
    ((continuous_const.mul continuous_id).mul hc).continuousAt
    (continuous_const.mul hc).continuousAt x
  intro y hy
  have h := ((hasDerivAt_id' y).const_mul p).mul
    (((hasDerivAt_id' y).fun_pow 2).rpow_const
      (p := p/2 - 1) (Or.inl (pow_ne_zero _ hy)))
  simp only [sq_rpow, show 2*(p/2-1) = p-2 by ring,
    show 2*(p/2-1-1) = p-4 by ring] at h
  have he : y^2 * |y|^(p-4) = |y|^(p-2) := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hy)]
    ring_nf
  convert h using 1
  rw [Nat.cast_ofNat, show (2:ℕ)-1 = 1 by decide, pow_one]
  linarith only [congrArg (fun a : ℝ => p*(p-2)*a) he]

def B (p t : ℝ) (a : ℝ × ℝ) :=
  |a.1 + t * (a.2/2)| ^ p + |a.1 - t * (a.2/2)| ^ p
def B₁ (p t : ℝ) (a : ℝ × ℝ) :=
  (D p (a.1 + t * (a.2/2)) - D p (a.1 - t * (a.2/2))) * (a.2/2)
def B₂ (p t : ℝ) (a : ℝ × ℝ) :=
  (DD p (a.1 + t * (a.2/2)) + DD p (a.1 - t * (a.2/2))) * (a.2/2)^2
def K (p t : ℝ) (a : ℝ × ℝ) := Real.exp (-B p t a) * Real.exp (-(a.2 ^ p))
def K₁ (p t : ℝ) (a : ℝ × ℝ) := -B₁ p t a * K p t a
def K₂ (p t : ℝ) (a : ℝ × ℝ) := ((B₁ p t a)^2 - B₂ p t a) * K p t a

theorem B_deriv {p : ℝ} (hp : 2 < p) (t : ℝ) (a : ℝ × ℝ) :
    HasDerivAt (fun r => B p r a) (B₁ p t a) t := by
  have h := (hasDerivAt_id' t).mul_const (a.2/2)
  have h₁ := (pow_deriv hp (a.1+t*(a.2/2))).comp t (h.const_add a.1)
  have h₂ := (pow_deriv hp (a.1-t*(a.2/2))).comp t (h.const_sub a.1)
  convert h₁.add h₂ using 1
  unfold B₁
  ring

theorem B₁_deriv {p : ℝ} (hp : 2 < p) (t : ℝ) (a : ℝ × ℝ) :
    HasDerivAt (fun r => B₁ p r a) (B₂ p t a) t := by
  have h := (hasDerivAt_id' t).mul_const (a.2/2)
  have h₁ := (D_deriv hp (a.1+t*(a.2/2))).comp t (h.const_add a.1)
  have h₂ := (D_deriv hp (a.1-t*(a.2/2))).comp t (h.const_sub a.1)
  convert (h₁.sub h₂).mul_const (a.2/2) using 1
  unfold B₂
  ring

theorem K_deriv {p : ℝ} (hp : 2 < p) (t : ℝ) (a : ℝ × ℝ) :
    HasDerivAt (fun r => K p r a) (K₁ p t a) t := by
  convert (B_deriv hp t a).neg.exp.mul_const (Real.exp (-(a.2^p))) using 1
  simp only [Pi.neg_apply, K₁, K]
  ring

theorem K₁_deriv {p : ℝ} (hp : 2 < p) (t : ℝ) (a : ℝ × ℝ) :
    HasDerivAt (fun r => K₁ p r a) (K₂ p t a) t := by
  convert (B₁_deriv hp t a).neg.mul (K_deriv hp t a) using 1
  simp only [Pi.neg_apply, K₂, K₁]
  ring

end Lp.Curv
end

/-! ### Uniform domination of both differentiated kernels -/
open Real Set MeasureTheory Filter Topology
noncomputable section
namespace Lp.Curv

/-- Ioi 0 is the only domain used for these weights. -/
def wt (p b r x : ℝ) := x^r * Real.exp (-b * x^p)
def dom (p c r : ℝ) (a : ℝ × ℝ) := c * (wt p (1/2) 0 a.1 * wt p 1 r a.2)

private theorem rpow_le {x p r b : ℝ} (hr : 0 ≤ r) (hrp : r ≤ p) (hb : |x|^p ≤ b) :
    |x|^r ≤ 4 * Real.exp (b/4) := by
  have hb₀ : 0 ≤ b := (Real.rpow_nonneg (abs_nonneg _) _).trans hb
  have h := Real.add_one_le_exp (b/4)
  rcases le_total |x| 1 with hx | hx
  · linarith only [h, hb₀, Real.rpow_le_one (abs_nonneg _) hx hr]
  · linarith only [h, (Real.rpow_le_rpow_of_exponent_le hx hrp).trans hb]

private theorem D_le {x p b : ℝ} (hp : 2 < p) (hb : |x|^p ≤ b) :
    |D p x| ≤ p * (4 * Real.exp (b/4)) := by
  have hp₀ : 0 < p := by linarith
  rw [D, abs_mul, abs_mul, abs_of_pos hp₀, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    mul_assoc, mul_comm |x|, ← Real.rpow_add_one' (abs_nonneg _) (by linarith : p-2+1 ≠ 0)]
  exact mul_le_mul_of_nonneg_left (rpow_le (by linarith) (by linarith) hb) hp₀.le

private theorem DD_le {x p b : ℝ} (hp : 2 < p) (hb : |x|^p ≤ b) :
    |DD p x| ≤ p^2 * (4 * Real.exp (b/4)) := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p-1 := by linarith
  rw [DD, abs_of_nonneg (by positivity : 0 ≤ p*(p-1)*|x|^(p-2))]
  exact mul_le_mul (by nlinarith) (rpow_le (by linarith) (by linarith) hb)
    (by positivity) (sq_nonneg _)

private theorem B_left (p t : ℝ) (a : ℝ × ℝ) :
    |a.1+t*(a.2/2)|^p ≤ B p t a := le_add_of_nonneg_right (by positivity)
private theorem B_right (p t : ℝ) (a : ℝ × ℝ) :
    |a.1-t*(a.2/2)|^p ≤ B p t a := le_add_of_nonneg_left (by positivity)

theorem B_lower {p : ℝ} (hp : 2 < p) (t : ℝ) (a : ℝ × ℝ) (hx : 0 ≤ a.1) :
    a.1^p ≤ B p t a := by
  rcases le_total 0 (t*(a.2/2)) with h|h
  · exact (Real.rpow_le_rpow hx ((le_add_of_nonneg_right h).trans (le_abs_self _))
      (by linarith : 0 ≤ p)).trans (B_left p t a)
  · exact (Real.rpow_le_rpow hx ((show a.1 ≤ a.1-t*(a.2/2) by linarith).trans (le_abs_self _))
      (by linarith : 0 ≤ p)).trans (B_right p t a)

private theorem B₁_bound {p : ℝ} (hp : 2 < p) (t : ℝ) (a : ℝ × ℝ) (hz : 0 ≤ a.2) :
    |B₁ p t a| ≤ 4*p*a.2 * Real.exp (B p t a / 4) := by
  rw [B₁, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a.2/2)]
  have h := (abs_sub _ _).trans
    (add_le_add (D_le hp (B_left p t a)) (D_le hp (B_right p t a)))
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ a.2/2)).trans_eq (by ring)

private theorem B₂_bound {p : ℝ} (hp : 2 < p) (t : ℝ) (a : ℝ × ℝ) (_hz : 0 ≤ a.2) :
    |B₂ p t a| ≤ 2*p^2*a.2^2 * Real.exp (B p t a / 4) := by
  rw [B₂, abs_mul, abs_of_nonneg (sq_nonneg (a.2/2))]
  have h := (abs_add_le _ _).trans
    (add_le_add (DD_le hp (B_left p t a)) (DD_le hp (B_right p t a)))
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg (a.2/2))).trans_eq (by ring)

private theorem damp {p : ℝ} (hp : 2 < p) (t : ℝ) (a : ℝ × ℝ) (hx : 0 ≤ a.1)
    {c u : ℝ} (hc : 0 ≤ c) (h : |u| ≤ c * Real.exp (B p t a/2)) :
    ‖u * K p t a‖ ≤ c * (Real.exp (-(1/2)*a.1^p) * Real.exp (-(a.2^p))) := by
  rw [Real.norm_eq_abs, abs_mul, K, abs_of_pos (by positivity : 0 < Real.exp (-B p t a) *
    Real.exp (-(a.2^p)))]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [mul_assoc c, ← mul_assoc (Real.exp _), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith [B_lower hp t a hx])) (by positivity)) hc

theorem K_bound {p : ℝ} (hp : 2 < p) (t : ℝ) (a : ℝ × ℝ) (hx : 0 ≤ a.1) :
    ‖K p t a‖ ≤ dom p 1 0 a := by
  have h := B_lower hp t a hx
  simp only [dom, wt, Real.rpow_zero, one_mul, neg_mul, K, Real.norm_eq_abs, abs_of_pos
    (show 0 < Real.exp (-B p t a)*Real.exp (-(a.2^p)) from by positivity)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg hx p])) (by positivity)

theorem K₁_bound {p : ℝ} (hp : 2 < p) (t : ℝ) (a : ℝ × ℝ)
    (hx : 0 ≤ a.1) (hz : 0 ≤ a.2) : ‖K₁ p t a‖ ≤ dom p (4*p) 1 a := by
  have hp₀ : 0 < p := by linarith
  have hm := Real.exp_le_exp.mpr (show B p t a / 4 ≤ B p t a / 2 by
    linarith [(Real.rpow_nonneg hx p).trans (B_lower hp t a hx)])
  have h : |-B₁ p t a| ≤ 4*p*a.2 * Real.exp (B p t a/2) := by
    rw [abs_neg]
    exact (B₁_bound hp t a hz).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  refine (damp hp t a hx (by positivity) h).trans_eq ?_
  simp only [dom, wt, Real.rpow_zero, Real.rpow_one, neg_mul, one_mul]
  ring

theorem K₂_bound {p : ℝ} (hp : 2 < p) (t : ℝ) (a : ℝ × ℝ)
    (hx : 0 ≤ a.1) (hz : 0 ≤ a.2) : ‖K₂ p t a‖ ≤ dom p (18*p^2) 2 a := by
  have hp₀ : 0 < p := by linarith
  have hm := Real.exp_le_exp.mpr (show B p t a / 4 ≤ B p t a / 2 by
    linarith [(Real.rpow_nonneg hx p).trans (B_lower hp t a hx)])
  have hs := pow_le_pow_left₀ (abs_nonneg _) (B₁_bound hp t a hz) 2
  rw [sq_abs, mul_pow, show (Real.exp (B p t a/4))^2 = Real.exp (B p t a/2) by
    rw [sq, ← Real.exp_add]; congr 1; ring] at hs
  have hl := (B₂_bound hp t a hz).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))
  have h : |(B₁ p t a)^2 - B₂ p t a| ≤ 18*p^2*a.2^2 * Real.exp (B p t a/2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith only [hs, hl]
  refine (damp hp t a hx (by positivity) h).trans_eq ?_
  simp only [dom, wt, Real.rpow_zero, Real.rpow_two, neg_mul, one_mul]
  ring

end Lp.Curv
end
