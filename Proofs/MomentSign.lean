import Secant

/-! Derivative test for W_n using the two moments of the differentiated density. -/
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Lp.Diagonal

structure MomentData (D P Z : ℝ → ℝ) (A B : ℝ) : Prop where
  constant : 0 < B
  origin : Z 0 = 0
  continuous : ContinuousOn Z (Ici 0)
  increasing : StrictMonoOn Z (Ici 0)
  unbounded : Tendsto Z atTop atTop
  density : Continuous D
  score_eq : ∀ x : ℝ, ∃ w : ℝ, 0 < w ∧ D x = w * score A B (Z (x^2))
  convex : StrictConvexOn ℝ (Ici (0:ℝ)) P
  test : ContinuousOn P (Ici 0)
  mass : Integrable D
  variance : Integrable (fun x => x^2 * D x)
  paired : Integrable (fun x => P (x^2) * D x)
  zero_mass : (∫ x, D x) = 0
  zero_variance : (∫ x, x^2 * D x) = 0

variable {D P Z : ℝ → ℝ} {A B : ℝ}

theorem MomentData.positive (h : MomentData D P Z A B) : 0 < ∫ x, P (x^2) * D x := by
  obtain ⟨a,b,ha,hab,h₁,h₂⟩ := score_zeros h.constant h.origin h.continuous h.unbounded
    h.density h.mass h.zero_mass h.score_eq
  obtain ⟨u,v,h₃,h₄,hc⟩ := chord h.convex hab
  let Q := fun y => P y - u*y - v
  let F := fun x => Q (x^2) * D x
  have hz {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Z x :=
    h.origin.ge.trans (h.increasing.monotoneOn (mem_Ici.mpr le_rfl) hx hx)
  have hzm {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : Z x < Z y :=
    h.increasing hx (hx.trans hxy.le) hxy
  have hsign (x : ℝ) : 0 ≤ F x := by
    obtain ⟨w,hw,he⟩ := h.score_eq x
    have hx := sq_nonneg x
    have hQ := convex_sign hc ha.le hab h₃ h₄ hx
    have hS := convex_sign (score_convex A B) (hz ha.le) (hzm ha.le hab) h₁ h₂ (hz hx)
    unfold F
    rw [he]
    rcases lt_trichotomy (x^2) a with hl|hl|hl
    · exact mul_nonneg (hQ.1 hl).le (mul_pos hw (hS.1 (hzm hx hl))).le
    · rw [hl,h₁,mul_zero,mul_zero]
    rcases lt_trichotomy (x^2) b with hr|hr|hr
    · exact mul_nonneg_of_nonpos_of_nonpos (hQ.2.1 hl hr).le
        (mul_neg_of_pos_of_neg hw (hS.2.1 (hzm ha.le hl) (hzm hx hr))).le
    · rw [hr,h₂,mul_zero,mul_zero]
    exact mul_nonneg (hQ.2.2 hr).le (mul_pos hw (hS.2.2 (hzm (ha.trans hab).le hr))).le
  have hpos : 0 < F 0 := by
    obtain ⟨w,hw,he⟩ := h.score_eq 0
    have h₀ := (convex_sign hc ha.le hab h₃ h₄ (le_refl 0)).1 ha
    unfold F
    rw [he,zero_pow (by decide : 2 ≠ 0),h.origin]
    exact mul_pos h₀ (mul_pos hw (by simpa [score] using h.constant))
  have hcp : Continuous (fun x : ℝ => P (x^2)) :=
    h.test.comp_continuous (by fun_prop : Continuous (fun x : ℝ => x^2)) (fun x => sq_nonneg x)
  have hcf : Continuous F := by
    exact ((hcp.sub (continuous_const.mul (continuous_id.pow 2))).sub continuous_const).mul h.density
  have heq : F = fun x => P (x^2)*D x - u*(x^2*D x) - v*D x := by
    funext x
    unfold F Q
    ring
  have im : Integrable (fun x => P (x^2)*D x - u*(x^2*D x)) :=
    h.paired.sub (h.variance.const_mul u)
  have hi : Integrable F := by rw [heq]; exact im.sub (h.mass.const_mul v)
  have hh := integral_pos_of_integrable_nonneg_nonzero hcf hi hsign hpos.ne'
  rw [heq, integral_sub im (h.mass.const_mul v), integral_sub h.paired (h.variance.const_mul u),
    integral_const_mul,integral_const_mul,h.zero_mass,h.zero_variance] at hh
  simpa using hh

end Lp.Diagonal
end
