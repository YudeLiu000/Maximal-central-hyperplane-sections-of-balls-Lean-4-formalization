import ExponentialRadii
import LowMove

/-! Polynomial translations and the moments of untruncated signed sums. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Low
open Overlap (J)
variable {p : ℝ} {f : ℝ → ℝ}

def poly (u v w y z x : ℝ) := u + v*x + w*x^2 + y*x^3 + z*x^4
def v (p : ℝ) := m p 2 - 1
def d (p : ℝ) := m p 4 - 4*m p 3 + 6*v p + 3
/-- The raw moments of the normalized radius on the exponential space. -/
theorem R_power_int (hp : 2 < p) (k : ℕ) :
    Integrable (fun t => R p t ^ k) exponential := by
  by_contra h
  exact (m_pos hp k).ne ((integral_undef h).symm.trans (R_moment hp k))

theorem R_poly (hp : 2 < p) (u b w y z : ℝ) :
    (∫ t, poly u b w y z (R p t) ∂exponential) =
      u + b + w*m p 2 + y*m p 3 + z*m p 4 := by
  have h₁ : Integrable (R p) exponential := by simpa using R_power_int hp 1
  have h₂ : Integrable (fun t => u+b*R p t) exponential := (integrable_const (μ:=exponential) u).add (h₁.const_mul b)
  have h₃ : Integrable (fun t => u+b*R p t+w*R p t^2) exponential := h₂.add ((R_power_int hp 2).const_mul w)
  have h₄ : Integrable (fun t => u+b*R p t+w*R p t^2+y*R p t^3) exponential := h₃.add ((R_power_int hp 3).const_mul y)
  have he : (∫ t, R p t ∂exponential) = 1 := by
    simpa only [pow_one,m_one hp] using R_moment hp 1
  unfold poly
  rw [integral_add h₄ ((R_power_int hp 4).const_mul z),
    integral_add h₃ ((R_power_int hp 3).const_mul y),
    integral_add h₂ ((R_power_int hp 2).const_mul w),
    integral_add (integrable_const _) (h₁.const_mul _)]
  simp [integral_const_mul,he,R_moment hp,measureReal_def]

theorem d_moment (hp : 2 < p) :
    (∫ t, (R p t-1)^4 ∂exponential) = d p := by
  have e (r : ℝ) : (r-1)^4 = poly 1 (-4) 6 (-4) 1 r := by unfold poly;ring
  simp_rw [e]
  rw [R_poly hp,d,v]
  ring

/-- Translate about the normalized mean. Keep the fourth moment as an
expectation until it is evaluated by d_moment. -/
theorem R_centered (hp : 2 < p) (u b w y z : ℝ) :
    (∫ t, poly u b w y z (R p t-1) ∂exponential) =
      u + w*v p + y*(m p 3-3*v p-1) + z*(∫ t, (R p t-1)^4 ∂exponential) := by
  have he (r : ℝ) : poly u b w y z (r-1) = poly (u-b+w-y) (b-2*w+3*y)
      (w-3*y) y 0 r + z*(r-1)^4 := by unfold poly;ring
  have hi : Integrable (fun t => (R p t-1)^4) exponential := by
    have hh : Integrable (fun t => (1:ℝ)+(-4)*R p t) exponential :=
      (integrable_const _).add ((show Integrable (R p) exponential by
        simpa using R_power_int hp 1).const_mul _)
    have hk := ((hh.add ((R_power_int hp 2).const_mul 6)).add
      ((R_power_int hp 3).const_mul (-4))).add (R_power_int hp 4)
    exact hk.congr (Eventually.of_forall fun t => by simp only [Pi.add_apply];ring)
  have hi' : Integrable (fun t => poly (u-b+w-y) (b-2*w+3*y)
      (w-3*y) y 0 (R p t)) exponential := by
    have h₁ : Integrable (R p) exponential := by simpa using R_power_int hp 1
    exact ((((integrable_const _).add (h₁.const_mul _)).add
      ((R_power_int hp 2).const_mul _)).add ((R_power_int hp 3).const_mul _)).add
      ((R_power_int hp 4).const_mul _)
  simp_rw [he]
  rw [integral_add hi' (hi.const_mul z),integral_const_mul,R_poly hp,v]
  ring

theorem poly_int (hp : 2 < p) (u b w y z : ℝ) :
    (∫ x, poly u b w y z x ∂radii p) =
    u + b*J p + w*(m p 2*J p^2) + y*(m p 3*J p^3) + z*(m p 4*J p^4) := by
  letI := prob hp
  have h := power_int hp 1
  simp only [pow_one] at h
  have hi (a : ℝ) (k : ℕ) : Integrable (fun x => a*x^k) (radii p) :=
    (power_int hp k).const_mul a
  have hi₁ : Integrable (fun x => u+b*x) (radii p) :=
    (integrable_const _).add (h.const_mul _)
  have hi₂ : Integrable (fun x => u+b*x+w*x^2) (radii p) := hi₁.add (hi _ _)
  have hi₃ : Integrable (fun x => u+b*x+w*x^2+y*x^3) (radii p) := hi₂.add (hi _ _)
  unfold poly
  rw [integral_add hi₃ (hi _ _),integral_add hi₂ (hi _ _),integral_add hi₁ (hi _ _),
    integral_add (integrable_const _) (h.const_mul _)]
  have hb : (∫ x, b*x ∂radii p) = b*J p := by
    change (∫ x, b * (fun y : ℝ => y) x ∂radii p) = _
    exact (integral_const_mul b (fun x => x)).trans (congrArg (b * ·) (mean hp))
  rw [hb]
  simp [integral_const_mul,moment hp,measureReal_def]

theorem move_poly (hp : 2 < p) (a u b w y z : ℝ) :
    move p a (poly u b w y z) =
      poly (u + b*a*J p + w*a^2*m p 2*J p^2 + y*a^3*m p 3*J p^3 + z*a^4*m p 4*J p^4)
        (b+2*w*a*J p + 3*y*a^2*m p 2*J p^2 + 4*z*a^3*m p 3*J p^3)
        (w+3*y*a*J p+6*z*a^2*m p 2*J p^2) (y+4*z*a*J p) z := by
  ext1 x
  unfold move
  calc
    _ = ∫ r, poly (poly u b w y z x) (a*(b+2*w*x+3*y*x^2+4*z*x^3))
        (a^2*(w+3*y*x+6*z*x^2)) (a^3*(y+4*z*x)) (a^4*z) r ∂radii p := by
      apply integral_congr_ae
      filter_upwards with r
      unfold poly
      ring
    _ = _ := by rw [poly_int hp]; unfold poly; ring

theorem poly_zero (u b w y z : ℝ) : poly u b w y z 0 = u := by simp [poly]

end Lp.Low
end

/-! Appendix A, lines 1844–1848. A plus sign contributes +R and a minus
sign contributes −R. The raw operators use J times those radii. -/
noncomputable section
open Real MeasureTheory Filter
namespace Lp.Low
open Overlap (J)
variable {p : ℝ}
set_option maxHeartbeats 2400000

def evalQuartic (p n s u b w y z : ℝ) :=
    let μ := m p 3 - 3*v p - 1
    u + b*s*J p + w*(s^2+n*v p)*J p^2 +
    y*(s^3+3*s*n*v p+s*μ)*J p^3 +
    z*(s^4+6*s^2*n*v p+4*s^2*μ+n*d p+3*n*(n-1)*v p^2)*J p^4

/-- Translate about the new mean. The expected first centered power
vanishes, and the other three moments are those of one signed radius. -/
theorem move_centered (hp : 2 < p) (a S u b w y z : ℝ) :
    move p a (fun x => poly u b w y z (x-(S+a*J p))) =
      fun x =>
        poly (u+w*a^2*v p*J p^2+y*a^3*(m p 3-3*v p-1)*J p^3+z*a^4*d p*J p^4)
          (b+3*y*a^2*v p*J p^2+4*z*a^3*(m p 3-3*v p-1)*J p^3)
          (w+6*z*a^2*v p*J p^2) y z (x-S) := by
  ext1 x
  let t := x-S
  let a' := a * J p
  let P := poly (poly u b w y z t) (a'*(b+2*w*t+3*y*t^2+4*z*t^3))
      (a'^2*(w+3*y*t+6*z*t^2)) (a'^3*(y+4*z*t)) (a'^4*z)
  calc
    _ = ∫ r, P (R p r-1) ∂exponential := by
      rw [move,exponential_radii hp]
      apply integral_congr_ae
      filter_upwards with r
      have ht : x+a*r^(1/p)-(S+a*J p) = t+a'*(R p r-1) := by
        dsimp only [R,t,a']
        have hJ := Jpos hp
        field_simp
        ring
      rw [ht]
      unfold P poly
      ring
    _ = _ := by
      unfold P
      rw [R_centered hp,d_moment hp]
      dsimp only [poly,t,a']
      ring

def centeredPoly (p n s u w y z : ℝ) :=
    u + w*(n*v p)*J p^2 + y*(s*(m p 3-3*v p-1))*J p^3 +
      z*(n*d p+3*n*(n-1)*v p^2)*J p^4

/-- Independence, by iterated integration, gives the centered moments of
every signed sum. No raw moment formula for the sum is used here. -/
theorem centered_poly_law (hp : 2 < p) (i j : ℕ) (u b w y z : ℝ) :
    signed p i j (fun x => poly u b w y z (x-((i:ℝ)-j)*J p)) 0 =
      centeredPoly p ((i:ℝ)+j) ((i:ℝ)-j) u w y z := by
  induction j generalizing u b w y z with
  | zero =>
    induction i generalizing u b w y z with
    | zero => simp [signed,poly_zero,centeredPoly]
    | succ i ih =>
      have e (f : ℝ → ℝ) : signed p (i+1) 0 f = signed p i 0 (move p 1 f) := by
        simp only [signed,Function.iterate_zero_apply,Function.iterate_succ_apply]
      have he : ((↑(i+1:ℕ):ℝ)-↑(0:ℕ))*J p = ((i:ℝ)-↑(0:ℕ))*J p+1*J p := by
        push_cast; ring
      rw [e,he,move_centered hp,ih]
      push_cast
      unfold centeredPoly
      ring
  | succ j ih =>
    have e (f : ℝ → ℝ) : signed p i (j+1) f = signed p i j (move p (-1) f) := by
      simp only [signed,Function.iterate_succ_apply]
    have he : ((i:ℝ)-↑(j+1:ℕ))*J p = ((i:ℝ)-j)*J p+(-1)*J p := by
      push_cast; ring
    rw [e,he,move_centered hp,ih]
    push_cast
    unfold centeredPoly
    ring

def centralMoment (p : ℝ) (i j k : ℕ) :=
  signed p i j (fun x => (x-((i:ℝ)-j)*J p)^k) 0 / (J p)^k

theorem centered_all (hp : 2 < p) (i j : ℕ) :
    centralMoment p i j 2 = ((i:ℝ)+j)*v p ∧
    centralMoment p i j 3 = ((i:ℝ)-j)*(m p 3-3*v p-1) ∧
    centralMoment p i j 4 = ((i:ℝ)+j)*d p + 3*((i:ℝ)+j)*((i:ℝ)+j-1)*v p^2 := by
  have hp' := Jpos hp
  let s := ((i:ℝ)-j)*J p
  have h₂ : (fun x => (x-s)^2) = fun x => poly 0 0 1 0 0 (x-s) := by ext x; simp [poly]
  have h₃ : (fun x => (x-s)^3) = fun x => poly 0 0 0 1 0 (x-s) := by ext x; simp [poly]
  have h₄ : (fun x => (x-s)^4) = fun x => poly 0 0 0 0 1 (x-s) := by ext x; simp [poly]
  unfold centralMoment
  rw [h₂,h₃,h₄,centered_poly_law hp,centered_poly_law hp,centered_poly_law hp]
  unfold centeredPoly
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem centered_n (hp : 2 < p) {n j : ℕ} (hj : j ≤ n) :
    centralMoment p (n-j) j 2 = (n:ℝ)*v p ∧
    centralMoment p (n-j) j 3 = ((n:ℝ)-2*j)*(m p 3-3*v p-1) ∧
    centralMoment p (n-j) j 4 = (n:ℝ)*d p + 3*(n:ℝ)*((n:ℝ)-1)*v p^2 := by
  have h := centered_all hp (n-j) j
  rw [Nat.cast_sub hj, sub_add_cancel, show (n:ℝ)-j-j = n-2*(j:ℝ) by ring] at h
  exact h

theorem centered_linear (hp : 2 < p) (i j : ℕ) (u b w y z : ℝ) :
    signed p i j (fun x => poly u b w y z (x-((i:ℝ)-j)*J p)) 0 =
      u+w*centralMoment p i j 2*J p^2+y*centralMoment p i j 3*J p^3+
      z*centralMoment p i j 4*J p^4 := by
  have hj := Jpos hp
  let s := ((i:ℝ)-j)*J p
  have h₂ : (fun x => (x-s)^2) = fun x => poly 0 0 1 0 0 (x-s) := by ext x; simp [poly]
  have h₃ : (fun x => (x-s)^3) = fun x => poly 0 0 0 1 0 (x-s) := by ext x; simp [poly]
  have h₄ : (fun x => (x-s)^4) = fun x => poly 0 0 0 0 1 (x-s) := by ext x; simp [poly]
  unfold centralMoment
  rw [h₂,h₃,h₄,centered_poly_law hp,centered_poly_law hp,centered_poly_law hp,centered_poly_law hp]
  unfold centeredPoly
  field_simp
  ring

/-- Expand (s+Y)^k by translating the polynomial by s before applying
the centered moment formula. -/
theorem quartic_law (hp : 2 < p) (i j : ℕ) (u b w y z : ℝ) :
    signed p i j (poly u b w y z) 0 =
      evalQuartic p ((i:ℝ)+j) ((i:ℝ)-j) u b w y z := by
  let t := ((i:ℝ)-j)*J p
  have he : poly u b w y z = fun x =>
      poly (poly u b w y z t) (b+2*w*t+3*y*t^2+4*z*t^3)
        (w+3*y*t+6*z*t^2) (y+4*z*t) z (x-((i:ℝ)-j)*J p) := by
    ext x
    dsimp only [poly,t]
    ring
  obtain ⟨h₂,h₃,h₄⟩ := centered_n hp (Nat.le_add_left j i)
  simp only [Nat.add_sub_cancel,Nat.cast_add,show (i:ℝ)+j-2*j = i-j by ring] at h₂ h₃ h₄
  rw [he, centered_linear hp,h₂,h₃,h₄]
  dsimp only [evalQuartic,t,poly]
  ring

end Lp.Low
end
#print axioms Lp.Low.centered_n

noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Low
open Overlap (J)
variable {p : ℝ}
set_option maxHeartbeats 1500000 in
theorem signed_30_2 (hp : 2 < p) :
    signed p 3 0 (fun x => x^2) 0 = (9 + 3*v p) * J p^2 := by
  rw [show (fun x : ℝ => x^2) = poly 0 0 1 0 0 by ext x; simp [poly]]
  rw [quartic_law hp]
  push_cast
  unfold evalQuartic
  try unfold d
  unfold v
  ring

set_option maxHeartbeats 1500000 in
theorem signed_21_2 (hp : 2 < p) :
    signed p 2 1 (fun x => x^2) 0 = (1 + 3*v p) * J p^2 := by
  rw [show (fun x : ℝ => x^2) = poly 0 0 1 0 0 by ext x; simp [poly]]
  rw [quartic_law hp]
  push_cast
  unfold evalQuartic
  try unfold d
  unfold v
  ring

set_option maxHeartbeats 1500000 in
theorem signed_40_3 (hp : 2 < p) :
    signed p 4 0 (fun x => x^3) 0 = (64 + 48*v p + 4*(m p 3-3*v p-1)) * J p^3 := by
  rw [show (fun x : ℝ => x^3) = poly 0 0 0 1 0 by ext x; simp [poly]]
  rw [quartic_law hp]
  push_cast
  unfold evalQuartic
  try unfold d
  unfold v
  ring

set_option maxHeartbeats 1500000 in
theorem signed_31_3 (hp : 2 < p) :
    signed p 3 1 (fun x => x^3) 0 = (8 + 24*v p + 2*(m p 3-3*v p-1)) * J p^3 := by
  rw [show (fun x : ℝ => x^3) = poly 0 0 0 1 0 by ext x; simp [poly]]
  rw [quartic_law hp]
  push_cast
  unfold evalQuartic
  try unfold d
  unfold v
  ring

set_option maxHeartbeats 1500000 in
theorem signed_22_2 (hp : 2 < p) :
    signed p 2 2 (fun x => x^2) 0 = (4*v p) * J p^2 := by
  rw [show (fun x : ℝ => x^2) = poly 0 0 1 0 0 by ext x; simp [poly]]
  rw [quartic_law hp]
  push_cast
  unfold evalQuartic
  try unfold d
  unfold v
  ring

set_option maxHeartbeats 1500000 in
theorem signed_22_4 (hp : 2 < p) :
    signed p 2 2 (fun x => x^4) 0 = (4*d p + 36*(v p)^2) * J p^4 := by
  rw [show (fun x : ℝ => x^4) = poly 0 0 0 0 1 by ext x; simp [poly]]
  rw [quartic_law hp]
  push_cast
  unfold evalQuartic
  try unfold d
  unfold v
  ring

set_option maxHeartbeats 1500000 in
theorem signed_11_2 (hp : 2 < p) :
    signed p 1 1 (fun x => x^2) 0 = (2*v p) * J p^2 := by
  rw [show (fun x : ℝ => x^2) = poly 0 0 1 0 0 by ext x; simp [poly]]
  rw [quartic_law hp]
  push_cast
  unfold evalQuartic
  try unfold d
  unfold v
  ring

set_option maxHeartbeats 1500000 in
theorem signed_50_4 (hp : 2 < p) :
    signed p 5 0 (fun x => x^4) 0 = (5^4 + 30*5^2*v p + 4*5^2*(m p 3 - 3*v p - 1) + 5*d p + 60*(v p)^2) * J p^4 := by
  rw [show (fun x : ℝ => x^4) = poly 0 0 0 0 1 by ext x; simp [poly]]
  rw [quartic_law hp]
  push_cast
  unfold evalQuartic
  try unfold d
  unfold v
  ring

set_option maxHeartbeats 1500000 in
theorem signed_41_4 (hp : 2 < p) :
    signed p 4 1 (fun x => x^4) 0 = (3^4 + 30*3^2*v p + 4*3^2*(m p 3 - 3*v p - 1) + 5*d p + 60*(v p)^2) * J p^4 := by
  rw [show (fun x : ℝ => x^4) = poly 0 0 0 0 1 by ext x; simp [poly]]
  rw [quartic_law hp]
  push_cast
  unfold evalQuartic
  try unfold d
  unfold v
  ring

set_option maxHeartbeats 1500000 in
theorem signed_32_4 (hp : 2 < p) :
    signed p 3 2 (fun x => x^4) 0 = (1^4 + 30*1^2*v p + 4*1^2*(m p 3 - 3*v p - 1) + 5*d p + 60*(v p)^2) * J p^4 := by
  rw [show (fun x : ℝ => x^4) = poly 0 0 0 0 1 by ext x; simp [poly]]
  rw [quartic_law hp]
  push_cast
  unfold evalQuartic
  try unfold d
  unfold v
  ring

end Lp.Low
end
