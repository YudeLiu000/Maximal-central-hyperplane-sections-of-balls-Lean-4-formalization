import LowScale
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The near-five triangle. Elementary bounds for the exponential
give a comparison valid even at the nonintegral left endpoint. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Low
variable {p r x y : ℝ}

theorem exp_quad {t : ℝ} (ht : 0 ≤ t) : exp (-t) ≤ 1 - t + t^2/2 := by
  let F := fun u : ℝ => 1 - u + u^2/2 - exp (-u)
  have hd (u : ℝ) : HasDerivAt F (-1+u+exp (-u)) u := by
    convert ((((hasDerivAt_id' u).const_sub 1).add
      (((hasDerivAt_id' u).pow 2).div_const 2)).sub ((hasDerivAt_id' u).neg.exp)) using 1
    simp only [Pi.neg_apply]
    ring
  have hm : Monotone F := monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt)
    (fun u => by rw [(hd u).deriv]; linarith [Real.add_one_le_exp (-u)])
  have he : F 0 = 0 := by simp [F]
  exact sub_nonneg.mp (he ▸ hm ht : 0 ≤ F t)

theorem near_five (hp : p ∈ Icc (4997/1000:ℝ) 5) (hx : 0 ≤ x) :
    x^p ≤ x^5 + (3/1000)*x^4 := by
  have hp₀ : 0 < p-4 := by linarith [hp.1]
  have he := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ x^(p-4)-1 by linarith [Real.rpow_nonneg hx (p-4)])
    (show 1 ≤ 1/(p-4) from (le_div_iff₀ hp₀).mpr (by linarith [hp.2]))
  rw [show 1+(x^(p-4)-1) = x^(p-4) by ring,← Real.rpow_mul hx,mul_one_div_cancel hp₀.ne',
    Real.rpow_one] at he
  have hh : x^(p-4) ≤ x + 3/1000 := by
    field_simp at he
    nlinarith [hp.1,hp.2]
  have h : x^p = x^(p-4)*x^4 := by
    rw [← Real.rpow_natCast,← Real.rpow_add_of_nonneg hx hp₀.le (by positivity)]
    congr 1
    norm_num
  rw [h]
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ x^4)).trans_eq (by ring)

def mon (i j : ℕ) (z : ℝ × ℝ) := z.1^i*z.2^j*cut 2 (1-z.1-z.2)
def lowPoly (t : ℝ) (z : ℝ × ℝ) := mon 4 4 z - t * (mon 9 4 z + mon 4 9 z +
  (3/1000)*(mon 8 4 z + mon 4 8 z))
def highPoly (t : ℝ) (z : ℝ × ℝ) := mon 4 4 z - t * (mon 9 4 z + mon 4 9 z) +
  t^2/2 * (mon 14 4 z + 2*mon 9 9 z + mon 4 14 z)

theorem tri_eq (p r x y : ℝ) :
    tri p r 1 2 (x,y) =
      x^(p-1)*y^(p-1)*exp (-(r^p*(x^p+y^p)))*cut 2 (1-x-y) := by
  unfold tri kernel
  rw [mul_add (r^p),neg_add,Real.exp_add]
  ring

theorem low_mono (hp : p ∈ Icc (4997/1000:ℝ) 5) (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    lowPoly (r^p) (x,y) ≤ tri p r 1 2 (x,y) := by
  rw [tri_eq]
  by_cases hs : x+y < 1
  · have hp' : 0 ≤ p-1 := by linarith [hp.1]
    have hx' : x^4 ≤ x^(p-1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' hx (by linarith) hp' (by push_cast; linarith [hp.2])
    have hy' : y^4 ≤ y^(p-1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' hy (by linarith) hp' (by push_cast; linarith [hp.2])
    have hh : 1 - r^p*(x^5+y^5+3/1000*(x^4+y^4)) ≤ exp (-(r^p*(x^p+y^p))) := by
      apply le_trans _ (Real.add_one_le_exp _)
      have h := mul_le_mul_of_nonneg_left (add_le_add (near_five hp hx) (near_five hp hy))
        (Real.rpow_nonneg hr.le p)
      linarith
    calc
      _ = x^4*y^4*(1 - r^p*(x^5+y^5+3/1000*(x^4+y^4)))*cut 2 (1-x-y) := by
        unfold lowPoly mon; dsimp only; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by unfold cut; positivity)
        exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul hx' hy' (by positivity) (by positivity))
            (Real.exp_pos _).le)
  have he : cut 2 (1-x-y) = 0 := by rw [cut,max_eq_right (by linarith)]; norm_num
  simp [lowPoly,mon,he]

theorem high_mono (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    tri 5 r 1 2 (x,y) ≤ highPoly (r^(5:ℝ)) (x,y) := by
  rw [tri_eq]
  norm_num [show (5:ℝ)-1 = 4 by norm_num,Real.rpow_ofNat]
  calc
    _ ≤ x^4*y^4*(1 - r^5*(x^5+y^5) + (r^5*(x^5+y^5))^2/2)*cut 2 (1-x-y) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (exp_quad (by positivity)) (by positivity))
        (by unfold cut; positivity)
    _ = _ := by unfold highPoly mon; dsimp only; ring

theorem mon_int (i j : ℕ) : Integrable (mon i j) (plane 1) :=
  plane_int (by unfold mon cut; fun_prop) _

theorem mon_val (i j : ℕ) : (∫ z, mon i j z ∂plane 1) = triCoeff i j 2 := by
  rw [plane,integral_prod _ (mon_int i j)]
  change (∫ x, ∫ y, x^i*y^j*cut 2 (1-x-y) ∂slab 1 ∂slab 1) = _
  rw [tri_beta le_rfl _ _ _ (by decide),cut,max_eq_left one_pos.le,one_pow,mul_one]

structure Val {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (y : ℝ) : Prop where
  int : Integrable f μ
  eq : (∫ x, f x ∂μ) = y

namespace Val
variable {α : Type} [MeasurableSpace α] {μ : Measure α}
variable {f g : α → ℝ} {a b : ℝ}

theorem add (hf : Val μ f a) (hg : Val μ g b) :
    Val μ (fun x => f x + g x) (a+b) :=
  ⟨hf.int.add hg.int,by rw [integral_add hf.int hg.int,hf.eq,hg.eq]⟩

theorem sub (hf : Val μ f a) (hg : Val μ g b) :
    Val μ (fun x => f x - g x) (a-b) :=
  ⟨hf.int.sub hg.int,by rw [integral_sub hf.int hg.int,hf.eq,hg.eq]⟩

theorem scale (hf : Val μ f a) (c : ℝ) :
    Val μ (fun x => c * f x) (c*a) :=
  ⟨hf.int.const_mul _,by rw [integral_const_mul,hf.eq]⟩

end Val

theorem mon_value (i j : ℕ) : Val (plane 1) (mon i j) (triCoeff i j 2) :=
  ⟨mon_int i j,mon_val i j⟩

def A := triCoeff 4 4 2
def B := triCoeff 9 4 2 + triCoeff 4 9 2
def C := (3/1000) * (triCoeff 8 4 2 + triCoeff 4 8 2)
def H := triCoeff 14 4 2 + 2*triCoeff 9 9 2 + triCoeff 4 14 2

theorem tri_low (hp : p ∈ Icc (4997/1000:ℝ) 5) (hr : 0 < r) :
    A-r^p*(B+C) ≤ ∫ z, tri p r 1 2 z ∂plane 1 := by
  have h : Val (plane 1) (lowPoly (r^p)) (A-r^p*(B+C)) :=
    (mon_value 4 4).sub ((((mon_value 9 4).add (mon_value 4 9)).add
      (((mon_value 8 4).add (mon_value 4 8)).scale (3/1000))).scale _)
  rw [← h.eq]
  exact integral_mono_ae h.int (plane_int (tri_cont (by linarith [hp.1]) _ _ _) _)
    ((plane_pos _).mono fun _ hz => low_mono hp hr hz.1 hz.2)

theorem tri_high (hr : 0 < r) :
    (∫ z, tri 5 r 1 2 z ∂plane 1) ≤ A-r^(5:ℝ)*B+(r^(5:ℝ))^2/2*H := by
  have h : Val (plane 1) (highPoly (r^(5:ℝ))) (A-r^(5:ℝ)*B+(r^(5:ℝ))^2/2*H) :=
    ((mon_value 4 4).sub (((mon_value 9 4).add (mon_value 4 9)).scale _)).add
      ((((mon_value 14 4).add ((mon_value 9 9).scale 2)).add (mon_value 4 14)).scale _)
  rw [← h.eq]
  exact integral_mono_ae (plane_int (tri_cont (by norm_num) _ _ _) _) h.int
    ((plane_pos _).mono fun _ hz => high_mono hr hz.1 hz.2)

end Lp.Low
end
