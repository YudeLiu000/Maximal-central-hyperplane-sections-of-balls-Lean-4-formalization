import LogDerivative

/-! The pointwise identity for the second derivative of the Stirling remainder. -/
noncomputable section
open Set Real Filter Topology
namespace Lp.Numerical
open LogDerivative

def R (x : ℝ) := (x-1/2)*log x + 1/(12*x)
def S (x : ℝ) := log x + 1 - 1/(2*x) - 1/(12*x^2)
def T (x : ℝ) := 1/x + 1/(2*x^2) + 1/(6*x^3)
def U (x : ℝ) := 1/(30*x^5)
def D (x : ℝ) := S x - S (x+1) + 1/x
def H (x : ℝ) := S x - psi x

variable {x y t a b : ℝ}

theorem R_diff (hx : 0 < x) : HasDerivAt R (S x) x := by
  have h := hasDerivAt_id' x
  have he := ((h.sub_const (1/2)).mul (Real.hasDerivAt_log hx.ne')).add
    ((hasDerivAt_const x (1:ℝ)).div (h.const_mul 12) (by positivity))
  convert he using 1
  unfold S
  field_simp
  ring

theorem S_diff (hx : 0 < x) : HasDerivAt S (T x) x := by
  have h := hasDerivAt_id' x
  have c := hasDerivAt_const x (1:ℝ)
  have he := (((Real.hasDerivAt_log hx.ne').add_const 1).sub
    (c.div (h.const_mul 2) (by positivity))).sub
    (c.div ((h.pow 2).const_mul 12) (by simp only [Pi.pow_apply]; positivity))
  convert he using 1
  unfold T
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem D_diff (hx : 0 < x) :
    HasDerivAt D (1/(6*x^3*(x+1)^3)) x := by
  have h := hasDerivAt_id' x
  have he := ((S_diff hx).sub ((S_diff (by positivity : 0 < x+1)).comp x
    (h.add_const 1))).add ((hasDerivAt_const x (1:ℝ)).div h hx.ne')
  convert he using 1
  unfold T
  field_simp
  ring

theorem derivative_bound (hx : 0 < x) :
    1/(6*x^3*(x+1)^3) < U x - U (x+1) := by
  unfold U
  field_simp
  linarith only [show 5*x^2+5*x+1 > 0 by positivity]

theorem D_step (hx : 0 < x) : H x - H (x+1) = D x := by
  rw [H,H,D,psi_succ hx,one_div]
  ring

end Lp.Numerical
end
