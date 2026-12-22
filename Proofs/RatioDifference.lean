import RatioTelescope

noncomputable section
open Set Real Filter Topology
namespace Lp.Numerical
open LogDerivative
variable {j q : ℝ}

def delta (F : ℝ → ℝ) (j q : ℝ) :=
  F (5+j*q)-j*F (5+q)+(j-1)*F 5
def remainder (j q : ℝ) := delta R j q - delta (Real.log ∘ Gamma) j q
def allowance (j q : ℝ) := j*(j-1)/2*q^2*U 5

end Lp.Numerical
end
