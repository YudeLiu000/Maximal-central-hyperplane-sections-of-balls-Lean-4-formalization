import StandardBridge

noncomputable section
open Set Real MeasureTheory
namespace Lp.Density

def test (n : ℕ) (q y : ℝ) :=
  ∫ z : (Fin n → ℝ), (∏ i, Lp.Diagonal.g q (z i)) * Lp.Diagonal.g q (√y - ∑ i, z i)

end Lp.Density
end
