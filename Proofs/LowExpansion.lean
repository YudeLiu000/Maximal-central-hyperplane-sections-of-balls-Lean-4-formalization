import LowConvolution
import LowMove

/-! Expansion of the first five central differences. -/
noncomputable section
open MeasureTheory Set Real
namespace Lp.Low
variable {p : ℝ} {f : ℝ → ℝ}

theorem exp_1 (p : ℝ) (f : ℝ → ℝ) :
    (step p)^[1] f = signed p 1 0 f - signed p 0 1 f := rfl

theorem exp_2 (hp : 2 < p) (hf : Growth f) :
    (step p)^[2] f = signed p 2 0 f - (2:ℝ) • signed p 1 1 f + signed p 0 2 f := by
  ext1 x
  have h : AllDim.Growth 4 f := ⟨hf.cont,hf.bound⟩
  rw [AllDim.signed_expansion hp h]
  norm_num [Finset.sum_range_succ, Nat.choose, Pi.smul_apply]
  ring

theorem exp_3 (hp : 2 < p) (hf : Growth f) :
    (step p)^[3] f = signed p 3 0 f - (3:ℝ) • signed p 2 1 f + (3:ℝ) • signed p 1 2 f - signed p 0 3 f := by
  ext1 x
  have h : AllDim.Growth 4 f := ⟨hf.cont,hf.bound⟩
  rw [AllDim.signed_expansion hp h]
  norm_num [Finset.sum_range_succ, Nat.choose, Pi.smul_apply]
  ring

theorem exp_4 (hp : 2 < p) (hf : Growth f) :
    (step p)^[4] f = signed p 4 0 f - (4:ℝ) • signed p 3 1 f + (6:ℝ) • signed p 2 2 f - (4:ℝ) • signed p 1 3 f + signed p 0 4 f := by
  ext1 x
  have h : AllDim.Growth 4 f := ⟨hf.cont,hf.bound⟩
  rw [AllDim.signed_expansion hp h]
  norm_num [Finset.sum_range_succ, Nat.choose, Pi.smul_apply]
  ring

theorem exp_5 (hp : 2 < p) (hf : Growth f) :
    (step p)^[5] f = signed p 5 0 f - (5:ℝ) • signed p 4 1 f + (10:ℝ) • signed p 3 2 f - (10:ℝ) • signed p 2 3 f + (5:ℝ) • signed p 1 4 f - signed p 0 5 f := by
  ext1 x
  have h : AllDim.Growth 4 f := ⟨hf.cont,hf.bound⟩
  rw [AllDim.signed_expansion hp h]
  norm_num [Finset.sum_range_succ, Nat.choose, Pi.smul_apply]
  ring

end Lp.Low
end
