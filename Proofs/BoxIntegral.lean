import TripleWindow
import WidthLaw
noncomputable section
open Set Real MeasureTheory Filter
namespace Lp.Triple
open Layers Curv
variable {b c p β γ : ℝ}

def box (b x : ℝ) : ℝ := if |x| < b then 1 else 0

theorem box_int (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    (∫ x, box b x * box c (t-x)) = length b c t := by
  let l := max (-b) (t-c)
  let r := min b (t+c)
  have he : (fun x => box b x * box c (t-x)) =
      (Ioo l r).indicator (fun _ => (1:ℝ)) := by
    ext x
    have h : x ∈ Ioo l r ↔ |x| < b ∧ |t-x| < c := by
      simp only [mem_Ioo,l,r,max_lt_iff,lt_min_iff,abs_lt]
      constructor <;> rintro ⟨⟨_,_⟩,⟨_,_⟩⟩ <;> constructor <;> constructor <;> linarith
    by_cases hx : |x| < b <;> by_cases hy : |t-x| < c <;> simp [indicator,h,box,hx,hy]
  rw [he,integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,mul_one,
    Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal']
  dsimp only [l,r,length]
  rcases le_total (b+c) t with h|h
  · rw [max_eq_right (show b+c-t ≤ 0 by linarith),max_eq_right (show b-c-t ≤ 0 by linarith),
      max_eq_right (show -b+c-t ≤ 0 by linarith),max_eq_right (show -b-c-t ≤ 0 by linarith),
      min_eq_left (show b ≤ t+c by linarith),max_eq_right (show -b ≤ t-c by linarith),
      max_eq_right (show b-(t-c) ≤ 0 by linarith)]
    ring
  rcases le_total t (-b-c) with h'|h'
  · rw [max_eq_left (show 0 ≤ b+c-t by linarith),max_eq_left (show 0 ≤ b-c-t by linarith),
      max_eq_left (show 0 ≤ -b+c-t by linarith),max_eq_left (show 0 ≤ -b-c-t by linarith),
      min_eq_right (show t+c ≤ b by linarith),max_eq_left (show t-c ≤ -b by linarith),
      max_eq_right (show t+c- -b ≤ 0 by linarith)]
    ring
  rw [max_eq_left (show 0 ≤ b+c-t by linarith),max_eq_right (show -b-c-t ≤ 0 by linarith),
    max_eq_left (show 0 ≤ min b (t+c) - max (-b) (t-c) from sub_nonneg.mpr
      (max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))))]
  rcases le_total b (t+c) with h₁|h₁
  · rw [min_eq_left h₁,max_eq_right (show b-c-t ≤ 0 by linarith)]
    rcases le_total (-b) (t-c) with h₂|h₂
    · rw [max_eq_right h₂,max_eq_right (show -b+c-t ≤ 0 by linarith)]
      ring
    rw [max_eq_left h₂,max_eq_left (show 0 ≤ -b+c-t by linarith)]
    ring
  rw [min_eq_right h₁,max_eq_left (show 0 ≤ b-c-t by linarith)]
  rcases le_total (-b) (t-c) with h₂|h₂
  · rw [max_eq_right h₂,max_eq_right (show -b+c-t ≤ 0 by linarith)]
    ring
  rw [max_eq_left h₂,max_eq_left (show 0 ≤ -b+c-t by linarith)]
  ring

end Lp.Triple
end
