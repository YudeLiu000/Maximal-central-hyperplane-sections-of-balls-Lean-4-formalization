import Sixth
import LowChecks
import ThresholdExpansion

noncomputable section
open Set Real Filter Topology Asymptotics
namespace Lp.Numerical
open Bounds

def Bp := Bounds.B parameter diagW
def error (pn : ℕ → ℝ) (n : ℕ) := |Bp (pn n) - (n:ℝ)|

def BoundsConclusion (pn : ℕ → ℝ) : Prop :=
  UniqueMaximum (error pn) 3 3 (3-Bp (pn 3)) ∧
  (0.2878 < 3-Bp (pn 3) ∧ 3-Bp (pn 3) < 0.2894) ∧
  UniqueMaximum (error pn) 4 5 (5-Bp (pn 5)) ∧
  (0.130 < 5-Bp (pn 5) ∧ 5-Bp (pn 5) < 0.132) ∧
  (4.997 < pn 3 ∧ pn 3 < 5) ∧
  (7.5 < pn 4 ∧ pn 4 < 7.75) ∧
  (9.048 < pn 5 ∧ pn 5 < 9.05) ∧ 10 < pn 6

variable {pn : ℕ → ℝ} {pInf p : ℝ}

/-- Apply the uniform estimate at the actual crossing, as in the appendix. -/
theorem high_at_crossing (h : Thresholds W pn pInf) {n : ℕ} (hn : 6 ≤ n) :
    |B parameter diagW (pn n) - (n:ℝ)| < 1/8 := by
  have hp : 10 ≤ pn n := (sixth h).le.trans
    ((actual_crossings h).increasing 6 n (by decide) hn)
  rw [← Bn_at_crossing h (by omega : 3 ≤ n)]
  exact Arc.Fourier.uniformdiag hn hp

theorem lowdiag {pn : ℕ → ℝ} {pInf : ℝ} (h : Thresholds W pn pInf) :
    (4.997 < pn 3 ∧ pn 3 < 5) ∧ (7.5 < pn 4 ∧ pn 4 < 7.75) ∧
    (9.048 < pn 5 ∧ pn 5 < 9.05) :=
  Bounds.low_intervals (Numerical.actual_crossings h) Low.low_tests

theorem cor_bounds (h : Thresholds W pn pInf) : BoundsConclusion pn := by
  have c := actual_crossings h
  obtain ⟨i,j,k⟩ := lowdiag h
  unfold BoundsConclusion error Bp
  obtain ⟨⟨h3,h3'⟩, ⟨h4,h4'⟩, ⟨h5,h5'⟩⟩ := low_values c Low.low_tests
  have h₄err : |B parameter diagW (pn 4)-4| < 0.074 := by
    rw [abs_lt]
    constructor <;> linarith only [h4,h4']
  have h₄small := h₄err.trans (show (0.074:ℝ) < 1/8 by norm_num)
  have h₅large : 1/8 < 5-B parameter diagW (pn 5) := by linarith only [h5']
  have hs : UniqueMaximum (fun n => |B parameter diagW (pn n) - (n:ℝ)|) 4 5 (5-B parameter diagW (pn 5)) := by
    refine ⟨by decide, ?_, ?_⟩
    · norm_num
      rw [abs_of_neg (by linarith : B parameter diagW (pn 5)-5 < 0)]
      ring
    · intro n hn he
      by_cases h₄ : n = 4
      · subst n
        norm_num
        exact h₄small.trans h₅large
      · exact (high_at_crossing h (show 6 ≤ n by omega)).trans h₅large
  refine ⟨⟨by decide, ?_, ?_⟩, ⟨by linarith, by linarith⟩, hs, ⟨by linarith, by linarith⟩,i,j,k,sixth h⟩
  · norm_num
    rw [abs_of_neg (by linarith : B parameter diagW (pn 3)-3 < 0)]
    ring
  · intro n hn he
    exact lt_of_le_of_lt (hs.bound (show 4 ≤ n by omega)) (by linarith)

theorem locate_dimension (h : Thresholds W pn pInf) (hp : 17/4 ≤ p) (hp' : p < pInf) :
    (∀ n : ℕ, 3 ≤ n →
      ((n:ℝ) ≤ Bp p - 0.29 → pn n < p) ∧
      (Bp p + 0.29 ≤ (n:ℝ) → p < pn n)) ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n:ℝ) ≤ Bp p - 0.132 → pn n < p) ∧
      (Bp p + 0.132 ≤ (n:ℝ) → p < pn n)) := by
  have c := actual_crossings h
  obtain ⟨h₃, ⟨_,h₃'⟩, h₅, ⟨_,h₅'⟩,_⟩ := cor_bounds h
  constructor
  · intro n hn
    exact compare_threshold c hn hp hp'
      (lt_of_le_of_lt (h₃.bound hn) (h₃'.trans (by norm_num)))
  · intro n hn
    exact compare_threshold c (show 3 ≤ n by omega) hp hp'
      (lt_of_le_of_lt (h₅.bound hn) h₅')

/-- In the sharper range the open interval left by the two tests
contains at most one integer dimension. -/
theorem locate_dimension_four (h : Thresholds W pn pInf) (hp : 17/4 ≤ p) (hp' : p < pInf) :
    (∀ n : ℕ, 4 ≤ n →
      ((n:ℝ) ≤ Bp p - 0.132 → pn n < p) ∧
      (Bp p + 0.132 ≤ (n:ℝ) → p < pn n)) ∧
    (∀ n m : ℕ, 4 ≤ n → 4 ≤ m →
      (Bp p - 0.132 < (n:ℝ) ∧ (n:ℝ) < Bp p + 0.132) →
      (Bp p - 0.132 < (m:ℝ) ∧ (m:ℝ) < Bp p + 0.132) → n = m) :=
  ⟨(locate_dimension h hp hp').2, fun _ _ _ _ hn hm =>
    at_most_one (b:=Bp p) (r:=0.132) (by norm_num) hn hm⟩

def SharpComparison (pn : ℕ → ℝ) (pInf : ℝ) : Prop :=
    ∀ p, 17/4 ≤ p → p < pInf →
    (∀ n : ℕ, 3 ≤ n →
      ((n:ℝ) ≤ Bp p - 0.29 → pn n < p) ∧
      (Bp p + 0.29 ≤ (n:ℝ) → p < pn n)) ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n:ℝ) ≤ Bp p - 0.132 → pn n < p) ∧
      (Bp p + 0.132 ≤ (n:ℝ) → p < pn n)) ∧
    (∀ n m : ℕ, 4 ≤ n → 4 ≤ m →
      (Bp p - 0.132 < (n:ℝ) ∧ (n:ℝ) < Bp p + 0.132) →
      (Bp p - 0.132 < (m:ℝ) ∧ (m:ℝ) < Bp p + 0.132) → n = m)

theorem sharpComparison_of (k : Thresholds W pn pInf) : SharpComparison pn pInf :=
  fun _ hp hp' => ⟨(locate_dimension k hp hp').1,locate_dimension_four k hp hp'⟩

theorem appendix :
    ∃ (pn : ℕ → ℝ) (pInf : ℝ), Thresholds W pn pInf ∧
      BoundsConclusion pn ∧ 26.2645 < pInf ∧ pInf < 26.2655 ∧
      0 < Appendix.leading pInf ∧
      ((fun n => pInf-pn n-Appendix.leading pInf/(n:ℝ)) =O[atTop]
        (fun n : ℕ => 1/(n:ℝ)^2)) ∧
      ((fun n => pInf-pn n) ~[atTop] (fun n : ℕ => Appendix.leading pInf/(n:ℝ))) := by
  obtain ⟨p,i,h,hc,he,hr⟩ := Appendix.asymptotic_thresholds
  exact ⟨p,i,h,cor_bounds h,(Numerical.limit_interval h).1,(Numerical.limit_interval h).2,hc,he,hr⟩

end Lp.Numerical
end
#print Lp.Numerical.BoundsConclusion
#print axioms Lp.Numerical.cor_bounds
#print axioms Lp.Numerical.appendix
#print axioms Lp.Numerical.locate_dimension
#print axioms Lp.Numerical.high_at_crossing
#print axioms Lp.Numerical.locate_dimension_four
