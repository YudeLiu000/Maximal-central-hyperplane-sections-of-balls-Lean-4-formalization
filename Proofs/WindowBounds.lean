import TripleWindow

noncomputable section
open Set Real
namespace Lp.Triple
variable {u v s z : ℝ}

theorem cmp_cont (hu : 0 < u) (hv : u < v) :
    Continuous (Function.uncurry (cmp u v)) := by
  have h := hu.trans hv
  unfold Function.uncurry cmp window
  have hu' (x : ℝ) : max x u ≠ 0 := (hu.trans_le (le_max_right _ _)).ne'
  have hv' (x : ℝ) : max x v ≠ 0 := (h.trans_le (le_max_right _ _)).ne'
  fun_prop (disch := intro x; first | exact hu' _ | exact hv' _)

theorem cmp_le (hu : 0 < u) (hv : u < v) (hs : 0 < s) (hz : 0 < z) :
    ‖cmp u v s z‖ ≤ 1 := by
  have hw (t : ℝ) : 0 ≤ window u v t := by rw [window_eq hu hv]; exact le_max_right _ _
  have hw' : window u v (s+z) ≤ window u v |s-z| := by
    apply window_anti hu hv
    rw [abs_le]
    constructor <;> linarith
  rw [Real.norm_eq_abs,cmp,abs_mul,abs_of_nonneg (sub_nonneg.mpr hw')]
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (hw _)) (abs_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by
    have := hu.trans hv
    positivity : 0 ≤ 1 / max |s-z| v)) (abs_nonneg _))
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (hu.trans_le (le_max_right _ _)),one_mul]
  exact le_max_left _ _

theorem paired_nonneg {A B : ℝ → ℝ} (hb : ∀ x, 0 < x → 0 < B x)
    (hm : StrictMonoOn (fun x => A x / B x) (Ioi 0)) (hu : 0 < u) (hv : u < v)
    (hs : 0 < s) (hz : 0 < z) :
    0 ≤ (A s * B z - A z * B s) * cmp u v s z := by
  rcases le_total z s with h|h
  · have h₁ := (div_le_div_iff₀ (hb z hz) (hb s hs)).mp (hm.monotoneOn hz hs h)
    exact mul_nonneg (sub_nonneg.mpr h₁) (cmp_nonneg hu hv hz h)
  have h₁ := (div_le_div_iff₀ (hb s hs) (hb z hz)).mp (hm.monotoneOn hs hz h)
  rw [cmp_swap,← neg_sub (A z * B s),neg_mul_neg]
  exact mul_nonneg (sub_nonneg.mpr h₁) (cmp_nonneg hu hv hs h)

theorem paired_pos {A B : ℝ → ℝ} (hb : ∀ x, 0 < x → 0 < B x)
    (hm : StrictMonoOn (fun x => A x / B x) (Ioi 0)) (hu : 0 < u) (hv : u < v)
    (hs : s ∈ Ioo (v+u/2) (v+u)) (hz : z ∈ Ioo v (v+u/2)) :
    0 < (A s * B z - A z * B s) * cmp u v s z := by
  have hz' := (hu.trans hv).trans hz.1
  have h := hz.2.trans hs.1
  have hs' := hz'.trans h
  apply mul_pos (sub_pos.mpr ((div_lt_div_iff₀ (hb z hz') (hb s hs')).mp (hm hz' hs' h)))
  exact cmp_pos hu hv hz' h (by linarith [hs.2,hz.1]) (by linarith [hz.1])

end Lp.Triple
end
