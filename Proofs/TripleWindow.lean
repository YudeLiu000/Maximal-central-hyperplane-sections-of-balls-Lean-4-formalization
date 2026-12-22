import TripleRatio

/-! Original manuscript, Lemma blocks, Step 2.
Integrate the knot formula between u and v to avoid choosing pointwise
derivatives at a knot. The resulting kernel is antisymmetric. -/
noncomputable section
open Set Real
namespace Lp.Triple

def window (u v t : ℝ) := 1 / max t u - 1 / max t v
def cmp (u v s z : ℝ) := (s-z)*(window u v |s-z| - window u v (s+z))
def cut (t r : ℝ) := max (t-r) 0 - max (-t-r) 0
def length (b c t : ℝ) :=
  max (b+c-t) 0 - max (b-c-t) 0 - max (-b+c-t) 0 + max (-b-c-t) 0
def kd (a b c t : ℝ) := length b c (t+a) - length b c (t-a)

variable {u v t s z : ℝ}

theorem kd_eq (a b c r : ℝ) (_hr : 0 < r) :
    kd a b c r = cut (b+c-a) r + cut (a+c-b) r + cut (a+b-c) r - cut (a+b+c) r := by
  unfold kd length cut
  ring_nf

theorem cut_pos (hu : 0 < u) (ht : 0 ≤ t) :
    cut t u / u = t * (1/u - 1/max t u) := by
  unfold cut
  rw [max_eq_right (show -t-u ≤ 0 by linarith),sub_zero]
  rcases le_total t u with h|h
  · rw [max_eq_right h,max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    have ht' := hu.trans_le h
    field_simp

theorem cut_eq (t : ℝ) (hu : 0 < u) :
    cut t u / u = t * (1/u - 1/max |t| u) := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h,cut_pos hu h]
  rw [abs_of_nonpos h]
  have he := cut_pos hu (neg_nonneg.mpr h)
  unfold cut at he ⊢
  rw [neg_neg] at he
  rw [← neg_sub,neg_div,he]
  ring

theorem delta (hu : 0 < u) (hv : 0 < v) (a b c : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    kd a b c v / v - kd a b c u / u =
      cmp u v (b+c) a + cmp u v (a+c) b + cmp u v (a+b) c := by
  rw [kd_eq _ _ _ _ hv,kd_eq _ _ _ _ hu]
  simp only [sub_div,add_div,cut_eq _ hu,cut_eq _ hv,cmp,window,
    abs_of_nonneg (by positivity : 0 ≤ a+b+c),show b+c+a=a+b+c by ring,
    show a+c+b=a+b+c by ring]
  ring

theorem window_eq (hu : 0 < u) (hv : u < v) (t : ℝ) :
    window u v t = max (1 / max t u - 1/v) 0 := by
  unfold window
  have ht := hu.trans_le (le_max_right t u)
  rcases le_total t v with h|h
  · rw [max_eq_right h,max_eq_left (sub_nonneg.mpr
      (one_div_le_one_div_of_le ht (max_le h hv.le)))]
  rw [max_eq_left h,max_eq_left (hv.le.trans h),sub_self,
    max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le (hu.trans hv) h))]

theorem window_anti (hu : 0 < u) (hv : u < v) : Antitone (window u v) := by
  intro x y h
  rw [window_eq hu hv,window_eq hu hv]
  exact max_le_max (sub_le_sub (one_div_le_one_div_of_le (hu.trans_le (le_max_right x u)) (max_le_max h le_rfl)) le_rfl) le_rfl

theorem cmp_swap (u v s z : ℝ) : cmp u v z s = -cmp u v s z := by
  rw [cmp,cmp,abs_sub_comm,add_comm z s]
  ring

theorem cmp_nonneg (hu : 0 < u) (hv : u < v) (hz : 0 < z) (hs : z ≤ s) :
    0 ≤ cmp u v s z := by
  apply mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (window_anti hu hv _))
  rw [abs_of_nonneg (sub_nonneg.mpr hs)]
  linarith

theorem cmp_pos (hu : 0 < u) (hv : u < v) (_hz : 0 < z) (hs : z < s)
    (hd : s-z < u) (hsum : v < s+z) : 0 < cmp u v s z := by
  rw [cmp,abs_of_pos (sub_pos.mpr hs),window,window,max_eq_right hd.le,
    max_eq_right (hd.trans hv).le,max_eq_left hsum.le,max_eq_left (hv.trans hsum).le,sub_self,sub_zero]
  exact mul_pos (sub_pos.mpr hs) (sub_pos.mpr (one_div_lt_one_div_of_lt hu hv))

end Lp.Triple
end
#print axioms Lp.Triple.delta
