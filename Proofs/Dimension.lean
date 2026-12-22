import Increase
import AppendZero
import GeneratedRay

noncomputable section
open Real Set
namespace Lp

theorem W_step {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) {n : ℕ} (hn : 3 ≤ n)
    (h : DensityInput (n+1) (1/q)) (hr : SquaredRegular n (1/q)) :
    W n q < W (n+1) q := by
  have hp := q_domain hq
  have he := AppendZero.diag_next hn hp
  rw [show 1 / (1/q) = q by simp] at he
  rw [← he]
  exact div_lt_div_of_pos_right (diag_step hn hp (h.radial hp) hr) (scale_pos _ hp)

theorem W_increasing {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2))
    (h : ∀ n, 3 ≤ n → DensityInput (n+1) (1/q))
    (hr : ∀ n, 3 ≤ n → SquaredRegular n (1/q)) :
    StrictMonoOn (fun n => W n q) (Ici 3) := by
  intro n hn m hm hnm
  have hl : 3 ≤ n := hn
  have he : n+1 ≤ m := hnm
  change W n q < W m q
  clear hnm hm
  induction m,he using Nat.le_induction with
  | base => exact W_step hq hl (h n hl) (hr n hl)
  | succ k hk ih =>
    have h₀ : 3 ≤ k := by omega
    exact ih.trans (W_step hq h₀ (h k h₀) (hr k h₀))

end Lp
end
#print axioms Lp.W_increasing
