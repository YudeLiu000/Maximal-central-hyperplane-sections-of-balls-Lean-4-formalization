import Pairing
import TwoWidths
import MeanSum

/-! Lemma 3.5. Nonnegative integral over all positive widths, for each
fixed z. The underlying product measure has identical one-dimensional factors. -/
noncomputable section
open MeasureTheory Set Filter
namespace Lp.Width
variable {ι : Type*} [DecidableEq ι] {s : Finset ι}
  {R c z : ℝ} {k : ℕ} {B : ℝ → ℝ} {U : ι → ℝ → ℝ}

def tailY (x : Option ι → ℝ) (j : ι) := x (some j)

def weight (s : Finset ι) (B : ℝ → ℝ) (U : ι → ℝ → ℝ) (z : ℝ) (x : Option ι → ℝ) :=
  psi s B U z (x none) (tailY x)

def contribution (s : Finset ι) (f B : ℝ → ℝ) (U : ι → ℝ → ℝ) (z : ℝ) (x : Option ι → ℝ) :=
  (z * partZ f (x none) z (widths s (tailY x)) -
    x none * partW f (x none) z (widths s (tailY x))) * weight s B U z x

def charge (s : Finset ι) (f B : ℝ → ℝ) (U : ι → ℝ → ℝ) (z : ℝ) (x : Option ι → ℝ) :=
  x none * max (-partW f (x none) z (widths s (tailY x))) 0 * weight s B U z x

def loss (s : Finset ι) (f B : ℝ → ℝ) (U : ι → ℝ → ℝ) (z : ℝ) (i : ι) (x : Option ι → ℝ) :=
  meanYW f (x none) z s (tailY x) i *
    max (-partY f (x none) z s (tailY x) i) 0 * weight s B U z x

theorem contribution_bound (hR : 0 < R) (hc : 0 < c) (hk : 2 ≤ k) (he : Even k)
    (hz : 0 < z) (hB : AntitoneOn B (Ioi 0)) (hU : ∀ i ∈ s, ∀ u, 0 < u → 0 ≤ U i u)
    {x : Option ι → ℝ} (hx : ∀ i, 0 < x i) :
    let f := radialMarginal R c k
    charge s f B U z x - (∑ i ∈ s, loss s f B U z i x) ≤ contribution s f B U z x := by
  have hp : ∀ i ∈ s, 0 < tailY x i := fun i _ => hx (some i)
  simp only [charge,loss,contribution,weight,← Finset.sum_mul,← sub_mul]
  rcases le_or_gt (x none) z with hl | hl
  · simp only [psi_zero hB (hx none) hl,mul_zero,le_refl]
  exact mul_le_mul_of_nonneg_right (two_width_inequality hR hc hk he hz hl hp)
    (psi_nonneg hU hp)

theorem other_widths (s : Finset ι) (i : ι) (x : Option ι → ℝ) :
    widths (s.erase i) (tailY (exchange i x)) = widths (s.erase i) (tailY x) := by
  apply List.map_congr_left
  intro j hj
  have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1
  simp [tailY,exchange_apply,Equiv.swap_apply_def,hji]

theorem loss_exchange {f : ℝ → ℝ} (hf : Continuous f) {i : ι} (hi : i ∈ s)
    (x : Option ι → ℝ) :
    loss s f B U z i (exchange i x) =
      widthMean (boxes (widths (s.erase i) (tailY x)) f) (x none) (tailY x i) z *
      max (-partW f (x none) z (widths s (tailY x))) 0 * weight s B U z (exchange i x) := by
  have h₁ : exchange i x none = tailY x i := by simp [exchange_apply,tailY]
  have h₂ : tailY (exchange i x) i = x none := by simp [exchange_apply,tailY]
  have h₃ (u : ℝ) : originH f (u :: tailY x i :: z :: widths (s.erase i) (tailY x)) =
      originH f (u :: z :: widths s (tailY x)) := by
    apply originH_perm hf
    apply List.Perm.cons
    exact (List.Perm.swap _ _ _).trans ((widths_erase (tailY x) hi).symm.cons z)
  simp only [loss,meanYW,partY,h₁,h₂,other_widths,h₃,partW]

/-- The smooth marginal in the width argument has finite mass for every
positive scale and constant. This supplies the probability normalization
before conditioning, including the endpoint exponent 2. -/
theorem radialMarginal_integrable (hR : 0 < R) (hc : 0 < c) (hk : 2 ≤ k) (he : Even k) :
    Integrable (radialMarginal R c k) := by
  let a := (R^k)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hp := radial_profile (ts := []) hR hc hk he (by simp)
  have hf : DecreasingProfile (radialMarginal R c k) := hp
  apply (((integrable_exp_neg_mul_sq ha).div_const (a*2)).const_mul
    (Real.exp a) |>.const_mul c).mono' hf.cont.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (hf.nonneg x),marginal_eq,initialF]
  apply mul_le_mul_of_nonneg_left _ hc.le
  have hi₂ := (integrable_radial ha (show 2 ≤ 2 by exact le_rfl)).mono_set
    (Ioi_subset_Ioi (abs_nonneg x))
  have hi := (integrable_radial ha hk).mono_set (Ioi_subset_Ioi (abs_nonneg x))
  calc
    tail k a x ≤ Real.exp a * tail 2 a x := by
      unfold tail
      rw [← integral_const_mul]
      apply integral_mono_ae hi (hi₂.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 ≤ t := (abs_nonneg x).trans ht.le
      have hb : t^2 ≤ 1 + t^k := by
        rcases le_total t 1 with h|h
        · exact (pow_le_one₀ ht' h).trans (le_add_of_nonneg_right (pow_nonneg ht' _))
        exact (pow_le_pow_right₀ h hk).trans (le_add_of_nonneg_left zero_le_one)
      rw [integrand,integrand,decay,decay,mul_left_comm (Real.exp a),← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ ht'
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hb ha.le]
    _ ≤ Real.exp a * (Real.exp (-a * x^2) / (a*2)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [le_div_iff₀ (by positivity : 0 < a*2),mul_comm]
      simpa only [rate,decay,tail,abs_abs,sq_abs,Nat.cast_ofNat,Nat.sub_self,
        pow_zero,mul_one] using tail_bound ha (show 2 ≤ 2 by exact le_rfl) (abs_nonneg x)

theorem exchanged_bound (hR : 0 < R) (hc : 0 < c) (hk : 2 ≤ k) (he : Even k)
    (hz : 0 < z) (hB : AntitoneOn B (Ioi 0)) (hU : ∀ i ∈ s, ∀ u, 0 < u → 0 ≤ U i u)
    (hu : ∀ i ∈ s, AntitoneOn (U i) (Ioi 0))
    {x : Option ι → ℝ} (hx : ∀ i, 0 < x i) :
    let f := radialMarginal R c k
    (∑ i ∈ s, loss s f B U z i (exchange i x)) ≤ charge s f B U z x := by
  let f := radialMarginal R c k
  have hf : DecreasingProfile f :=
    radial_profile (ts := []) hR hc hk he (by simp)
  have hp : ∀ i ∈ s, 0 < tailY x i := fun i _ => hx (some i)
  let neg := max (-partW f (x none) z (widths s (tailY x))) 0
  have hbound (i : ι) (hi : i ∈ s) :
      neg * weight s B U z (exchange i x) ≤ neg * weight s B U z x := by
    by_cases hn : partW f (x none) z (widths s (tailY x)) < 0
    · have hw := partW_neg_dominates hR hc hk he hz (hx none) hp hn i hi
      apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
      unfold weight
      rw [show exchange i x none = tailY x i by simp [exchange_apply,tailY]]
      apply psi_compare hB hU hu hp (hp i hi) hw.le
      intro j _
      by_cases hji : j = i
      · subst j
        simpa [tailY,exchange_apply] using hw.le
      simp [tailY,exchange_apply,Equiv.swap_apply_def,hji]
    · have hz' : neg = 0 := max_eq_right (neg_nonpos.mpr (le_of_not_gt hn))
      rw [hz',zero_mul,zero_mul]
  have hs := sum_widthMean_mul_le s (tailY x) hf (radialMarginal_integrable hR hc hk he) hp hz (hx none).le
    (mul_nonneg (le_max_right _ _) (psi_nonneg hU hp)) hbound
  dsimp only
  unfold charge
  rw [mul_assoc]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hs
  intro i hi
  rw [loss_exchange hf.cont hi,mul_assoc]
  rfl

/-- The single lower integrand after all exchanges, with the common factor
(-H_w)₊ outside the bracket. -/
def exchanged (s : Finset ι) (f B : ℝ → ℝ) (U : ι → ℝ → ℝ) (z : ℝ)
    (x : Option ι → ℝ) :=
  max (-partW f (x none) z (widths s (tailY x))) 0 *
    (x none * weight s B U z x - ∑ i ∈ s,
       widthMean (boxes (widths (s.erase i) (tailY x)) f) (x none) (tailY x i) z *
        weight s B U z (exchange i x))

theorem exchanged_eq {f : ℝ → ℝ} (hf : Continuous f) (x : Option ι → ℝ) :
    exchanged s f B U z x =
      charge s f B U z x - ∑ i ∈ s, loss s f B U z i (exchange i x) := by
  rw [exchanged,mul_sub,Finset.mul_sum]
  congr 1
  · unfold charge
    ring
  apply Finset.sum_congr rfl
  intro i hi
  rw [loss_exchange hf hi]
  ring

theorem width_integral_bound [Fintype ι] (ν : Measure ℝ) [SigmaFinite ν]
    (hR : 0 < R) (hc : 0 < c) (hk : 2 ≤ k) (he : Even k) (hz : 0 < z)
    (hB : AntitoneOn B (Ioi 0)) (hU : ∀ i ∈ s, ∀ u, 0 < u → 0 ≤ U i u)
    (hu : ∀ i ∈ s, AntitoneOn (U i) (Ioi 0))
    (hp : ∀ᵐ x ∂(Measure.pi fun _ : Option ι => ν), ∀ i, 0 < x i)
    (ha : Integrable (charge s (radialMarginal R c k) B U z) (Measure.pi fun _ => ν))
    (hd : Integrable (contribution s (radialMarginal R c k) B U z) (Measure.pi fun _ => ν))
    (hl : ∀ i ∈ s, Integrable (loss s (radialMarginal R c k) B U z i) (Measure.pi fun _ => ν)) :
    0 ≤ (∫ x, exchanged s (radialMarginal R c k) B U z x ∂(Measure.pi fun _ => ν)) ∧
    (∫ x, exchanged s (radialMarginal R c k) B U z x ∂(Measure.pi fun _ => ν)) ≤
      ∫ x, contribution s (radialMarginal R c k) B U z x ∂(Measure.pi fun _ => ν) := by
  have hf : DecreasingProfile (radialMarginal R c k) :=
    radial_profile (ts := []) hR hc hk he (by simp)
  simp_rw [exchanged_eq hf.cont]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hp] with x hx
    exact sub_nonneg.mpr (exchanged_bound hR hc hk he hz hB hU hu hx)
  let L := loss s (radialMarginal R c k) B U z
  have ht (i : ι) (hi : i ∈ s) :
      Integrable (fun x => L i (exchange i x)) (Measure.pi fun _ => ν) :=
    (exchange_preserves ν i).integrable_comp_of_integrable (hl i hi)
  rw [integral_sub ha (integrable_finset_sum s ht), integral_finset_sum s ht,
    show (∑ i ∈ s, ∫ x, L i (exchange i x) ∂(Measure.pi fun _ => ν)) =
        ∑ i ∈ s, ∫ x, L i x ∂(Measure.pi fun _ => ν) from
      Finset.sum_congr rfl fun i _ => (exchange_preserves ν i).integral_comp' (L i)]
  have h := integral_mono_ae (ha.sub (integrable_finset_sum s hl)) hd
    (hp.mono fun _ hx => contribution_bound hR hc hk he hz hB hU hx)
  simp only [Pi.sub_apply] at h
  rw [integral_sub ha (integrable_finset_sum s hl),integral_finset_sum s hl] at h
  exact h

theorem width_integral_nonneg [Fintype ι] (ν : Measure ℝ) [SigmaFinite ν]
    (hR : 0 < R) (hc : 0 < c) (hk : 2 ≤ k) (he : Even k) (hz : 0 < z)
    (hB : AntitoneOn B (Ioi 0)) (hU : ∀ i ∈ s, ∀ u, 0 < u → 0 ≤ U i u)
    (hu : ∀ i ∈ s, AntitoneOn (U i) (Ioi 0))
    (hp : ∀ᵐ x ∂(Measure.pi fun _ : Option ι => ν), ∀ i, 0 < x i)
    (ha : Integrable (charge s (radialMarginal R c k) B U z) (Measure.pi fun _ => ν))
    (hd : Integrable (contribution s (radialMarginal R c k) B U z) (Measure.pi fun _ => ν))
    (hl : ∀ i ∈ s, Integrable (loss s (radialMarginal R c k) B U z i) (Measure.pi fun _ => ν)) :
    0 ≤ ∫ x, contribution s (radialMarginal R c k) B U z x ∂(Measure.pi fun _ => ν) := by
  have h := width_integral_bound ν hR hc hk he hz hB hU hu hp ha hd hl
  exact h.1.trans h.2

end Lp.Width
end
#print axioms Lp.Width.width_integral_nonneg
