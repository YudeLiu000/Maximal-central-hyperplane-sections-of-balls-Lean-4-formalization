import Conditioning
import ScalarLaw
import SmoothVolume

/-!
# Adding a zero coordinate to a section normal

An isometric parametrization identifies the enlarged plane with one more
Euclidean coordinate. Fubini and homogeneity give exactly the same factor
for its section and for the normalizing coordinate ball. Nothing is assumed
about the maximality or the diagonal direction of the original normal.
-/
noncomputable section
open MeasureTheory Set Real Module
open scoped ENNReal RealInnerProductSpace Pointwise
namespace Lp
namespace AppendZero

variable {n k : ℕ} {p : ℝ} {a : E n}

def snoc (x : E n) (t : ℝ) : E (n+1) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => x i) t)

def dropLast (x : E (n+1)) : E n :=
  WithLp.toLp 2 fun i => x i.castSucc

@[simp] theorem snoc_at (x : E n) (t : ℝ) (i : Fin n) :
    snoc x t i.castSucc = x i := by simp [snoc]

@[simp] theorem snoc_last (x : E n) (t : ℝ) :
    snoc x t (Fin.last n) = t := by simp [snoc]

@[simp] theorem drop_at (x : E (n+1)) (i : Fin n) :
    dropLast x i = x i.castSucc := rfl

@[simp] theorem drop_snoc (x : E n) (t : ℝ) : dropLast (snoc x t) = x := by
  ext i
  simp

@[simp] theorem snoc_drop (x : E (n+1)) :
    snoc (dropLast x) (x (Fin.last n)) = x := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem in_plane (a : E n) (x : E (n+1)) :
    x ∈ plane (snoc a 0) ↔ dropLast x ∈ plane a := by
  change ⟪snoc a 0, x⟫ = 0 ↔ ⟪a, dropLast x⟫ = 0
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp

theorem snoc_norm (x : E n) (t : ℝ) : ‖snoc x t‖^2 = ‖x‖^2 + t^2 := by
  rw [norm_sq, norm_sq, Fin.sum_univ_castSucc]
  simp


def liftCoords (e : E k ≃ₗᵢ[ℝ] plane a) :
    E (k+1) ≃ₗᵢ[ℝ] plane (snoc a 0) where
  toFun x := ⟨snoc (e (dropLast x)) (x (Fin.last k)), by
    rw [in_plane, drop_snoc]
    exact (e (dropLast x)).property⟩
  invFun y := snoc (e.symm ⟨dropLast y, (in_plane a y).mp y.property⟩)
    ((y : E (n+1)) (Fin.last n))
  left_inv x := by
    simp only [snoc_last]
    have he : (⟨dropLast (snoc (e (dropLast x)) (x (Fin.last k))),
        (in_plane a _).mp (by rw [in_plane, drop_snoc]; exact (e (dropLast x)).property)⟩ :
        plane a) = e (dropLast x) := Subtype.ext (drop_snoc _ _)
    rw [he, e.symm_apply_apply, snoc_drop]
  right_inv y := by
    apply Subtype.ext
    simp only [drop_snoc, snoc_last, LinearIsometryEquiv.apply_symm_apply, snoc_drop]
  map_add' x y := by
    apply Subtype.ext
    have hd : dropLast (x+y) = dropLast x + dropLast y := rfl
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hd]
  map_smul' c x := by
    apply Subtype.ext
    have hd : dropLast (c • x) = c • dropLast x := rfl
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hd]
  norm_map' x := by
    change ‖snoc (e (dropLast x) : E n) (x (Fin.last k))‖ = ‖x‖
    have hs : ‖snoc (e (dropLast x) : E n) (x (Fin.last k))‖^2 = ‖x‖^2 := by
      rw [snoc_norm]
      change ‖e (dropLast x)‖^2 + (x (Fin.last k))^2 = ‖x‖^2
      rw [e.norm_map, ← snoc_norm, snoc_drop]
    nlinarith [norm_nonneg x, norm_nonneg (snoc (e (dropLast x) : E n) (x (Fin.last k)))]

/-- Separating off the last coordinate, with standard Euclidean volume. -/
theorem split_preserving (k : ℕ) :
    MeasurePreserving (fun x : E (k+1) => (x (Fin.last k), dropLast x))
      volume ((volume : Measure ℝ).prod (volume : Measure (E k))) := by
  have hi : MeasurePreserving (id : ℝ → ℝ) volume volume := ⟨measurable_id, Measure.map_id⟩
  have h₁ := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)
  have h₂ := hi.prod (PiLp.volume_preserving_toLp (Fin k))
  have h := h₂.comp (h₁.comp (PiLp.volume_preserving_ofLp (Fin (k+1))))
  convert h using 1
  funext x
  apply Prod.ext
  · rfl
  · ext i
    change x i.castSucc = x ((Fin.last k).succAbove i)
    rw [Fin.succAbove_last_apply]

/-- Scaling of every positive sublevel of a p-homogeneous function. -/
theorem sublevel {A : E k → ℝ} (hp : 0 < p)
    (hs : ∀ (r : ℝ), 0 < r → ∀ y, A (r • y) = r^p * A y)
    {t : ℝ} (ht : 0 < t) :
    volume {x : E k | A x ≤ t} =
      ENNReal.ofReal ((t ^ p⁻¹)^k) * volume {x : E k | A x ≤ 1} := by
  let r := t ^ p⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hrp : r^p = t := Real.rpow_inv_rpow ht.le hp.ne'
  have he : {x : E k | A x ≤ t} = r • {x : E k | A x ≤ 1} := by
    ext x
    constructor
    · intro hx
      refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
      change A (r⁻¹ • x) ≤ 1
      rw [hs _ (inv_pos.mpr hr), Real.inv_rpow hr.le, hrp, inv_mul_le_iff₀ ht, mul_one]
      exact hx
    · rintro ⟨y,hy,rfl⟩
      change A (r • y) ≤ t
      rw [hs r hr, hrp]
      exact mul_le_of_le_one_right ht.le hy
  rw [he, Measure.addHaar_smul_of_nonneg volume hr.le, finrank_euclideanSpace_fin]

def weight (k : ℕ) (p t : ℝ) : ℝ≥0∞ :=
  if 0 < 1-|t|^p then ENNReal.ofReal (((1-|t|^p)^p⁻¹)^k) else 0

def multiplier (k : ℕ) (p : ℝ) : ℝ := (∫⁻ t : ℝ, weight k p t).toReal

/-- The multiplier depends on the dimension and p, not the sublevel function. -/
theorem slice_factor {A : E k → ℝ} (hp : 0 < p)
    (hc : Continuous A) (hn : ∀ x, 0 ≤ A x)
    (hs : ∀ (r : ℝ), 0 < r → ∀ y, A (r • y) = r^p * A y)
    (hf : volume {x | A x ≤ 1} ≠ ⊤) :
    (volume {x : E (k+1) | A (dropLast x) + |x (Fin.last k)|^p ≤ 1}).toReal =
      multiplier k p * (volume {x | A x ≤ 1}).toReal := by
  let T := {u : ℝ × E k | A u.2 + |u.1|^p ≤ 1}
  have hT : MeasurableSet T := by
    have ht : Continuous (fun u : ℝ × E k => |u.1|^p) :=
      (Real.continuous_rpow_const hp.le).comp continuous_fst.abs
    exact (isClosed_le ((hc.comp continuous_snd).add ht) continuous_const).measurableSet
  have hne (a : ℝ) : ∀ᵐ t : ℝ, t ≠ a := by
    rw [ae_iff]
    simp
  have hcyl : ∀ᵐ t : ℝ, volume (Prod.mk t ⁻¹' T) = weight k p t * volume {x | A x ≤ 1} := by
    filter_upwards [hne 1, hne (-1)] with t ht ht'
    have hne₁ : 1-|t|^p ≠ 0 := by
      intro he
      have h₁ : |t|^p = (1:ℝ)^p := by rw [Real.one_rpow]; linarith
      have ha : |t| = 1 := le_antisymm
        ((Real.rpow_le_rpow_iff (abs_nonneg _) zero_le_one hp).mp h₁.le)
        ((Real.rpow_le_rpow_iff zero_le_one (abs_nonneg _) hp).mp h₁.ge)
      exact (abs_eq zero_le_one).mp ha |>.elim ht ht'
    have he : Prod.mk t ⁻¹' T = {x | A x ≤ 1-|t|^p} := by
      ext y
      change A y + |t|^p ≤ 1 ↔ A y ≤ 1-|t|^p
      exact le_sub_iff_add_le.symm
    rw [he, weight]
    split
    · rename_i hpos
      exact sublevel hp hs hpos
    · rename_i hneg
      have hc₀ : {x | A x ≤ 1-|t|^p} = ∅ := by
        ext x
        simp only [mem_setOf_eq, notMem_empty, iff_false]
        exact not_le.mpr ((lt_of_le_of_ne (le_of_not_gt hneg) hne₁).trans_le (hn x))
      rw [hc₀, measure_empty, zero_mul]
  change (volume ((fun x : E (k+1) => (x (Fin.last k), dropLast x)) ⁻¹' T)).toReal = _
  rw [(split_preserving k).measure_preimage hT.nullMeasurableSet,
    Measure.prod_apply hT, lintegral_congr_ae hcyl, lintegral_mul_const' _ _ hf,
    ENNReal.toReal_mul]
  rfl

def power (p : ℝ) (x : E n) : ℝ := ∑ i, |x i|^p

theorem power_nonneg (p : ℝ) (x : E n) : 0 ≤ power p x :=
  Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) p)

theorem power_scale (p : ℝ) {r : ℝ} (hr : 0 < r) (x : E n) :
    power p (r • x) = r^p * power p x := by
  unfold power
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change |r*x i|^p = _
  rw [abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _)]

theorem power_split (p : ℝ) (x : E (n+1)) :
    power p x = power p (dropLast x) + |x (Fin.last n)|^p := by
  unfold power
  rw [Fin.sum_univ_castSucc]
  rfl

theorem ball_factor (k : ℕ) (hp : 0 < p) :
    (volume (ballP (k+1) p)).toReal =
      multiplier k p * (volume (ballP k p)).toReal := by
  have hf : volume (ballP k p) ≠ ⊤ := by
    intro he
    have h := ballVolume_pos k hp
    rw [he, ENNReal.toReal_top] at h
    exact lt_irrefl _ h
  have hs : ballP (k+1) p =
      {x : E (k+1) | power p (dropLast x) + |x (Fin.last k)|^p ≤ 1} := by
    ext x
    change power p x ≤ 1 ↔ _
    rw [power_split]
    rfl
  rw [hs]
  exact slice_factor (A := power p) hp (power_cont k hp) (power_nonneg p)
    (fun _ hr x => power_scale p hr x) hf

theorem section_factor (hp : 0 < p) (ha : a ≠ 0) :
    sectionVol p (snoc a 0) = multiplier (n-1) p * sectionVol p a := by
  obtain ⟨e⟩ := plane_coords ha
  let A := fun x : E (n-1) => power p (e x : E n)
  have h₀ : volume {x | A x ≤ 1} = volume (slice p a) :=
    measure_change e.toMeasurableEquiv e.measurePreserving (slice p a)
  have hf : volume {x | A x ≤ 1} ≠ ⊤ := by
    rw [h₀]
    exact (slice_compact hp a).measure_lt_top.ne
  have hc : Continuous A :=
    (power_cont n hp).comp (continuous_subtype_val.comp e.continuous)
  have hs (r : ℝ) (hr : 0 < r) (x : E (n-1)) : A (r • x) = r^p * A x := by
    unfold A
    rw [map_smul]
    exact power_scale p hr _
  let g := liftCoords e
  have h₁ : g.toMeasurableEquiv ⁻¹' slice p (snoc a 0) =
      {x : E (n-1+1) | A (dropLast x) + |x (Fin.last (n-1))|^p ≤ 1} := by
    ext x
    change power p (snoc (e (dropLast x) : E n) (x (Fin.last (n-1)))) ≤ 1 ↔ _
    rw [power_split, drop_snoc, snoc_last]
    rfl
  change (volume (slice p (snoc a 0))).toReal = multiplier (n-1) p * (volume (slice p a)).toReal
  rw [← measure_change g.toMeasurableEquiv g.measurePreserving (slice p (snoc a 0)), h₁,
    slice_factor hp hc (fun x => power_nonneg p _) hs hf, h₀]

open Layers Introduction SmoothVolume

theorem omit_snoc {x : E (n+1)} (i : Fin (n+1)) :
    omitCoord (snoc x 0) i.castSucc =
    Fin.snoc (α := fun _ => ℝ) (omitCoord x i) 0 := by
  funext k
  cases k using Fin.lastCases with
  | last =>
    have h₀ : (Fin.last (n+1)) ≠ (0 : Fin (n+2)) := by simp
    have h₁ : (Fin.last (n+1)) ≠ i.castSucc := Ne.symm (Fin.castSucc_ne_last i)
    rw [Fin.snoc_last,omitCoord,Fin.succ_last,Equiv.swap_apply_def,if_neg h₀,if_neg h₁,snoc_last]
  | cast j =>
    have he : Equiv.swap (0 : Fin (n+2)) i.castSucc j.castSucc.succ =
        (Equiv.swap (0 : Fin (n+1)) i j.succ).castSucc := by
      rw [Equiv.swap_apply_def,Equiv.swap_apply_def,if_neg (Fin.succ_ne_zero _),
        if_neg (Fin.succ_ne_zero _),← Fin.castSucc_succ]
      by_cases h : j.succ = i
      · rw [if_pos (congrArg Fin.castSucc h),if_pos h]; rfl
      · rw [if_neg (mt Fin.castSucc_inj.mp h),if_neg h]
    rw [Fin.snoc_castSucc,omitCoord,he,snoc_at]
    rfl

theorem pad_unit {x : E (n+1)} (hp : 2 < p) (hx : ‖x‖ = 1) :
    A p (snoc x 0) = A p x := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    have he : x = 0 := by ext i; exact h i
    simp [he] at hx
  have hs : ‖snoc x 0‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [snoc_norm,hx]
    norm_num
  have hc : 2 * Overlap.J p ≠ 0 :=
    fun h => (c_pos hp).ne' (by rw [c,h,inv_zero])
  apply (div_left_inj' hc).mp
  have hv (w : Fin n → ℝ) :
      remainder p (Fin.snoc (α := fun _ => ℝ) w 0) = remainder p (Fin.cons 0 w) := by
    rw [Fin.snoc_eq_cons_rotate]
    exact remainder_perm hp (Fin.cons 0 w) (finRotate (n+1))
  rw [(density_identity hp hx hi).1,
    (density_identity hp hs (show snoc x 0 i.castSucc ≠ 0 by simpa using hi)).1,
    phi,phi,snoc_at,omit_snoc,hv,offset_cons hp _ _ _ (f_cont hp _).measurable (f_norm hp (abs_pos.mpr hi)),
    Layers.plus]
  simp only [zero_mul,add_zero,integral_mul_const,f_mass hp,one_mul]

/-- The added coefficient contributes zero to the conditioned sum. -/
theorem normalized (hp : 2 < p) (ha : a ≠ 0) :
    sectionVol p (snoc a 0) / scale (n+1) p = sectionVol p a / scale n p := by
  cases n with
  | zero => exact (ha (by ext i; exact Fin.elim0 i)).elim
  | succ n =>
    have hs : snoc a 0 ≠ 0 := by
      intro he
      apply ha
      ext i
      simpa only [snoc_at] using congrArg (fun x : E (n+2) => x i.castSucc) he
    have he : unitDir (snoc a 0) = snoc (unitDir a) 0 := by
      have hh : ‖snoc a 0‖ = ‖a‖ := by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [snoc_norm]
        ring
      ext i
      cases i using Fin.lastCases <;> simp [unitDir,hh]
    have h := pad_unit hp (unit_norm ha)
    rw [← he,normalization hp,normalization hp,unit_volume hs,unit_volume ha] at h
    exact mul_right_cancel₀ (G_pos hp).ne' h
theorem snoc_diag {m : ℕ} (hm : m ≤ n) :
    snoc (diag n m) 0 = diag (n+1) m := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [snoc_last]
    simp [diag, not_lt.mpr hm]
  · rw [snoc_at]
    simp [diag]

/-- This is the padding identity used for strict growth in dimension. -/
theorem diag_next (hn : 3 ≤ n) (hp : 2 < p) :
    sectionVol p (diag (n+1) n) / scale (n+1) p = W n (1/p) := by
  have h : ‖diag n n‖ = 1 := by
    simpa only [arc_one] using arc_unit (show 2 ≤ n by omega) zero_le_one
  have hne : diag n n ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)
  rw [← snoc_diag le_rfl, normalized hp hne, diagonal_identity]

/-- Repeated padding gives the same identity in every larger dimension. -/
theorem diag_padding (hk : 2 ≤ k) (hkn : k ≤ n) (hp : 2 < p) :
    sectionVol p (diag n k) / scale n p = W k (1/p) := by
  induction n, hkn using Nat.le_induction with
  | base => exact (diagonal_identity k p).symm
  | succ n hn ih =>
    have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hne : diag n k ≠ 0 := by
      let i : Fin n := ⟨0, by omega⟩
      have hi : i.val < k := by change 0 < k; omega
      intro he
      have hx : diag n k i = 0 := congrArg (fun a : E n => a i) he
      simp only [diag, PiLp.toLp_apply, if_pos hi] at hx
      exact (by positivity : (0:ℝ) < 1/√(k:ℝ)).ne' hx
    rw [← snoc_diag hn, normalized hp hne, ih]


end AppendZero
end Lp
end

