/-
  Maximal central hyperplane sections of ℓ_p balls
  定义与一般引理。有关解析结论在 MainTheorem 的 all_inputs 中统一证明。
-/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Semicontinuous
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-! ## 01 · 欧氏体积、法向量与对称性 -/
/-! The geometric objects of §§1–3. Volume on the kernel uses the inherited
Euclidean metric. Coordinates in Lean start at 0. -/
noncomputable section
open MeasureTheory Set Real
open scoped BigOperators RealInnerProductSpace
namespace Lp

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def ballP (n : ℕ) (p : ℝ) : Set (E n) :=
  {x | ∑ i, |x i| ^ p ≤ 1}

def plane (a : E n) : Submodule ℝ (E n) where
  carrier := {x | ⟪a, x⟫ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ⟪a, x⟫ = 0 at hx
    change ⟪a, y⟫ = 0 at hy
    change ⟪a, x + y⟫ = 0
    rw [inner_add_right, hx, hy, zero_add]
  smul_mem' := by
    intro c x hx
    change ⟪a, x⟫ = 0 at hx
    change ⟪a, c • x⟫ = 0
    rw [inner_smul_right, hx, mul_zero]

def sectionVol (p : ℝ) (a : E n) : ℝ :=
  (volume {x : plane a | (x : E n) ∈ ballP n p}).toReal

def diag (n k : ℕ) : E n :=
  WithLp.toLp 2 (fun i : Fin n => if i.val < k then 1 / √(k : ℝ) else 0)

def arc (n : ℕ) (s : ℝ) : E n :=
  WithLp.toLp 2 (fun i : Fin n =>
    (if i.val < 2 then 1 else √s) / √(2 + ((n : ℝ) - 2) * s))

def Orbit (a b : E n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i, |a (σ i)| = |b i|

def Maximizes (p : ℝ) (a : E n) : Prop :=
  ‖a‖ = 1 ∧ ∀ b : E n, ‖b‖ = 1 → sectionVol p b ≤ sectionVol p a

theorem orbit_refl (a : E n) : Orbit a a := ⟨Equiv.refl _, fun _ => rfl⟩

theorem norm_sq (a : E n) : ‖a‖ ^ 2 = ∑ i, (a i) ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

theorem Orbit.norm_eq {a b : E n} (h : Orbit a b) : ‖a‖ = ‖b‖ := by
  obtain ⟨σ,hσ⟩ := h
  have he : ‖a‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [norm_sq, norm_sq, ← Equiv.sum_comp σ (fun i => (a i)^2)]
    exact Finset.sum_congr rfl fun i _ => by rw [← sq_abs, hσ, sq_abs]
  nlinarith [norm_nonneg a, norm_nonneg b]

private def signedMap (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ)
    (hs : ∀ i, |s i| = 1) : E n ≃ₗᵢ[ℝ] E n where
  toFun x := WithLp.toLp 2 fun i => s i * x (σ i)
  invFun x := WithLp.toLp 2 fun i => s (σ.symm i) * x (σ.symm i)
  left_inv x := by
    ext i
    simp only [PiLp.toLp_apply, ← mul_assoc, ← sq]
    rw [← sq_abs, hs, one_pow, one_mul]
    exact congrArg (fun j => x j) (σ.apply_symm_apply i)
  right_inv x := by
    ext i
    simp only [PiLp.toLp_apply, Equiv.symm_apply_apply, ← mul_assoc, ← sq]
    rw [← sq_abs, hs, one_pow, one_mul]
    exact congrArg (fun j => x j) (σ.symm_apply_apply i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [← Equiv.sum_comp σ (fun i => ‖x i‖ ^ 2)]
    simp [Real.norm_eq_abs, hs]

def planeMap (e : E n ≃ₗᵢ[ℝ] E n) (a : E n) :
    plane a ≃ₗᵢ[ℝ] plane (e a) where
  toFun x := ⟨e x, by
    change ⟪e a, e (x : E n)⟫ = 0
    rw [e.inner_map_map]
    exact x.property⟩
  invFun y := ⟨e.symm y, by
    change ⟪a, e.symm (y : E n)⟫ = 0
    rw [← e.inner_map_map, e.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_add' x y := Subtype.ext (e.map_add x y)
  map_smul' c x := Subtype.ext (e.map_smul c x)
  norm_map' x := e.norm_map x

theorem Orbit.volume_eq {a b : E n} (h : Orbit a b) (p : ℝ) :
    sectionVol p a = sectionVol p b := by
  classical
  obtain ⟨σ,hσ⟩ := h
  let s : Fin n → ℝ := fun i => if a (σ i) = b i then 1 else -1
  have hs : ∀ i, |s i| = 1 := by intro i; unfold s; split <;> simp
  let e := signedMap σ s hs
  have he : e a = b := by
    ext i
    change s i * a (σ i) = b i
    rcases abs_eq_abs.mp (hσ i) with hi|hi
    · simp [s, hi]
    · unfold s; split
      · rename_i h'; rw [one_mul, h']
      · rw [hi]; ring
  have hball (x : E n) : e x ∈ ballP n p ↔ x ∈ ballP n p := by
    change (∑ i, |s i * x (σ i)| ^ p) ≤ 1 ↔ (∑ i, |x i| ^ p) ≤ 1
    simp only [abs_mul, hs, one_mul]
    rw [Equiv.sum_comp σ (fun i => |x i| ^ p)]
  rw [← he]
  let f := planeMap e a
  let T := {x : plane (e a) | (x : E n) ∈ ballP n p}
  have hp : f.toMeasurableEquiv ⁻¹' T = {x : plane a | (x : E n) ∈ ballP n p} := by
    ext x
    exact hball x
  unfold sectionVol
  rw [← hp, ← f.toMeasurableEquiv.measurableEmbedding.map_apply,
    LinearIsometryEquiv.coe_toMeasurableEquiv, f.measurePreserving.map_eq]

@[simp] theorem arc_zero (n : ℕ) : arc n 0 = diag n 2 := by
  ext i
  by_cases hi : i.val < 2 <;> simp [arc, diag, hi]

@[simp] theorem arc_one (n : ℕ) : arc n 1 = diag n n := by
  ext i
  simp [arc, diag]

theorem sum_two (hn : 2 ≤ n) (u v : ℝ) :
    (∑ i : Fin n, if i.val < 2 then u else v) = 2*u + ((n : ℝ)-2)*v := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have key (i : Fin n) : (if i.val < 2 then u else v) =
      (if i = i₀ then u - v else 0) + (if i = i₁ then u - v else 0) + v := by
    have a : i₀.val = 0 := rfl
    have b : i₁.val = 1 := rfl
    split_ifs <;> first | omega | ring
  simp_rw [key, Finset.sum_add_distrib]
  simp
  ring

theorem arc_unit (hn : 2 ≤ n) {s : ℝ} (hs : 0 ≤ s) : ‖arc n s‖ = 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < 2 + ((n : ℝ) - 2) * s := by
    have := mul_nonneg (sub_nonneg.mpr hn') hs; linarith
  have he : ‖arc n s‖ ^ 2 = 1 := by
    rw [norm_sq]
    simp only [arc, PiLp.toLp_apply, div_pow, Real.sq_sqrt hpos.le,
      apply_ite (fun t : ℝ => t ^ 2), one_pow, Real.sq_sqrt hs, ← Finset.sum_div]
    rw [sum_two hn, mul_one, div_self hpos.ne']
  nlinarith [norm_nonneg (arc n s)]

end Lp
end


/-! ## 02 · 截面体积的上半连续性与最大值存在性 -/
/-! Positivity, finiteness and attainment. We prove the upper
semicontinuity needed for Theorem 1.1 directly by reflecting nearby planes.
No density identity or boundary differentiation is used. -/
noncomputable section
open MeasureTheory Set Real Filter Topology
open scoped BigOperators RealInnerProductSpace ENNReal
namespace Lp
variable {n : ℕ} {p : ℝ}

theorem power_cont (n : ℕ) (hp : 0 < p) :
    Continuous (fun x : E n => ∑ i, |x i| ^ p) := by
  apply continuous_finset_sum
  intro i _
  exact (Real.continuous_rpow_const hp.le).comp (EuclideanSpace.proj i).continuous.abs

theorem ballClosed (n : ℕ) (hp : 0 < p) : IsClosed (ballP n p) :=
  isClosed_le (power_cont n hp) continuous_const

theorem ball_bound (hp : 0 < p) {x : E n} (hx : x ∈ ballP n p) : ‖x‖ ≤ √(n : ℝ) := by
  have hi (i : Fin n) : |x i| ≤ 1 := by
    have hle : |x i| ^ p ≤ 1 :=
      (Finset.single_le_sum (f := fun j => |x j| ^ p)
        (fun j _ => Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i)).trans hx
    by_contra! hi
    exact (Real.one_lt_rpow hi hp).not_ge hle
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  rw [norm_sq]
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => by rw [← sq_abs]; nlinarith [hi i, abs_nonneg (x i)]
    _ = _ := by simp

theorem ballVolume_pos (n : ℕ) (hp : 0 < p) : 0 < (volume (ballP n p)).toReal := by
  have hc : IsCompact (ballP n p) := by
    apply (isCompact_closedBall (0 : E n) (√(n : ℝ))).of_isClosed_subset (ballClosed n hp)
    intro x hx
    simpa [Metric.mem_closedBall] using ball_bound hp hx
  let U := {x : E n | ∑ i, |x i| ^ p < 1}
  have hopen : IsOpen U := isOpen_lt (power_cont n hp) continuous_const
  have hne : U.Nonempty := ⟨0, by simp [U, Real.zero_rpow hp.ne']⟩
  have hpos : 0 < volume (ballP n p) :=
    (hopen.measure_pos volume hne).trans_le (measure_mono (show U ⊆ ballP n p by intro x hx; exact (show (∑ i, |x i| ^ p) < 1 from hx).le))
  exact ENNReal.toReal_pos hpos.ne' hc.measure_lt_top.ne

def slice (p : ℝ) (a : E n) : Set (plane a) := {x | (x : E n) ∈ ballP n p}

theorem slice_compact (hp : 0 < p) (a : E n) : IsCompact (slice p a) := by
  apply (isCompact_closedBall (0 : plane a) (√(n : ℝ))).of_isClosed_subset
    ((ballClosed n hp).preimage continuous_subtype_val)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ball_bound hp hx

def flipPlane (a b : E n) := Submodule.reflection (ℝ ∙ (a + b))

theorem flip_normal {a b : E n} (h : ‖a‖ = ‖b‖) : flipPlane a b a = b := by
  have he := Submodule.reflection_sub (v := a) (w := -b) (by rw [norm_neg, h])
  rw [sub_neg_eq_add, Submodule.reflection_orthogonal_apply] at he
  exact neg_injective he

theorem flip_cont {a : E n} (ha : ‖a‖ = 1) (x : plane a) :
    ContinuousAt (fun z : E n × plane a => flipPlane a z.1 z.2) (a,x) := by
  have hne : a + a ≠ 0 := by
    rw [← two_smul ℝ]
    exact smul_ne_zero two_ne_zero (norm_ne_zero_iff.mp (by rw [ha]; norm_num))
  simp only [flipPlane, Submodule.reflection_singleton_apply, two_smul]
  have hh : ContinuousAt (fun z : E n × plane a => a + z.1) (a,x) :=
    (continuous_const.add continuous_fst).continuousAt
  have hv : ContinuousAt (fun z : E n × plane a => (z.2 : E n)) (a,x) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
  have h := ((hh.inner hv).div (hh.norm.pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))).smul hh
  exact (h.add h).sub hv

theorem move_volume (e : E n ≃ₗᵢ[ℝ] E n) (a : E n) (p : ℝ) :
    sectionVol p (e a) =
      (volume {x : plane a | e x ∈ ballP n p}).toReal := by
  let f := planeMap e a
  have hp : f.toMeasurableEquiv ⁻¹' slice p (e a) =
      {x : plane a | e x ∈ ballP n p} := rfl
  rw [← hp, ← f.toMeasurableEquiv.measurableEmbedding.map_apply,
    LinearIsometryEquiv.coe_toMeasurableEquiv, f.measurePreserving.map_eq]
  rfl

theorem volume_upper (n : ℕ) (hp : 0 < p) :
    UpperSemicontinuousOn (fun a : E n => sectionVol p a) (Metric.sphere 0 1) := by
  intro a ha t ht
  rw [Metric.mem_sphere, dist_zero_right] at ha
  have hfin : volume (slice p a) ≠ ∞ := (slice_compact hp a).measure_lt_top.ne
  obtain ⟨U,hU,hopen,hvol⟩ := (slice p a).exists_isOpen_lt_of_lt (μ := volume)
    (ENNReal.ofReal t) ((ENNReal.lt_ofReal_iff_toReal_lt hfin).2 ht)
  have hnear : ∀ᶠ b in 𝓝 a, ∀ x ∈ Metric.closedBall (0 : plane a) (√(n : ℝ)),
      flipPlane a b x ∈ ballP n p → x ∈ U := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro x _
    by_cases hx : x ∈ U
    · filter_upwards [continuous_snd.continuousAt (hopen.mem_nhds hx)] with z hz
      exact fun _ => hz
    have hout : flipPlane a a x ∈ (ballP n p)ᶜ := by
      have hax : ⟪a,(x : E n)⟫ = 0 := x.property
      have he : flipPlane a a x = -(x : E n) := by
        simp [flipPlane, Submodule.reflection_singleton_apply, inner_add_left, hax]
      rw [he]
      intro hneg
      apply hx
      apply hU
      simpa [slice, ballP] using hneg
    filter_upwards [flip_cont ha x ((ballClosed n hp).isOpen_compl.mem_nhds hout)] with z hz
    exact fun h => False.elim (hz h)
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with b hb hb'
  rw [Metric.mem_sphere, dist_zero_right] at hb'
  change sectionVol p b < t
  have he := move_volume (flipPlane a b) a p
  rw [flip_normal (ha.trans hb'.symm)] at he
  rw [he]
  apply ENNReal.toReal_lt_of_lt_ofReal
  refine lt_of_le_of_lt (measure_mono ?_) hvol
  intro x hx
  apply hb x _ hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := ball_bound (x := flipPlane a b x) hp hx
  rw [LinearIsometryEquiv.norm_map] at h
  exact h

end Lp
end


/-! ## 03 · 坐标平面对角截面的体积 -/
/-! §2. Direct computation of the coordinate-plane diagonal by an
isometric parametrization followed by a one-coordinate change of scale. -/
noncomputable section
open MeasureTheory Set Real
open scoped RealInnerProductSpace
namespace Lp
variable {m : ℕ}

def splitPair (x : E (m+1)) : E (m+2) := WithLp.toLp 2
  (Fin.cons (x 0 / √2) (Fin.cons (-(x 0 / √2)) (fun i : Fin m => x i.succ)))

theorem perp_iff (x : E (m+2)) :
    x ∈ plane (diag (m+2) 2) ↔ x (Fin.succ 0) = - x 0 := by
  change ⟪diag (m+2) 2, x⟫ = 0 ↔ _
  rw [PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [diag, RCLike.inner_apply, Fin.succ, show ∀ i : ℕ, ¬ i+1+1 < 2 by intro i; omega]
  constructor <;> intro h <;> field_simp at * <;> linarith

theorem splitPair_norm (x : E (m+1)) : ‖splitPair x‖ = ‖x‖ := by
  have he : ‖splitPair x‖^2 = ‖x‖^2 := by
    rw [norm_sq, norm_sq, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [splitPair, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    ring
  nlinarith [norm_nonneg x, norm_nonneg (splitPair x)]

def pairIso (m : ℕ) : E (m+1) ≃ₗᵢ[ℝ] plane (diag (m+2) 2) where
  toFun x := ⟨splitPair x, (perp_iff _).mpr (by simp [splitPair])⟩
  invFun y := WithLp.toLp 2 (Fin.cons ((y : E (m+2)) 0 * √2)
    (fun i : Fin m => (y : E (m+2)) i.succ.succ))
  left_inv x := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [splitPair]
  right_inv y := by
    apply Subtype.ext
    ext i
    have hy := (perp_iff _).mp y.property
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;>
      simp [splitPair]
    simpa using hy.symm
  map_add' x y := by
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;>
      simp [splitPair] <;> ring
  map_smul' c x := by
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;>
      simp [splitPair] <;> ring
  norm_map' x := splitPair_norm x

def stretch (m : ℕ) (c : ℝ) : (Fin (m+1) → ℝ) →ₗ[ℝ] (Fin (m+1) → ℝ) :=
  Matrix.toLin' (Matrix.diagonal (fun i => if i = 0 then c else 1))

theorem stretch_det (m : ℕ) (c : ℝ) : LinearMap.det (stretch m c) = c := by
  simp [stretch, LinearMap.det_toLin', Matrix.det_diagonal]

theorem stretch_apply (m : ℕ) (c : ℝ) (x : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    stretch m c x i = (if i = 0 then c else 1) * x i := by
  rw [stretch, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

def factor (p : ℝ) := (2:ℝ) ^ (1 / p) / √2

theorem factor_pos (p : ℝ) : 0 < factor p := by unfold factor; positivity

theorem split_power {p : ℝ} (hp : 0 < p) (u : ℝ) :
    |factor p * u| ^ p = |u / √2| ^ p + |u / √2| ^ p := by
  have h : factor p * u = (2 : ℝ) ^ (1 / p) * (u / √2) := by unfold factor; ring
  rw [h, abs_mul, abs_of_pos (show 0 < (2:ℝ) ^ (1/p) by positivity),
    Real.mul_rpow (by positivity) (abs_nonneg _), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one, two_mul]

theorem pair_condition {p : ℝ} (hp : 0 < p) (x : E (m+1)) :
    splitPair x ∈ ballP (m+2) p ↔
      WithLp.toLp 2 (stretch m (factor p) (WithLp.ofLp x)) ∈ ballP (m+1) p := by
  unfold ballP
  simp only [mem_setOf_eq]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [splitPair, stretch_apply, -abs_mul, split_power hp, add_assoc]

theorem measure_change {X Y : Type*} [MeasureSpace X] [MeasureSpace Y] (e : X ≃ᵐ Y)
    (he : MeasurePreserving e) (T : Set Y) : volume (e ⁻¹' T) = volume T := by
  rw [← e.measurableEmbedding.map_apply, he.map_eq]

theorem pair_volume (m : ℕ) {p : ℝ} (hp : 0 < p) :
    sectionVol p (diag (m+2) 2) = (factor p)⁻¹ * (volume (ballP (m+1) p)).toReal := by
  let e := EuclideanSpace.measurableEquiv (Fin (m+1))
  have he : MeasurePreserving e := EuclideanSpace.volume_preserving_measurableEquiv _
  let f := (pairIso m).toMeasurableEquiv
  have hf : MeasurePreserving f := (pairIso m).measurePreserving
  let T := e.symm ⁻¹' ballP (m+1) p
  let U := {x : plane (diag (m+2) 2) | (x : E (m+2)) ∈ ballP (m+2) p}
  have hset : f ⁻¹' U = e ⁻¹' (stretch m (factor p) ⁻¹' T) := by
    ext x
    exact pair_condition hp x
  have hdet : LinearMap.det (stretch m (factor p)) ≠ 0 := by
    rw [stretch_det]; exact (factor_pos _).ne'
  change (volume U).toReal = _
  rw [← measure_change f hf U, hset, measure_change e he,
      Measure.addHaar_preimage_linearMap volume hdet, stretch_det, abs_of_pos (inv_pos.mpr (factor_pos p))]
  unfold T
  rw [measure_change e.symm he.symm, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (inv_pos.mpr (factor_pos p)).le]

end Lp
end


noncomputable section
open Module MeasureTheory Set Real
open scoped RealInnerProductSpace
namespace Lp.AppendZero
variable {n : ℕ} {a : E n}
theorem plane_dim (ha : a ≠ 0) : finrank ℝ (plane a) = n-1 := by
  have he : plane a = (ℝ ∙ a)ᗮ := by
    ext x
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.symm
  have hdim := (ℝ ∙ a).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton ha, ← he, finrank_euclideanSpace_fin] at hdim
  omega

/-- An orthonormal parametrization obtained from a basis of the plane. -/
theorem plane_coords (ha : a ≠ 0) :
    Nonempty (E (n-1) ≃ₗᵢ[ℝ] plane a) := by
  rw [← plane_dim ha]
  exact ⟨(stdOrthonormalBasis ℝ (plane a)).repr.symm⟩

end Lp.AppendZero
end
/-! # The planar chord formula, including the equality case -/
noncomputable section
open MeasureTheory Set Real Module
open scoped RealInnerProductSpace
namespace Lp.Planar
variable {p : ℝ} {a : E 2}

theorem unit_squares (ha : ‖a‖ = 1) : a 0 ^ 2 + a 1 ^ 2 = 1 := by
  rw [← Fin.sum_univ_two (fun i => (a i)^2), ← norm_sq,ha,one_pow]

/-- The oriented unit vector parallel to the central chord. -/
def tangent (a : E 2) : E 2 := WithLp.toLp 2 ![a 1, -a 0]

theorem tangent_unit (ha : ‖a‖ = 1) : ‖tangent a‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa [norm_sq,Fin.sum_univ_two,tangent,add_comm] using unit_squares ha

theorem parallel_iff (ha : ‖a‖ = 1) (x : E 2) :
    x ∈ plane a ↔ ∃ t : ℝ, x = t • tangent a := by
  change ⟪a,x⟫ = 0 ↔ _
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp only [RCLike.inner_apply,conj_trivial]
  constructor
  · intro hx
    refine ⟨x 0 * a 1 - x 1 * a 0, ?_⟩
    ext i
    fin_cases i <;> simp [tangent]
    · linear_combination a 0 * hx - x 0 * unit_squares ha
    · linear_combination a 1 * hx - x 1 * unit_squares ha
  · rintro ⟨t,rfl⟩
    simp [tangent]
    ring

private theorem power_on_line (ha : ‖a‖ = 1) (x : E 2) (hx : x ∈ plane a) (p : ℝ) :
    (∑ i, |x i|^p) = (|a 0|^p + |a 1|^p)*‖x‖^p := by
  obtain ⟨t,rfl⟩ := (parallel_iff ha x).mp hx
  rw [norm_smul,tangent_unit ha,Real.norm_eq_abs,mul_one,Fin.sum_univ_two]
  simp [tangent,abs_mul,mul_rpow (abs_nonneg _) (abs_nonneg _)]
  ring

def gauge (p : ℝ) (a : E 2) := (|a 0|^p + |a 1|^p)^(1/p)

theorem gauge_pos (ha : ‖a‖ = 1) (p : ℝ) : 0 < gauge p a := by
  unfold gauge
  have h := unit_squares ha
  by_cases he : a 0 = 0
  · have he' : a 1 ≠ 0 := fun e => by rw [he,e] at h; norm_num at h
    have := abs_pos.mpr he'
    positivity
  have := abs_pos.mpr he
  positivity

theorem gauge_power (hp : 0 < p) (a : E 2) :
    gauge p a ^ p = |a 0|^p + |a 1|^p := by
  rw [gauge, ← rpow_mul (by positivity),one_div_mul_cancel hp.ne',rpow_one]

private theorem iso_real : Nonempty (ℝ ≃ₗᵢ[ℝ] E 1) := by
  rw [← finrank_self ℝ]
  exact ⟨(stdOrthonormalBasis ℝ ℝ).repr⟩

private theorem chord_preimage (hp : 0 < p) (ha : ‖a‖ = 1)
    (e : ℝ ≃ₗᵢ[ℝ] plane a) :
    e.toMeasurableEquiv ⁻¹' slice p a = Icc (-(1/gauge p a)) (1/gauge p a) := by
  ext t
  change (∑ i, |(e t : E 2) i|^p) ≤ 1 ↔ _
  have hg := gauge_pos ha p
  have he : ‖(e t : E 2)‖ = |t| := (e.norm_map t).trans (Real.norm_eq_abs _)
  rw [power_on_line ha _ (e t).2,he,← gauge_power hp,
      ← mul_rpow hg.le (abs_nonneg _),← one_rpow p,
      rpow_le_rpow_iff (by positivity) zero_le_one hp,mem_Icc,← abs_le,le_div_iff₀ hg,mul_comm,one_rpow]

theorem length (hp : 0 < p) (ha : ‖a‖ = 1) :
    sectionVol p a = 2 / gauge p a := by
  obtain ⟨e⟩ := AppendZero.plane_coords (show a ≠ 0 from norm_ne_zero_iff.mp
    (by rw [ha]; exact one_ne_zero))
  obtain ⟨j⟩ := iso_real
  let f := j.trans e
  have hg := gauge_pos ha p
  change (volume (slice p a)).toReal = _
  rw [← measure_change f.toMeasurableEquiv f.measurePreserving _,chord_preimage hp ha,
    Real.volume_Icc,ENNReal.toReal_ofReal (by rw [sub_neg_eq_add]; positivity)]
  ring

theorem unit_diag : ‖diag 2 2‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq,Fin.sum_univ_two]
  have he (i : Fin 2) : diag 2 2 i = 1/√2 := by
    change (if i.val < 2 then 1/√(↑(2:ℕ):ℝ) else 0) = _
    rw [if_pos i.isLt,Nat.cast_ofNat]
  rw [he, he, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem diag_square (i : Fin 2) : (diag 2 2 i)^2 = 1/2 := by
  have hi := i.isLt
  change (if i.val < 2 then 1/√(↑(2:ℕ):ℝ) else 0)^2 = (1:ℝ)/2
  simp only [if_pos hi,Nat.cast_ofNat,div_pow,one_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem balanced (ha : ‖a‖ = 1) (he : (a 0)^2 = (a 1)^2) : Orbit a (diag 2 2) := by
  refine ⟨Equiv.refl _,fun i => ?_⟩
  apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs,sq_abs,diag_square,Equiv.refl_apply]
  have h := unit_squares ha
  fin_cases i <;> simp <;> linarith

theorem square_rpow (x p : ℝ) : (x^2)^(p/2) = |x|^p := by
  rw [← sq_abs x,← rpow_two,← Real.rpow_mul (abs_nonneg _),mul_div_cancel₀ _ two_ne_zero]

theorem gauge_strict (hp : 2 < p) (ha : ‖a‖ = 1) (he : ¬ Orbit a (diag 2 2)) :
    gauge p (diag 2 2) < gauge p a := by
  have hp' : 0 < p := by linarith
  have h := (strictConvexOn_rpow (by linarith : 1 < p/2)).2
    (show (a 0)^2 ∈ Ici (0:ℝ) from sq_nonneg (a 0))
    (show (a 1)^2 ∈ Ici (0:ℝ) from sq_nonneg (a 1))
    (fun h => he (balanced ha h)) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simp only [smul_eq_mul,← mul_add,unit_squares ha,mul_one] at h
  rw [← rpow_lt_rpow_iff (gauge_pos unit_diag p).le (gauge_pos ha p).le hp',
    gauge_power hp',gauge_power hp']
  simp_rw [← square_rpow,diag_square]
  linarith

theorem length_lt (hp : 2 < p) (ha : ‖a‖ = 1) (he : ¬ Orbit a (diag 2 2)) :
    sectionVol p a < sectionVol p (diag 2 2) := by
  rw [length (by linarith : 0 < p) ha,length (by linarith : 0 < p) unit_diag]
  exact div_lt_div_of_pos_left two_pos (gauge_pos unit_diag p) (gauge_strict hp ha he)

theorem diagonal_max (hp : 2 < p) : Maximizes p (diag 2 2) := by
  refine ⟨unit_diag,fun a ha => ?_⟩
  by_cases he : Orbit a (diag 2 2)
  · exact (he.volume_eq p).le
  exact (length_lt hp ha he).le

theorem planar_iff (hp : 2 < p) : Maximizes p a ↔ Orbit a (diag 2 2) := by
  constructor
  · intro h
    by_contra he
    exact (length_lt hp h.1 he).not_ge (h.2 _ unit_diag)
  intro h
  exact ⟨h.norm_eq.trans unit_diag,fun b hb =>
    ((diagonal_max hp).2 b hb).trans_eq (h.volume_eq p).symm⟩

theorem diag_length (hp : 0 < p) :
    sectionVol p (diag 2 2) = 2*√2/(2:ℝ)^(1/p) := by
  have he : gauge p (diag 2 2) = factor p := by
    apply (rpow_left_inj (gauge_pos unit_diag p).le (factor_pos p).le hp.ne').mp
    have hd (i : Fin 2) : |diag 2 2 i| = 1/√2 := by
      change |if i.val < 2 then 1/√(↑(2:ℕ):ℝ) else 0| = _
      rw [if_pos i.isLt,Nat.cast_ofNat,abs_of_pos (by positivity : 0 < (1:ℝ)/√2)]
    rw [gauge_power hp,hd,hd,factor,Real.div_rpow (by positivity) (by positivity),
      Real.div_rpow (by positivity) (by positivity),← rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      one_div_mul_cancel hp.ne',rpow_one,one_rpow]
    ring
  rw [length hp unit_diag,he,factor,div_div_eq_mul_div]

theorem sharp_length (hp : 2 < p) (ha : ‖a‖ = 1) :
    sectionVol p a ≤ 2*√2/(2:ℝ)^(1/p) ∧
    (sectionVol p a = 2*√2/(2:ℝ)^(1/p) ↔ |a 0| = |a 1|) := by
  rw [← diag_length (by linarith : 0 < p)]
  refine ⟨(diagonal_max hp).2 _ ha,?_,?_⟩
  · intro he
    have ho : Orbit a (diag 2 2) := (planar_iff hp).mp
      ⟨ha,fun b hb => ((diagonal_max hp).2 _ hb).trans_eq he.symm⟩
    obtain ⟨σ,hσ⟩ := ho
    have hs (i : Fin 2) : |a i|^2 = 1/2 := by
      have h := hσ (σ.symm i)
      rw [Equiv.apply_symm_apply] at h
      rw [h,sq_abs,diag_square]
    exact (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp ((hs 0).trans (hs 1).symm)
  intro he
  exact (balanced ha (by rw [← sq_abs,he,sq_abs])).volume_eq p

theorem unit_line_volume (hp : 0 < p) : (volume (ballP 1 p)).toReal = 2 := by
  obtain ⟨e⟩ := iso_real
  have he : e.toMeasurableEquiv ⁻¹' ballP 1 p = Icc (-(1:ℝ)) 1 := by
    ext t
    change (∑ i, |e t i| ^ p) ≤ 1 ↔ _
    have ha : |e t 0| = |t| := by
      apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
      have h := norm_sq (e t)
      rw [e.norm_map,Real.norm_eq_abs,Fin.sum_univ_one] at h
      rw [sq_abs,h]
    rw [Fin.sum_univ_one,ha,← one_rpow p, rpow_le_rpow_iff (abs_nonneg _) zero_le_one hp,
        one_rpow,mem_Icc,← abs_le]
  rw [← measure_change e.toMeasurableEquiv e.measurePreserving _, he,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
  norm_num
end Lp.Planar
end

/-! ## 04 · 从二坐标平均到弧形归约 -/
/-! §3. A specialization of the two-coordinate estimate suffices to classify
global extremizers. No regularity of the section function is used in this step. -/
noncomputable section
open Set Real
namespace Lp
variable {n : ℕ} {p : ℝ}

/-- The balancing path in squared coordinates. -/
def balance (a : E n) (i j : Fin n) (δ : ℝ) : E n :=
  WithLp.toLp 2 fun k =>
    if k = i then √((a i)^2 - δ) else if k = j then √((a j)^2 + δ) else a k

theorem balance_norm (a : E n) {i j : Fin n} (hij : i ≠ j) {δ : ℝ}
    (hl : 0 ≤ δ) (hu : δ ≤ (a i)^2) : ‖balance a i j δ‖ = ‖a‖ := by
  have key (k : Fin n) : (balance a i j δ k)^2 =
      (a k)^2 - (if k = i then δ else 0) + (if k = j then δ else 0) := by
    by_cases hi : k = i
    · subst k
      simp [balance, hij, Real.sq_sqrt (sub_nonneg.mpr hu)]
    by_cases hj : k = j
    · subst k
      simp [balance, hi, Real.sq_sqrt (add_nonneg (sq_nonneg (a j)) hl)]
    simp [balance, hi, hj]
  have hs : ‖balance a i j δ‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [norm_sq, norm_sq]
    simp_rw [key, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp
  nlinarith [norm_nonneg (balance a i j δ), norm_nonneg a]

/-- At the first drop in the tail, all earlier tail entries agree.
The preceding equal top pair and the constant plateau are exactly the
two patterns used in the proof of Proposition 3.2 (indices shifted by one). -/
def Eligible (a : E n) (i j : Fin n) : Prop :=
  j.val = i.val + 1 ∧
  (i.val = 0 ∨
    (2 ≤ i.val ∧ (∀ k l : Fin n, k.val < 2 → l.val < 2 → a k = a l) ∧
      ∀ k : Fin n, 2 ≤ k.val → k.val ≤ i.val → a k = a i))

/-- Open analytic obligation from Lemma 3.1. Only the full averaging
step is required here. This is a statement about actual section volumes. -/
def BalanceInput (n : ℕ) (p : ℝ) : Prop :=
  ∀ a : E n, ‖a‖ = 1 → (∀ i, 0 ≤ a i) → Antitone (fun i => a i) →
  ∀ i j, Eligible a i j → a j < a i →
    sectionVol p a < sectionVol p (balance a i j (((a i)^2 - (a j)^2) / 2))

theorem no_drop (h : BalanceInput n p) {a : E n} (ha : Maximizes p a)
    (hpos : ∀ i, 0 ≤ a i) (hdec : Antitone (fun i => a i))
    {i j : Fin n} (ij : Eligible a i j) : a i = a j := by
  have hij := ij.1
  have hle : i < j := by omega
  refine le_antisymm (le_of_not_gt ?_) (hdec hle.le)
  intro hlt
  have hδ : 0 ≤ ((a i)^2 - (a j)^2) / 2 := by nlinarith [hpos j]
  have hu : ((a i)^2 - (a j)^2) / 2 ≤ (a i)^2 := by nlinarith [sq_nonneg (a i), sq_nonneg (a j)]
  exact (h a ha.1 hpos hdec i j ij hlt).not_ge
    (ha.2 _ ((balance_norm a hle.ne hδ hu).trans ha.1))

theorem two_levels (hn : 3 ≤ n) (h : BalanceInput n p) {a : E n}
    (ha : Maximizes p a) (hpos : ∀ i, 0 ≤ a i) (hdec : Antitone (fun i => a i)) :
    ∃ u v : ℝ, 0 ≤ v ∧ v ≤ u ∧ ∀ k : Fin n, a k = if k.val < 2 then u else v := by
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  let z : Fin n := ⟨2, by omega⟩
  have hx : x.val = 0 := rfl
  have hy : y.val = 1 := rfl
  have hz : z.val = 2 := rfl
  have ht : a x = a y := no_drop h ha hpos hdec ⟨rfl, Or.inl rfl⟩
  have ht' (k : Fin n) (hk : k.val < 2) : a k = a x := by
    rcases (show k = x ∨ k = y by omega) with rfl|rfl
    · rfl
    · exact ht.symm
  have htail (r : ℕ) : ∀ k : Fin n, 2 ≤ k.val → k.val ≤ r → a k = a z := by
    induction r with
    | zero => intro k hk hk'; omega
    | succ r ih =>
      intro k hk hk'
      by_cases hkr : k.val ≤ r
      · exact ih k hk hkr
      by_cases hkz : k = z
      · rw [hkz]
      let i : Fin n := ⟨r, by omega⟩
      have hi : i.val = r := rfl
      have hi2 : 2 ≤ i.val := by omega
      have hie := ih i hi2 hi.le
      have hel : Eligible a i k := by
        refine ⟨by omega, Or.inr ⟨hi2, ?_, ?_⟩⟩
        · exact fun b c hb hc => (ht' b hb).trans (ht' c hc).symm
        · exact fun b hb hc => (ih b hb (hc.trans hi.le)).trans hie.symm
      exact (no_drop h ha hpos hdec hel).symm.trans hie
  refine ⟨a x, a z, hpos z, hdec (show x ≤ z by omega), ?_⟩
  intro k
  split
  · exact ht' k (by assumption)
  · exact htail k.val k (by omega) le_rfl

theorem vector_on_arc (hn : 3 ≤ n) {a : E n} (ha : ‖a‖ = 1)
    {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u)
    (hc : ∀ k : Fin n, a k = if k.val < 2 then u else v) :
    ∃ s ∈ Icc (0 : ℝ) 1, a = arc n s := by
  have hnorm : 2 * u^2 + ((n : ℝ) - 2) * v^2 = 1 := by
    rw [← sum_two (show 2 ≤ n by omega)]
    have he := norm_sq a
    rw [ha, one_pow] at he
    rw [he]
    apply Finset.sum_congr rfl
    intro i _
    rw [hc]
    split <;> rfl
  have hu : 0 < u := by
    by_contra! hu
    have : v = 0 := by linarith
    rw [this, show u = 0 by linarith] at hnorm
    norm_num at hnorm
  have hratio := div_nonneg hv hu.le
  have hrat := (div_le_one hu).2 hvu
  refine ⟨(v/u)^2, ⟨sq_nonneg _, by nlinarith⟩, ?_⟩
  have hden : 2 + ((n : ℝ) - 2) * (v/u)^2 = (1/u)^2 := by
    field_simp
    nlinarith only [hnorm]
  ext k
  rw [hc]
  simp only [arc, PiLp.toLp_apply, hden, Real.sqrt_sq hratio,
    Real.sqrt_sq (one_div_nonneg.mpr hu.le)]
  split <;> field_simp

theorem sorted_copy (a : E n) :
    ∃ b : E n, Orbit a b ∧ (∀ i, 0 ≤ b i) ∧ Antitone (fun i => b i) := by
  let g := fun i => -|a i|
  let σ := Tuple.sort g
  let b : E n := WithLp.toLp 2 fun i => |a (σ i)|
  refine ⟨b, ⟨σ, fun i => (abs_abs _).symm⟩, fun i => abs_nonneg _, ?_⟩
  intro i j hij
  exact neg_le_neg_iff.mp (Tuple.monotone_sort g hij)

/-- Global part of the shape reduction of Proposition 3.2. -/
theorem shape_global (hn : 3 ≤ n) (h : BalanceInput n p) {a : E n}
    (ha : Maximizes p a) : ∃ s ∈ Icc (0 : ℝ) 1, Orbit a (arc n s) := by
  obtain ⟨b, horb, hpos, hdec⟩ := sorted_copy a
  have hb : Maximizes p b := by
    refine ⟨horb.norm_eq.symm.trans ha.1, ?_⟩
    intro c hc
    exact (ha.2 c hc).trans_eq (horb.volume_eq p)
  obtain ⟨u,v,hv,hu,hc⟩ := two_levels hn h hb hpos hdec
  obtain ⟨s,hs,e⟩ := vector_on_arc hn hb.1 hv hu hc
  exact ⟨s,hs,e ▸ horb⟩

theorem max_exists (hn : 3 ≤ n)
    (hc : ContinuousOn (fun x : E n => sectionVol p x) (Metric.sphere 0 1)) :
    ∃ a : E n, Maximizes p a := by
  have hne : (Metric.sphere (0 : E n) 1).Nonempty := by
    refine ⟨arc n 0, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, arc_unit (by omega) le_rfl]
  obtain ⟨a,ha,h⟩ := (isCompact_sphere _ _).exists_isMaxOn hne hc
  refine ⟨a, ?_, ?_⟩
  · simpa only [Metric.mem_sphere, dist_zero_right] using ha
  · intro b hb
    exact h (show b ∈ Metric.sphere (0 : E n) 1 by simpa [Metric.mem_sphere] using hb)

end Lp
end


/-! ## 05 · 高维和三维的弧内排除 -/
section
/-!
# Sections 4 and 5. Exclusion of interior points on the arc

The hypotheses are grouped in `FourierData`, `OverlapData` and `IntegralData`.
They include analytic estimates that have not yet been deduced from the
section volume. Both arguments below work for arbitrary functions meeting
these explicit hypotheses.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Lp
namespace Arc

/-! ### Section 4. The shared interpolation coefficient -/

def fourth (m s : ℝ) := (2 + m * s ^ 2) / (2 + m * s) ^ 2

def coord (m θ s : ℝ) := 1 / (1 - (1 - 2 * θ) * fourth m s)

def weight (m θ s : ℝ) :=
  (coord m θ s - coord m θ 1) / (coord m θ 0 - coord m θ 1)

theorem fourth_strictAnti {m : ℝ} (hm : 0 < m) :
    StrictAntiOn (fourth m) (Icc 0 1) := by
  intro x hx y hy hxy
  have hx₀ := hx.1
  have hy₀ := hy.1
  have hx₁ := sub_pos.mpr (hxy.trans_le hy.2)
  have hy₁ := sub_nonneg.mpr hy.2
  have hdiff := sub_pos.mpr hxy
  unfold fourth
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  apply sub_pos.mp
  rw [show (2 + m * x ^ 2) * (2 + m * y) ^ 2 -
      (2 + m * y ^ 2) * (2 + m * x) ^ 2 =
      m * (y - x) * (4 * ((1 - x) + (1 - y)) +
      2 * m * (x * (1 - y) + y * (1 - x))) by ring]
  positivity

theorem coord_strictAnti {m θ : ℝ} (hm : 0 < m) (hθ : θ ∈ Ioo (0 : ℝ) (2/5)) :
    StrictAntiOn (coord m θ) (Icc 0 1) := by
  intro x hx y hy hxy
  have hγ : 0 < 1 - 2 * θ := by linarith [hθ.2]
  have h₀ : fourth m x ≤ 1 / 2 := by
    have hb := (fourth_strictAnti hm).antitoneOn
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩) hx hx.1
    norm_num [fourth] at hb ⊢
    exact hb
  apply one_div_lt_one_div_of_lt
  · linarith [mul_le_mul_of_nonneg_left h₀ hγ.le, hθ.1]
  · exact sub_lt_sub_left (mul_lt_mul_of_pos_left (fourth_strictAnti hm hx hy hxy) hγ) _

theorem weight_spec {m θ s : ℝ} (hm : 0 < m) (hθ : θ ∈ Ioo (0 : ℝ) (2/5))
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    weight m θ s ∈ Ioo (0 : ℝ) 1 ∧
    (1 - weight m θ s) * coord m θ 1 + weight m θ s * coord m θ 0 = coord m θ s := by
  have h := coord_strictAnti hm hθ
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have ha := h (left_mem_Icc.mpr zero_le_one) hs' hs.1
  have hb := h hs' (right_mem_Icc.mpr zero_le_one) hs.2
  have hden := sub_pos.mpr (hb.trans ha)
  unfold weight
  refine ⟨⟨div_pos (sub_pos.mpr hb) hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩
  field_simp
  ring

/-- The error budget used after the split at s = 1/3 in the proof of
the second chord estimate. -/
def budget (n : ℕ) (s : ℝ) : ℝ :=
  if n = 4 then (if s ≤ 1 / 3 then 0 else 1 / 9)
  else (if s ≤ 1 / 3 then s else 7 / 6 * s)

/-- The two estimates on the normalized tail, before adding their errors. -/
structure TailData (n : ℕ) (s a : ℝ) (R : ℝ → ℝ) (J : ℝ) : Prop where
  estimate : (1 / a) * (R s / R 0) - (1 / a - 1) * (R 1 / R 0) ≤ J + budget n s
  small : J < 1 - budget n s

theorem tail_chord_iff {a s : ℝ} {R : ℝ → ℝ} (ha : 0 < a) (hR : 0 < R 0) :
    R s < (1 - a) * R 1 + a * R 0 ↔
    (1 / a) * (R s / R 0) - (1 / a - 1) * (R 1 / R 0) < 1 := by
  field_simp
  constructor <;> intro h <;> linarith

theorem tail_chord {n : ℕ} {s a J : ℝ} {R : ℝ → ℝ} (ha : 0 < a) (hR : 0 < R 0)
    (h : TailData n s a R J) : R s < (1 - a) * R 1 + a * R 0 := by
  have he := h.estimate.trans_lt (show J + budget n s < 1 by linarith [h.small])
  exact (tail_chord_iff ha hR).mpr he

/-- A split into the main lobe P and the tail R. The function B is
the majorant I written in the z-coordinate. -/
structure FourierData (n : ℕ) (A : ℝ → ℝ) (m θ C : ℝ)
    (P R B J : ℝ → ℝ) : Prop where
  dim : m = (n : ℝ) - 2
  moment : θ ∈ Ioo (0 : ℝ) (2/5)
  norm_pos : 0 < C
  split : ∀ s ∈ Icc (0 : ℝ) 1, C * A s = P s + R s
  majorant : ∀ s ∈ Ioo (0 : ℝ) 1, P s ≤ B (coord m θ s)
  left : B (coord m θ 0) = P 0
  right : B (coord m θ 1) = P 1
  convex : StrictConvexOn ℝ (Icc (coord m θ 1) (coord m θ 0)) B
  tail_pos : 0 < R 0
  tail : ∀ s ∈ Ioo (0 : ℝ) 1, n = 4 ∨ s ≤ 1 / 2 → TailData n s (weight m θ s) R (J s)
  increase : 5 ≤ n → StrictMonoOn A (Icc (1 / 2 : ℝ) 1)

theorem two_chords {n : ℕ} {m θ C s : ℝ} {A P R B J : ℝ → ℝ}
    (hn : 4 ≤ n) (h : FourierData n A m θ C P R B J)
    (hs : s ∈ Ioo (0 : ℝ) 1) (hcase : n = 4 ∨ s ≤ 1 / 2) :
    ∃ a ∈ Ioo (0 : ℝ) 1, P s < (1 - a) * P 1 + a * P 0 ∧ R s < (1 - a) * R 1 + a * R 0 := by
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < m := by linarith [h.dim]
  obtain ⟨ha, he⟩ := weight_spec hm h.moment hs
  have hlt := coord_strictAnti hm h.moment
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  have hcv := h.convex.2 (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.ne
    (sub_pos.mpr ha.2) ha.1 (sub_add_cancel 1 _)
  simp only [smul_eq_mul, he, h.left, h.right] at hcv
  exact ⟨_, ha, (h.majorant s hs).trans_lt hcv, tail_chord ha.1 h.tail_pos (h.tail s hs hcase)⟩

theorem high_dim {n : ℕ} {m θ C s : ℝ} {A P R B J : ℝ → ℝ}
    (hn : 4 ≤ n) (h : FourierData n A m θ C P R B J)
    (hs : s ∈ Ioo (0 : ℝ) 1) : A s < max (A 0) (A 1) := by
  by_cases hc : n = 4 ∨ s ≤ 1 / 2
  · obtain ⟨a, ha, hp, hr⟩ := two_chords hn h hs hc
    have hA : A s < (1 - a) * A 1 + a * A 0 := by
      apply lt_of_mul_lt_mul_left _ h.norm_pos.le
      rw [h.split s ⟨hs.1.le, hs.2.le⟩, mul_add, mul_left_comm C, mul_left_comm C a,
        h.split 1 (right_mem_Icc.mpr zero_le_one), h.split 0 (left_mem_Icc.mpr zero_le_one)]
      linarith
    refine hA.trans_le ?_
    have h₀ := mul_le_mul_of_nonneg_left (le_max_left (A 0) (A 1)) ha.1.le
    have h₁ := mul_le_mul_of_nonneg_left (le_max_right (A 0) (A 1)) (sub_nonneg.mpr ha.2.le)
    linarith
  · have hn' : 5 ≤ n := by
      have hne : n ≠ 4 := fun he => hc (.inl he)
      omega
    have hs' : 1 / 2 < s := lt_of_not_ge fun hle => hc (.inr hle)
    exact (h.increase hn' ⟨hs'.le, hs.2.le⟩ (right_mem_Icc.mpr (hs'.trans hs.2).le)
      hs.2).trans_le (le_max_right _ _)

/-! ### Section 5. The shape of the positive set of U − V -/

private theorem second_eq_zero {f : ℝ → ℝ} {x : ℝ} (hm : IsLocalMin f x)
    (hM : IsLocalMax f x) : deriv (deriv f) x = 0 := by
  have h : f =ᶠ[𝓝 x] fun _ => f x := by
    have hl : ∀ᶠ y in 𝓝 x, f x ≤ f y := hm
    have hu : ∀ᶠ y in 𝓝 x, f y ≤ f x := hM
    exact (hl.and hu).mono (fun _ hy => le_antisymm hy.2 hy.1)
  simpa only [deriv_const'] using h.deriv.deriv_eq

/-- A local maximum cannot have a strictly positive second derivative.
The hypothesis of continuity suffices because the derivatives are total. -/
theorem no_max {f : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt f x)
    (hd : deriv f x = 0 → 0 < deriv (deriv f) x) : ¬ IsLocalMax f x := by
  intro h
  have hz := h.deriv_eq_zero
  exact (hd hz).ne' (second_eq_zero (isLocalMin_of_deriv_deriv_pos (hd hz) hz hc) h)

theorem no_min {f : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt f x)
    (hd : deriv f x = 0 → deriv (deriv f) x < 0) : ¬ IsLocalMin f x := by
  intro h
  have hz := h.deriv_eq_zero
  exact (hd hz).ne (second_eq_zero h (isLocalMax_of_deriv_deriv_neg (hd hz) hz hc))

theorem endpoint_max {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, deriv f x = 0 → 0 < deriv (deriv f) x)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : f s < max (f 0) (f 1) := by
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  have hle : f s ≤ f x := isMaxOn_iff.mp hm s ⟨hs.1.le, hs.2.le⟩
  have hn : ∀ y ∈ Ioo (0 : ℝ) 1, ¬ IsMaxOn f (Icc 0 1) y := by
    intro y hy h
    have hy' := Icc_mem_nhds hy.1 hy.2
    exact no_max (hc.continuousAt hy') (hd y hy) (h.isLocalMax hy')
  have hlt : f s < f x := by
    refine lt_of_le_of_ne hle ?_
    intro he
    exact hn s hs (isMaxOn_iff.mpr fun z hz => (isMaxOn_iff.mp hm z hz).trans_eq he.symm)
  rcases hx.1.eq_or_lt with h₀ | h₀
  · exact hlt.trans_le (by rw [← h₀]; exact le_max_left _ _)
  rcases hx.2.eq_or_lt with h₁ | h₁
  · exact hlt.trans_le (by rw [h₁]; exact le_max_right _ _)
  exact (hn x ⟨h₀, h₁⟩ hm).elim

/-- The differential comparison on (0,1), ratio estimate on [1,b)
and support information for U,V. -/
structure OverlapData (U V : ℝ → ℝ) (b : ℝ) : Prop where
  cutoff : 1 < b
  cont : ContinuousOn (fun x => U x - V x) (Ioi (0 : ℝ))
  pos : ∀ r : ℝ, 0 < r → 0 < V r
  vanish : ∀ r, b ≤ r → U r = 0
  ratio : StrictAntiOn (fun r => U r / V r) (Ico 1 b)
  critical : ∀ r ∈ Ioo (0 : ℝ) 1, deriv (fun x => U x - V x) r = 0 →
    deriv (deriv (fun x => U x - V x)) r < 0

theorem left_interval {U V : ℝ → ℝ} {b x y z : ℝ} (h : OverlapData U V b)
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hz : z ≤ 1)
    (h₁ : V x < U x) (h₂ : V z < U z) : V y < U y := by
  let D := fun r => U r - V r
  have hc : ContinuousOn D (Icc x z) := h.cont.mono fun _ hr => hx.trans_le hr.1
  obtain ⟨a, ha, hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (hxy.trans hyz).le) hc
  have hy : D a ≤ D y := isMinOn_iff.mp hm y ⟨hxy.le, hyz.le⟩
  apply sub_pos.mp
  change 0 < D y
  refine lt_of_lt_of_le ?_ hy
  rcases ha.1.eq_or_lt with h₀ | h₀
  · rw [← h₀]; exact sub_pos.mpr h₁
  rcases ha.2.eq_or_lt with h₃ | h₃
  · rw [h₃]; exact sub_pos.mpr h₂
  have hmem := Icc_mem_nhds h₀ h₃
  exact (no_min (hc.continuousAt hmem) (h.critical a ⟨hx.trans h₀, h₃.trans_le hz⟩)
    (hm.isLocalMin hmem)).elim

theorem right_interval {U V : ℝ → ℝ} {b y z : ℝ} (h : OverlapData U V b)
    (hy : 1 ≤ y) (hyz : y < z) (hz : V z < U z) : V y < U y := by
  have hy₀ := zero_lt_one.trans_le hy
  have hz₀ := hy₀.trans hyz
  have hzb : z < b := by
    by_contra! hle
    rw [h.vanish z hle] at hz
    exact (h.pos z hz₀).not_ge hz.le
  have hq : U z / V z < U y / V y :=
    h.ratio ⟨hy, hyz.trans hzb⟩ ⟨hy.trans hyz.le, hzb⟩ hyz
  exact (one_lt_div (h.pos y hy₀)).mp (((one_lt_div (h.pos z hz₀)).mpr hz).trans hq)

theorem positive_interval {U V : ℝ → ℝ} {b x y z : ℝ} (h : OverlapData U V b)
    (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (h₁ : V x < U x) (h₂ : V z < U z) : V y < U y := by
  rcases le_or_gt z 1 with hz | hz
  · exact left_interval h hx hxy hyz hz h₁ h₂
  rcases le_or_gt 1 y with hy | hy
  · exact right_interval h hy hyz h₂
  exact left_interval h hx hxy hy le_rfl h₁ (right_interval h le_rfl hz h₂)

/-- Endpoints of the sign interval. Allowing equality c=d also covers
the empty positive set. No sign assumption is needed at the endpoints. -/
/- Interval hypothesis alone, separated from the way it is verified in §5. -/
structure SignBand (U V : ℝ → ℝ) (b : ℝ) : Prop where
  cutoff : 1 < b
  pos : ∀ r : ℝ, 0 < r → 0 < V r
  vanish : ∀ r, b ≤ r → U r = 0
  interval : ∀ {x y z : ℝ}, 0 < x → x < y → y < z → V x < U x → V z < U z → V y < U y

theorem OverlapData.band {U V : ℝ → ℝ} {b : ℝ} (h : OverlapData U V b) : SignBand U V b :=
  ⟨h.cutoff,h.pos,h.vanish,fun {_ _ _} => positive_interval h⟩

theorem SignBand.endpoints {U V : ℝ → ℝ} {b : ℝ} (h : SignBand U V b) :
    ∃ c d : ℝ, 0 ≤ c ∧ c ≤ d ∧ d ≤ b ∧
      (∀ r, 0 < r → V r < U r → r ∈ Icc c d) ∧
      (∀ r ∈ Ioo c d, V r < U r) := by
  let E := {r : ℝ | 0 < r ∧ V r < U r}
  have hl : 0 ∈ lowerBounds E := fun _ hr => hr.1.le
  have hu : b ∈ upperBounds E := by
    intro r hr
    by_contra! hbr
    have he := hr.2
    rw [h.vanish r hbr.le] at he
    exact (h.pos r hr.1).not_ge he.le
  by_cases he : E.Nonempty
  · obtain ⟨r, hr⟩ := he
    refine ⟨sInf E, sSup E, le_csInf ⟨r, hr⟩ hl,
      (csInf_le ⟨0, hl⟩ hr).trans (le_csSup ⟨b, hu⟩ hr), csSup_le ⟨r, hr⟩ hu, ?_, ?_⟩
    · intro a ha ha'
      have ham : a ∈ E := ⟨ha, ha'⟩
      exact ⟨csInf_le ⟨0, hl⟩ ham, le_csSup ⟨b, hu⟩ ham⟩
    · intro a ha
      obtain ⟨x, hx, hxa⟩ := exists_lt_of_csInf_lt (show E.Nonempty from ⟨r, hr⟩) ha.1
      obtain ⟨y, hy, hay⟩ := exists_lt_of_lt_csSup (show E.Nonempty from ⟨r, hr⟩) ha.2
      exact h.interval hx.1 hxa hay hx.2 hy.2
  · refine ⟨0, 0, le_rfl, le_rfl, (zero_lt_one.trans h.cutoff).le, ?_, ?_⟩
    · exact fun r hr hpos => (he ⟨r, hr, hpos⟩).elim
    · exact fun _ hr => (lt_asymm hr.1 hr.2).elim

theorem sign_interval {U V : ℝ → ℝ} {b : ℝ} (h : OverlapData U V b) :
    ∃ c d : ℝ, 0 ≤ c ∧ c ≤ d ∧ d ≤ b ∧
      (∀ r, 0 < r → V r < U r → r ∈ Icc c d) ∧
      (∀ r ∈ Ioo c d, V r < U r) := h.band.endpoints

/-! ### The secant argument with the two vanishing moments

With x = (1 + r^p)/(t^p + r^p), the quantities z and z^(4/3)
are x^3 and x^4. Multiplying the secant by a positive denominator
gives a polynomial identity and avoids fractional powers. -/

def kernel (p t r : ℝ) := (1 + r ^ p) / (t ^ p + r ^ p)
def density (p : ℝ) (U V : ℝ → ℝ) (r : ℝ) :=
  (r ^ p / (1 + r ^ p) ^ 3) * (U r - V r)

theorem kernel_pos {p t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) : 0 < kernel p t r := by
  have h₁ := Real.rpow_nonneg hr p
  have h₂ := Real.rpow_pos_of_pos ht p
  unfold kernel
  positivity

theorem kernel_anti {p t : ℝ} (hp : 0 < p) (ht : t ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (kernel p t) (Ici 0) := by
  intro x hx y hy hxy
  have hx₀ := Real.rpow_nonneg hx p
  have hy₀ := Real.rpow_nonneg hy p
  have ht₀ := Real.rpow_pos_of_pos ht.1 p
  unfold kernel
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have ht₁ := Real.rpow_lt_one ht.1.le ht.2 hp
  have hxy' := Real.rpow_lt_rpow hx hxy hp
  nlinarith [mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr hxy')]

def secantD (u v : ℝ) := u ^ 2 + u * v + v ^ 2
def secantL (u v : ℝ) := (u + v) * (u ^ 2 + v ^ 2)
def secantB (u v : ℝ) := u ^ 3 * v ^ 3
def remainder (u v x : ℝ) := secantD u v * x ^ 4 - secantL u v * x ^ 3 + secantB u v

theorem secant_factor (u v x : ℝ) :
    remainder u v x = (x - u) * (x - v) *
    (secantD u v * x ^ 2 + u * v * (u + v) * x + u ^ 2 * v ^ 2) := by
  unfold remainder secantD secantL secantB
  ring

theorem remainder_neg {u v x : ℝ} (hv : 0 < v) (hvx : v < x) (hxu : x < u) :
    remainder u v x < 0 := by
  have hx := hv.trans hvx
  have hu := hx.trans hxu
  rw [secant_factor]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hxu) (sub_pos.mpr hvx))
    (by unfold secantD; positivity)
private theorem remainder_pos {u v x : ℝ} (hu : 0 < u) (hv : 0 < v) (hx : 0 < x)
    (h : (x < u ∧ x < v) ∨ (u < x ∧ v < x)) : 0 < remainder u v x := by
  rw [secant_factor]
  apply mul_pos
  · rcases h with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h.1) (sub_neg.mpr h.2)
    · exact mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)
  · unfold secantD; positivity

private theorem secant_sign {U V : ℝ → ℝ} {b p t : ℝ} (h : SignBand U V b)
    (hp : 0 < p) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧
      (∀ r : ℝ, 0 < r → remainder u v (kernel p t r) * density p U V r ≤ 0) ∧
      (∀ r : ℝ, b < r → remainder u v (kernel p t r) * density p U V r < 0) := by
  obtain ⟨c,d,hc,hcd,hdb,hout,hin⟩ := h.endpoints
  have hd := hc.trans hcd
  have hu := kernel_pos (p := p) ht.1 hc
  have hv := kernel_pos (p := p) ht.1 hd
  have ha := kernel_anti hp ht
  have hright : ∀ r, d < r → 0 < remainder (kernel p t c) (kernel p t d) (kernel p t r) := by
    intro r hr
    have hr₀ := hd.trans hr.le
    exact remainder_pos hu hv (kernel_pos ht.1 hr₀)
      (.inl ⟨ha hc hr₀ (hcd.trans_lt hr), ha hd hr₀ hr⟩)
  have hwt : ∀ r : ℝ, 0 < r → 0 < r ^ p / (1 + r ^ p) ^ 3 := by
    intro r hr
    have hpow := Real.rpow_pos_of_pos hr p
    positivity
  refine ⟨_, _, hu, hv, ?_, ?_⟩
  · intro r hr
    rcases lt_trichotomy r c with hrc | hrc | hcr
    · have hk := remainder_pos hu hv (kernel_pos (p := p) ht.1 hr.le)
        (.inr ⟨ha hr.le hc hrc, ha hr.le hd (hrc.trans_le hcd)⟩)
      have hle : U r ≤ V r := le_of_not_gt fun hgt => hrc.not_ge (hout r hr hgt).1
      exact mul_nonpos_of_nonneg_of_nonpos hk.le
        (mul_nonpos_of_nonneg_of_nonpos (hwt r hr).le (sub_nonpos.mpr hle))
    · simp [hrc, secant_factor]
    rcases lt_trichotomy r d with hrd | hrd | hdr
    · have hk := remainder_neg hv (ha hr.le hd hrd) (ha hc hr.le hcr)
      exact (mul_neg_of_neg_of_pos hk (mul_pos (hwt r hr) (sub_pos.mpr (hin r ⟨hcr,hrd⟩)))).le
    · simp [hrd, secant_factor]
    · have hle : U r ≤ V r := le_of_not_gt fun hgt => hdr.not_ge (hout r hr hgt).2
      exact mul_nonpos_of_nonneg_of_nonpos (hright r hdr).le
        (mul_nonpos_of_nonneg_of_nonpos (hwt r hr).le (sub_nonpos.mpr hle))
  · intro r hr
    have hr₀ := (zero_lt_one.trans h.cutoff).trans hr
    have hneg : U r - V r < 0 := by rw [h.vanish r hr.le, zero_sub]; exact neg_neg_of_pos (h.pos r hr₀)
    exact mul_neg_of_pos_of_neg (hright r (hdb.trans_lt hr))
      (mul_neg_of_pos_of_neg (hwt r hr₀) hneg)

/-- Third and fourth weighted moments for the integral in Lemma 5.1. -/
def moment (p t : ℝ) (U V : ℝ → ℝ) (k : ℕ) (r : ℝ) :=
  kernel p t r ^ k * density p U V r

theorem fourth_negative {U V : ℝ → ℝ} {b p t : ℝ} (h : SignBand U V b)
    (hp : 0 < p) (ht : t ∈ Ioo (0 : ℝ) 1)
    (i₀ : IntegrableOn (density p U V) (Ioi 0))
    (i₃ : IntegrableOn (moment p t U V 3) (Ioi 0))
    (i₄ : IntegrableOn (moment p t U V 4) (Ioi 0))
    (h₀ : ∫ r in Ioi (0 : ℝ), density p U V r = 0)
    (h₃ : ∫ r in Ioi (0 : ℝ), moment p t U V 3 r = 0) :
    (∫ r in Ioi (0 : ℝ), moment p t U V 4 r) < 0 := by
  obtain ⟨u,v,hu,hv,hn,hstrict⟩ := secant_sign h hp ht
  let K := fun r => secantL u v * moment p t U V 3 r - secantD u v * moment p t U V 4 r -
    secantB u v * density p U V r
  have he (r : ℝ) : K r = -(remainder u v (kernel p t r) * density p U V r) := by
    unfold K moment remainder
    ring
  have ik : IntegrableOn K (Ioi (0 : ℝ)) :=
    ((i₃.const_mul (secantL u v)).sub (i₄.const_mul (secantD u v))).sub (i₀.const_mul (secantB u v))
  have hkn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] K := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    change 0 ≤ K r
    rw [he]
    exact neg_nonneg.mpr (hn r hr)
  have hk : 0 < ∫ r in Ioi (0 : ℝ), K r := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hkn ik).mpr
    have hb : 0 < volume (Ioi b) := by simp [Real.volume_Ioi]
    refine hb.trans_le (measure_mono ?_)
    intro r hr
    have hr' : b < r := hr
    refine ⟨?_, (zero_lt_one.trans h.cutoff).trans hr'⟩
    change K r ≠ 0
    rw [he]
    exact (neg_pos.mpr (hstrict r hr')).ne'
  have imid : IntegrableOn (fun r => secantL u v * moment p t U V 3 r -
      secantD u v * moment p t U V 4 r) (Ioi 0) :=
    (i₃.const_mul (secantL u v)).sub (i₄.const_mul (secantD u v))
  unfold K at hk
  rw [integral_sub imid (i₀.const_mul (secantB u v)),
    integral_sub (i₃.const_mul (secantL u v)) (i₄.const_mul (secantD u v)),
    integral_const_mul, integral_const_mul, integral_const_mul, h₃, h₀] at hk
  have hd : 0 < secantD u v := by unfold secantD; positivity
  by_contra! hge
  linarith [mul_nonneg hd.le hge]

def weighted (p : ℝ) (U V : ℝ → ℝ) (k : ℕ) (t : ℝ) :=
  ∫ r in Ioi (0 : ℝ), moment p t U V k r

def normalized (A : ℝ → ℝ) (t : ℝ) := A (t ^ 2) / A 0

/-! ### Differentiation under the integral in the secant argument -/

def coeff (p x : ℝ) := 3 * p * x ^ (p - 1) / (1 - x ^ p)
def derivativeTerm (p : ℝ) (U V : ℝ → ℝ) (x r : ℝ) :=
  -coeff p x * (moment p x U V 4 r - moment p x U V 3 r)

def zDeriv (p t r : ℝ) := -coeff p t * (kernel p t r ^ 4 - kernel p t r ^ 3)

theorem z_hasDerivAt {p t r : ℝ} (hp : 2 < p) (ht : t ∈ Ioo (0:ℝ) 1) (hr : 0 < r) :
    HasDerivAt (fun x => kernel p x r ^ 3) (zDeriv p t r) t := by
  have hp₀ : 0 < p := by linarith
  have ht₀ := Real.rpow_pos_of_pos ht.1 p
  have hr₀ := Real.rpow_pos_of_pos hr p
  have ht₁ := sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 hp₀)
  have hd := (hasDerivAt_id' t).rpow_const (p := p) (.inl ht.1.ne')
  have hq := (hasDerivAt_const t (1 + r ^ p)).fun_div (hd.add_const (r ^ p))
    (add_pos ht₀ hr₀).ne'
  convert hq.fun_pow 3 using 1
  unfold zDeriv coeff kernel
  norm_num
  field_simp
  ring

theorem derivativeTerm_eq (p : ℝ) (U V : ℝ → ℝ) (t r : ℝ) :
    derivativeTerm p U V t r = zDeriv p t r * density p U V r := by
  rw [derivativeTerm,zDeriv,moment,moment,← sub_mul,mul_assoc]

theorem moment_deriv {p t r : ℝ} {U V : ℝ → ℝ}
    (hp : 2 < p) (ht : t ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) :
    HasDerivAt (fun x => moment p x U V 3 r) (derivativeTerm p U V t r) t := by
  rw [derivativeTerm_eq]
  exact (z_hasDerivAt hp ht hr).mul_const _

def derivativeCap (p a b : ℝ) := (3 * p / (1 - b ^ p)) *
    (kernel p a 0 ^ 4 + kernel p a 0 ^ 3)

theorem uniform_z_derivative {p t r a b : ℝ}
    (hp : 2 < p) (ha : 0 < a) (hb : b < 1) (ht : t ∈ Ioo a b) (hr : 0 < r) :
    ‖zDeriv p t r‖ ≤ derivativeCap p a b := by
  have hp₀ : 0 < p := by linarith
  have ht₀ := ha.trans ht.1
  have ht₁ := ht.2.trans hb
  have hb₀ := ht₀.trans ht.2
  have hr₀ := Real.rpow_pos_of_pos hr p
  have hbd := sub_pos.mpr (Real.rpow_lt_one hb₀.le hb hp₀)
  have htd := sub_pos.mpr (Real.rpow_lt_one ht₀.le ht₁ hp₀)
  have hap := Real.rpow_pos_of_pos ha p
  have htp := Real.rpow_pos_of_pos ht₀ p
  have hk : kernel p t r ≤ kernel p a r := by
    unfold kernel
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add (Real.rpow_le_rpow ha.le ht.1.le hp₀.le) le_rfl)
  have hm (k : ℕ) : ‖kernel p t r ^ k‖ ≤ kernel p a 0 ^ k := by
    have ht' : a ∈ Ioo (0:ℝ) 1 := ⟨ha,ht.1.trans ht₁⟩
    have hk' : kernel p a r < kernel p a 0 := kernel_anti hp₀ ht' (show (0:ℝ) ≤ 0 from le_rfl) hr.le hr
    rw [Real.norm_of_nonneg (pow_nonneg (kernel_pos ht₀ hr.le).le k)]
    exact pow_le_pow_left₀ (kernel_pos ht₀ hr.le).le (hk.trans hk'.le) k
  have hcoef : ‖-coeff p t‖ ≤ 3 * p / (1 - b ^ p) := by
    have htp' := Real.rpow_pos_of_pos ht₀ (p - 1)
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (show 0 < coeff p t by unfold coeff; positivity)]
    unfold coeff
    refine div_le_div₀ (by positivity) ?_ hbd
      (sub_le_sub_left (Real.rpow_le_rpow ht₀.le ht.2.le hp₀.le) _)
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one ht₀.le ht₁.le (by linarith))
  unfold zDeriv derivativeCap
  rw [norm_mul]
  exact mul_le_mul hcoef ((norm_sub_le _ _).trans (add_le_add (hm 4) (hm 3))) (norm_nonneg _)
    (by positivity)

theorem differentiate_weighted {p t : ℝ} {U V : ℝ → ℝ}
    (hp : 2 < p) (ht : t ∈ Ioo (0 : ℝ) 1)
    (i₀ : IntegrableOn (density p U V) (Ioi 0))
    (i₃ : ∀ x ∈ Ioo (0 : ℝ) 1, IntegrableOn (moment p x U V 3) (Ioi 0))
    (i₄ : ∀ x ∈ Ioo (0 : ℝ) 1, IntegrableOn (moment p x U V 4) (Ioi 0)) :
    HasDerivAt (weighted p U V 3)
    (-(3 * p * t ^ (p - 1) / (1 - t ^ p)) * (weighted p U V 4 t - weighted p U V 3 t)) t := by
  let a := t / 2
  let b := (t + 1) / 2
  have ha : 0 < a := by unfold a; linarith [ht.1]
  have hb : b < 1 := by unfold b; linarith [ht.2]
  have hta : a < t := by unfold a; linarith [ht.1]
  have htb : t < b := by unfold b; linarith [ht.2]
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds hta htb)
  let M := fun r => derivativeCap p a b * ‖density p U V r‖
  have iM : IntegrableOn M (Ioi 0) := i₀.norm.const_mul _
  have idt : IntegrableOn (derivativeTerm p U V t) (Ioi 0) :=
    ((i₄ t ht).sub (i₃ t ht)).const_mul _
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hm : ∀ᶠ x in 𝓝 t, AEStronglyMeasurable (moment p x U V 3) μ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact (i₃ x hx).aestronglyMeasurable
  have hbd : ∀ᵐ r ∂μ, ∀ x ∈ Metric.ball t ε, ‖derivativeTerm p U V x r‖ ≤ M r := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    intro x hx
    rw [derivativeTerm_eq, norm_mul]
    exact mul_le_mul_of_nonneg_right (uniform_z_derivative hp ha hb (hball hx) hr) (norm_nonneg _)
  have hder : ∀ᵐ r ∂μ, ∀ x ∈ Metric.ball t ε,
      HasDerivAt (fun y => moment p y U V 3 r) (derivativeTerm p U V x r) x := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    intro x hx
    exact moment_deriv hp ⟨ha.trans (hball hx).1, (hball hx).2.trans hb⟩ hr
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x => moment p x U V 3) (F' := derivativeTerm p U V)
    hε hm (i₃ t ht) idt.aestronglyMeasurable hbd iM hder).2
  unfold derivativeTerm at hd
  rw [integral_const_mul, integral_sub (i₄ t ht) (i₃ t ht)] at hd
  exact hd

/-- All nonnegative integer powers of the kernel yield integrable weights.
On the positive half-line the kernel is bounded by its value at zero. -/
theorem moment_integrable {p t : ℝ} {U V : ℝ → ℝ}
    (hp : 0 < p) (ht : t ∈ Ioo (0 : ℝ) 1)
    (i₀ : IntegrableOn (density p U V) (Ioi 0)) (k : ℕ) :
    IntegrableOn (moment p t U V k) (Ioi 0) := by
  have hm : Measurable (kernel p t) := by
    have hpow := (Real.continuous_rpow_const hp.le).measurable
    exact (measurable_const.add hpow).div (measurable_const.add hpow)
  have hmp : Measurable (fun r => kernel p t r ^ k) := hm.pow_const k
  refine i₀.bdd_mul' (c := kernel p t 0 ^ k) hmp.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  have hk := (kernel_pos (p := p) ht.1 hr'.le).le
  change ‖kernel p t r ^ k‖ ≤ _
  rw [Real.norm_of_nonneg (pow_nonneg hk _)]
  have h₀ : (0 : ℝ) ≤ (0 : ℝ) := le_rfl
  exact pow_le_pow_left₀ hk (kernel_anti hp ht h₀ hr'.le hr').le k

/-- Data for the integral representation of F'. The derivative of the weighted integral
was proved above from the two local moment conditions. -/
structure IntegralData (A : ℝ → ℝ) (p : ℝ) (U V C : ℝ → ℝ) : Prop where
  exponent : 2 < p
  norm_pos : 0 < A 0
  cont : ContinuousOn (normalized A) (Icc 0 1)
  stationary : deriv (normalized A) 1 = 0
  prefactor : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < C t
  smooth : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ C t
  repr : ∀ t ∈ Ioc (0 : ℝ) 1, deriv (normalized A) t = C t * weighted p U V 3 t
  integrable : IntegrableOn (density p U V) (Ioi 0)

theorem zero_moment {A U V C : ℝ → ℝ} {p : ℝ} (e : IntegralData A p U V C) :
    ∫ r in Ioi (0 : ℝ), density p U V r = 0 := by
  have h₁ : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have he := (e.repr 1 h₁).symm.trans e.stationary
  have hz := (mul_eq_zero.mp he).resolve_left (e.prefactor 1 h₁).ne'
  unfold weighted at hz
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  have hn : (1 : ℝ) + r ^ p ≠ 0 := (add_pos zero_lt_one (Real.rpow_pos_of_pos hr' p)).ne'
  simp only [moment, kernel, Real.one_rpow, div_self hn, one_pow, one_mul]

theorem critical_of_interval {A U V C : ℝ → ℝ} {b p t : ℝ}
    (h : SignBand U V b) (e : IntegralData A p U V C)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hz : deriv (normalized A) t = 0) :
    0 < deriv (deriv (normalized A)) t := by
  have hp : 0 < p := by linarith [e.exponent]
  have hct := e.prefactor t ⟨ht.1, ht.2.le⟩
  have h₃ := (mul_eq_zero.mp ((e.repr t ⟨ht.1, ht.2.le⟩).symm.trans hz)).resolve_left hct.ne'
  have i₃ := fun x (hx : x ∈ Ioo (0 : ℝ) 1) => moment_integrable hp hx e.integrable 3
  have i₄ := fun x (hx : x ∈ Ioo (0 : ℝ) 1) => moment_integrable hp hx e.integrable 4
  have h₄ : weighted p U V 4 t < 0 := fourth_negative h hp ht e.integrable
    (i₃ t ht) (i₄ t ht) (zero_moment e) h₃
  have hpos : 0 < 3 * p * t ^ (p - 1) / (1 - t ^ p) := by
    have hd := sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 hp)
    have he := Real.rpow_pos_of_pos ht.1 (p - 1)
    positivity
  have heq : deriv (normalized A) =ᶠ[𝓝 t] fun x => C x * weighted p U V 3 x := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact e.repr x ⟨hx.1, hx.2.le⟩
  have hd := (e.smooth t ht).hasDerivAt.fun_mul (differentiate_weighted e.exponent ht e.integrable i₃ i₄)
  rw [heq.deriv_eq, hd.deriv, h₃, mul_zero, zero_add, sub_zero]
  exact mul_pos hct (mul_pos_of_neg_of_neg (neg_neg_of_pos hpos) h₄)

theorem critical_positive {A U V C : ℝ → ℝ} {b p t : ℝ}
    (h : OverlapData U V b) (e : IntegralData A p U V C)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hz : deriv (normalized A) t = 0) :
    0 < deriv (deriv (normalized A)) t :=
  critical_of_interval h.band e ht hz

theorem dim_three {A U V C : ℝ → ℝ} {b p s : ℝ}
    (h : OverlapData U V b) (e : IntegralData A p U V C)
    (hs : s ∈ Ioo (0 : ℝ) 1) : A s < max (A 0) (A 1) := by
  have ht : Real.sqrt s ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hs.1, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hs.2)⟩
  have hlt := endpoint_max e.cont (fun _ ht' => critical_positive h e ht') ht
  simp only [normalized, Real.sq_sqrt hs.1.le, zero_pow (by decide : 2 ≠ 0), one_pow] at hlt
  rcases lt_max_iff.mp hlt with h₀ | h₁
  · exact ((div_lt_div_iff_of_pos_right e.norm_pos).mp h₀).trans_le (le_max_left _ _)
  · exact ((div_lt_div_iff_of_pos_right e.norm_pos).mp h₁).trans_le (le_max_right _ _)

end Arc

/-- Unproved analytic inputs for the fixed arc s ↦ A_p(ν_s).
The dimension determines which part of the proof applies. -/
def ArcInputs (n : ℕ) (p : ℝ) (A : ℝ → ℝ) : Prop :=
  if n = 3 then
    ∃ U V C : ℝ → ℝ, Arc.OverlapData U V ((2:ℝ) ^ (1 - 1/p)) ∧ Arc.IntegralData A p U V C
  else
    ∃ (m θ C : ℝ) (P R B J : ℝ → ℝ), Arc.FourierData n A m θ C P R B J

theorem arc_bound {n : ℕ} {p : ℝ} {A : ℝ → ℝ} (hn : 3 ≤ n) (h : ArcInputs n p A)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : A s < max (A 0) (A 1) := by
  unfold ArcInputs at h
  split at h
  · obtain ⟨U,V,C,h,e⟩ := h
    exact Arc.dim_three h e hs
  · obtain ⟨m,θ,C,P,R,B,J,h⟩ := h
    exact Arc.high_dim (by omega) h hs

end Lp
end
end


/-! ## 06 · 阈值的存在、唯一性、单调性与极限 -/
section
/-!
# Section 6. The crossing argument

`W n q` denotes the normalized diagonal value in dimension n, with q = 1/p.
The analytic inputs are explicit fields of `CrossingHyp`. No endpoint value at
q = 0 or q = 1/2 is used.
-/

open Set Filter Topology

namespace Lp

structure CrossingHyp (W : ℕ → ℝ → ℝ) : Prop where
  cont_two : ContinuousOn (W 2) (Ioo 0 (1 / 2))
  cont : ∀ {n}, 3 ≤ n → ContinuousOn (W n) (Ioo 0 (1 / 2))
  near_zero : ∀ᶠ q in 𝓝[>] (0 : ℝ), 1 < W 2 q
  inc_q : ∀ {n}, 3 ≤ n → StrictMonoOn (W n) (Ioo 0 (1 / 2))
  inc_n : ∀ {q}, q ∈ Ioo (0 : ℝ) (1 / 2) → StrictMonoOn (fun n => W n q) (Ici 3)
  conv : ∀ {q}, q ∈ Ioo (0 : ℝ) (1 / 2) → Tendsto (fun n => W n q) atTop (𝓝 1)
  dec_two : StrictAntiOn (W 2) (Ioc 0 (4 / 17))
  vs_three : ∀ {q}, q ∈ Ico (4 / 17 : ℝ) (1 / 2) → W 2 q < W 3 q

/-- Finite crossings and the ratio characterization of the limiting value. -/
structure Thresholds (W : ℕ → ℝ → ℝ) (p : ℕ → ℝ) (pInf : ℝ) : Prop where
  gt_two : ∀ {n}, 3 ≤ n → 2 < p n
  lower : ∀ {n}, 3 ≤ n → 17 / 4 < p n
  above : ∀ {n}, 3 ≤ n → ∀ {x : ℝ}, 2 < x → (W 2 (1 / x) < W n (1 / x) ↔ x < p n)
  below : ∀ {n}, 3 ≤ n → ∀ {x : ℝ}, 2 < x → (W n (1 / x) < W 2 (1 / x) ↔ p n < x)
  tie : ∀ {n}, 3 ≤ n → ∀ {x : ℝ}, 2 < x → (W n (1 / x) = W 2 (1 / x) ↔ x = p n)
  increasing : StrictMonoOn p (Ici 3)
  bounded : ∀ {n}, 3 ≤ n → p n < pInf
  limit : Tendsto p atTop (𝓝 pInf)
  inf_gt_two : 2 < pInf
  inf_above : ∀ {x : ℝ}, 2 < x → (W 2 (1 / x) < 1 ↔ x < pInf)
  inf_below : ∀ {x : ℝ}, 2 < x → (1 < W 2 (1 / x) ↔ pInf < x)
  inf_tie : ∀ {x : ℝ}, 2 < x → (1 = W 2 (1 / x) ↔ x = pInf)
  ratio : ∀ {x : ℝ}, 2 < x →
    (Tendsto (fun n => W 2 (1 / x) / W n (1 / x)) atTop (𝓝 1) ↔ x = pInf)

variable {W : ℕ → ℝ → ℝ}

/-- Strict dimension growth and the limit imply the strict upper bound. -/
theorem CrossingHyp.lt_one (h : CrossingHyp W) {n : ℕ} (hn : 3 ≤ n) {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) (1 / 2)) : W n q < 1 := by
  have hn' : 3 ≤ n + 1 := hn.trans (Nat.le_succ n)
  refine lt_of_lt_of_le (h.inc_n hq hn hn' (Nat.lt_succ_self n)) ?_
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (h.conv hq)
  filter_upwards [eventually_ge_atTop (n + 1)] with m hm
  exact (h.inc_n hq).monotoneOn hn' (hn'.trans hm) hm

private theorem reciprocal_domain {x : ℝ} (hx : 2 < x) : 1 / x ∈ Ioo (0 : ℝ) (1 / 2) := by
  have hx' : 0 < x := by linarith
  exact ⟨one_div_pos.mpr hx', (div_lt_iff₀ hx').mpr (by linarith)⟩

private structure SingleCrossing (u v : ℝ → ℝ) (t : ℝ) : Prop where
  lower : 17 / 4 < t
  above : ∀ {x : ℝ}, 2 < x → (u (1 / x) < v (1 / x) ↔ x < t)
  below : ∀ {x : ℝ}, 2 < x → (v (1 / x) < u (1 / x) ↔ t < x)
  tie : ∀ {x : ℝ}, 2 < x → (v (1 / x) = u (1 / x) ↔ x = t)

private theorem SingleCrossing.gt_two {u v : ℝ → ℝ} {t : ℝ} (h : SingleCrossing u v t) :
    2 < t := by linarith [h.lower]

/-- The intermediate value argument stays on a compact subinterval of
(0,4/17]. No continuity at zero is required. -/
private theorem single_crossing (h : CrossingHyp W) (v : ℝ → ℝ)
    (hc : ContinuousOn v (Ioo 0 (1 / 2)))
    (hm : MonotoneOn v (Ioo 0 (1 / 2)))
    (hb : ∀ {q}, q ∈ Ioo (0 : ℝ) (1 / 2) → v q ≤ 1)
    (hv : ∀ {q}, q ∈ Ico (4 / 17 : ℝ) (1 / 2) → W 2 q < v q) :
    ∃ t : ℝ, SingleCrossing (W 2) v t := by
  let g : ℝ → ℝ := fun q => v q - W 2 q
  have hg : ContinuousOn g (Ioo 0 (1 / 2)) := hc.sub h.cont_two
  have incl : Ioc (0 : ℝ) (4 / 17) ⊆ Ioo 0 (1 / 2) :=
    fun {_} hq => ⟨hq.1, hq.2.trans_lt (by norm_num)⟩
  have hmono : StrictMonoOn g (Ioc 0 (4 / 17)) := by
    intro q hq r hr hqr
    change v q - W 2 q < v r - W 2 r
    linarith only [hm (incl hq) (incl hr) hqr.le, h.dec_two hq hr hqr]
  have hsmall : ∀ᶠ q in 𝓝[>] (0 : ℝ), q < 4 / 17 :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 4 / 17) : ∀ᶠ q in 𝓝 (0 : ℝ), q < 4 / 17).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨a, ha, ha₀, ha₁⟩ := (h.near_zero.and (eventually_mem_nhdsWithin.and hsmall)).exists
  have ha' : a ∈ Ioc (0 : ℝ) (4 / 17) := ⟨ha₀, ha₁.le⟩
  have hga : g a < 0 := sub_neg.mpr ((hb (incl ha')).trans_lt ha)
  have hgb : 0 < g (4 / 17) := sub_pos.mpr (hv ⟨le_rfl, by norm_num⟩)
  have hsub : Icc a (4 / 17 : ℝ) ⊆ Ioo 0 (1 / 2) :=
    fun {_} hq => incl ⟨ha'.1.trans_le hq.1, hq.2⟩
  obtain ⟨r, hr, heq⟩ := intermediate_value_Icc ha₁.le (hg.mono hsub)
    (show (0 : ℝ) ∈ Icc (g a) (g (4 / 17)) from ⟨hga.le, hgb.le⟩)
  have hr' : r ∈ Ioc (0 : ℝ) (4 / 17) := ⟨ha'.1.trans_le hr.1, hr.2⟩
  have hr₀ : 0 < r := hr'.1
  have hr₁ : r < 4 / 17 := hr'.2.lt_of_ne (by
    intro e
    rw [e] at heq
    exact hgb.ne' heq)
  have right : ∀ {q : ℝ}, q ∈ Ioo (0 : ℝ) (1 / 2) → r < q → W 2 q < v q := by
    intro q hq hrq
    rcases le_total (4 / 17) q with hle | hle
    · exact hv ⟨hle, hq.2⟩
    · exact sub_pos.mp (show 0 < g q by
        rw [← heq]
        exact hmono hr' ⟨hq.1, hle⟩ hrq)
  have left : ∀ {q : ℝ}, q ∈ Ioo (0 : ℝ) (1 / 2) → q < r → v q < W 2 q := by
    intro q hq hqr
    exact sub_neg.mp (show g q < 0 by
      rw [← heq]
      exact hmono ⟨hq.1, hqr.le.trans hr'.2⟩ hr' hqr)
  have eq : v r = W 2 r := sub_eq_zero.mp heq
  have sign : ∀ {x : ℝ}, 2 < x →
      (W 2 (1 / x) < v (1 / x) ↔ x < 1 / r) ∧
      (v (1 / x) < W 2 (1 / x) ↔ 1 / r < x) ∧
      (v (1 / x) = W 2 (1 / x) ↔ x = 1 / r) := by
    intro x hx
    have hx' : 0 < x := by linarith
    have hq := reciprocal_domain hx
    have less : x < 1 / r ↔ r < 1 / x := by
      rw [lt_div_iff₀ hr₀, lt_div_iff₀ hx', mul_comm x r]
    have more : 1 / r < x ↔ 1 / x < r := by
      rw [div_lt_iff₀ hr₀, div_lt_iff₀ hx', mul_comm x r]
    have same : x = 1 / r ↔ 1 / x = r := by
      rw [eq_div_iff hr₀.ne', div_eq_iff hx'.ne', mul_comm x r, eq_comm]
    rw [less, more, same]
    rcases lt_trichotomy (1 / x) r with e | e | e
    · have l := left hq e
      simp [-one_div, e, e.ne, e.not_gt, l, l.ne, l.not_gt]
    · simp [e, eq]
    · have u := right hq e
      simp [-one_div, e, e.ne', e.not_gt, u, u.ne', u.not_gt]
  exact ⟨1 / r, (lt_div_iff₀ hr₀).mpr (by linarith only [hr₁]),
    fun hx => (sign hx).1, fun hx => (sign hx).2.1, fun hx => (sign hx).2.2⟩

/-- The order and limit argument of §6, conditional on its analytic inputs. -/
theorem exists_thresholds (h : CrossingHyp W) : ∃ (p : ℕ → ℝ) (pInf : ℝ), Thresholds W p pInf := by
  have big : ∀ {q : ℝ}, q ∈ Ico (4 / 17 : ℝ) (1 / 2) → q ∈ Ioo (0 : ℝ) (1 / 2) :=
    fun {_} hq => ⟨lt_of_lt_of_le (by norm_num) hq.1, hq.2⟩
  have finite : ∀ n : ℕ, ∃ t : ℝ, 3 ≤ n → SingleCrossing (W 2) (W n) t := by
    intro n
    by_cases hn : 3 ≤ n
    · have hv : ∀ {q}, q ∈ Ico (4 / 17 : ℝ) (1 / 2) → W 2 q < W n q :=
        fun {_} hq => (h.vs_three hq).trans_le ((h.inc_n (big hq)).monotoneOn (mem_Ici.mpr le_rfl) hn hn)
      obtain ⟨t, ht⟩ := single_crossing h (W n) (h.cont hn) (h.inc_q hn).monotoneOn
        (fun {_} hq => (h.lt_one hn hq).le) hv
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h3 => (hn h3).elim⟩
  let p := fun n => Classical.choose (finite n)
  have hp := fun n => Classical.choose_spec (finite n)
  obtain ⟨pInf, hInf⟩ := single_crossing h (fun _ => 1) continuousOn_const
    (fun {_} _ {_} _ _ => le_rfl) (fun {_} _ => le_rfl)
    (fun {_} hq => (h.vs_three hq).trans (h.lt_one le_rfl (big hq)))
  have tie : ∀ {n}, 3 ≤ n → W n (1 / p n) = W 2 (1 / p n) :=
    fun {n} hn => ((hp n hn).tie (hp n hn).gt_two).mpr rfl
  -- Work with the reciprocal roots first, including the limiting root.
  let q := fun n => 1 / p n
  let qInf := 1 / pInf
  have pq : ∀ {n}, 3 ≤ n → 0 < p n := fun {_} hn => by linarith [(hp _ hn).gt_two]
  have qI : 0 < qInf := one_div_pos.mpr (by linarith [hInf.gt_two])
  have qa : StrictAntiOn q (Ici 3) := by
    intro n hn m hm hnm
    apply one_div_lt_one_div_of_lt (pq hn)
    apply ((hp m hm).above (hp n hn).gt_two).mp
    exact (tie hn).symm.trans_lt (h.inc_n (reciprocal_domain (hp n hn).gt_two) hn hm hnm)
  have qb : ∀ {n}, 3 ≤ n → qInf < q n := by
    intro n hn
    apply one_div_lt_one_div_of_lt (pq hn)
    apply (hInf.above (hp n hn).gt_two).mp
    exact (tie hn).symm.trans_lt (h.lt_one hn (reciprocal_domain (hp n hn).gt_two))
  have qc : Tendsto q atTop (𝓝 qInf) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      filter_upwards [eventually_ge_atTop 3] with n hn
      exact ha.trans (qb hn)
    intro b hb
    have hu : qInf < 1/2 := (reciprocal_domain hInf.gt_two).2
    obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hb hu)
    have hx₀ := qI.trans hx
    have hy : 2 < 1/x := (lt_div_iff₀ hx₀).mpr (by linarith [(lt_min_iff.mp hx').2])
    have hv : 1/x < pInf := by simpa [qInf] using one_div_lt_one_div_of_lt qI hx
    have hw : W 2 x < 1 := by simpa using (hInf.above hy).mpr hv
    filter_upwards [eventually_ge_atTop 3,(h.conv ⟨hx₀,(lt_min_iff.mp hx').2⟩).eventually
      (lt_mem_nhds hw)] with n hn hl
    have hz := ((hp n hn).above hy).mp (by simpa using hl)
    have : q n < x := by
      simpa [q] using one_div_lt_one_div_of_lt (one_div_pos.mpr hx₀) hz
    exact this.trans (lt_min_iff.mp hx').1
  have inc : StrictMonoOn p (Ici 3) := by
    intro n hn m hm hnm
    simpa [q] using one_div_lt_one_div_of_lt (qI.trans (qb hm)) (qa hn hm hnm)
  have bd : ∀ {n}, 3 ≤ n → p n < pInf := by
    intro n hn
    simpa [q,qInf] using one_div_lt_one_div_of_lt qI (qb hn)
  have conv : Tendsto p atTop (𝓝 pInf) := by
    simpa [q,qInf,one_div] using qc.inv₀ qI.ne'
  refine ⟨p, pInf, fun {n} hn => (hp n hn).gt_two, fun {n} hn => (hp n hn).lower,
    fun {n} hn => (hp n hn).above, fun {n} hn => (hp n hn).below, fun {n} hn => (hp n hn).tie,
    inc, bd, conv, hInf.gt_two, hInf.above, hInf.below, hInf.tie, ?_⟩
  intro x hx
  have lim : Tendsto (fun n => W 2 (1 / x) / W n (1 / x)) atTop (𝓝 (W 2 (1 / x))) := by
    simpa only [div_one] using
      (tendsto_const_nhds (x := W 2 (1 / x))).div (h.conv (reciprocal_domain hx)) one_ne_zero
  rw [← hInf.tie hx]
  exact ⟨fun hlim => tendsto_nhds_unique hlim lim,
    fun e => by simpa only [← e] using lim⟩

/-- A quantifier-level form of uniqueness for each physical dimension. -/
theorem Thresholds.unique {p : ℕ → ℝ} {pInf : ℝ} (h : Thresholds W p pInf)
    {n : ℕ} (hn : 3 ≤ n) : ∃! x : ℝ, 2 < x ∧ W n (1 / x) = W 2 (1 / x) :=
  ⟨p n, ⟨h.gt_two hn, (h.tie hn (h.gt_two hn)).mpr rfl⟩, fun _ hx => (h.tie hn hx.1).mp hx.2⟩

theorem Thresholds.unique_inf {p : ℕ → ℝ} {pInf : ℝ} (h : Thresholds W p pInf) :
    ∃! x : ℝ, 2 < x ∧ Tendsto (fun n => W 2 (1 / x) / W n (1 / x)) atTop (𝓝 1) :=
  ⟨pInf, ⟨h.inf_gt_two, (h.ratio h.inf_gt_two).mpr rfl⟩, fun _ hx => (h.ratio hx.1).mp hx.2⟩

end Lp
end


/-! ## 07 · 级数、对数和严格有理数估计 -/
section
/-!
# Section 6. Rational estimates in Lemma 6.2
The terms of the manuscript's series are indexed by k + 1, starting at k = 0.
-/
noncomputable section
namespace Lp.Numerical
open Real
variable {t : ℝ}
-- The real inverse hyperbolic tangent on the interval used in the paper.
def artanh (x : ℝ) := (log (1+x)-log (1-x))/2

theorem artanh_log (ht : 0 ≤ t) :
    log (1+t/5) = 2 * artanh (t/(10+t)) := by
  have hz : t/(10+t) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h₁ : 0 < 1+t/(10+t) := by positivity
  have h₂ : 0 < 1-t/(10+t) := by linarith
  unfold artanh
  rw [← Real.log_div h₁.ne' h₂.ne',show (1+t/(10+t))/(1-t/(10+t)) = 1+t/5 by field_simp;ring]
  ring

theorem artanh_one_third :
    log 2 = 2 * artanh (1/3) ∧ 2*((1:ℝ)/3+1/81) < 2 * artanh (1/3) := by
  have h := artanh_log (show (0:ℝ) ≤ 5 by norm_num)
  norm_num at h
  refine ⟨h,?_⟩
  have hs := Real.hasSum_log_one_add_inv (a := (1:ℝ)) one_pos
  rw [inv_one, one_add_one_eq_two, h] at hs
  -- The k = 2 summand witnesses strict positivity of the tail after k = 1.
  have htail := hs.summable.sum_le_tsum (Finset.range 3) (fun i _ => by positivity)
  rw [hs.tsum_eq] at htail
  norm_num [Finset.sum_range_succ] at htail
  linarith

end Lp.Numerical
end

namespace Lp.Bounds
noncomputable section

/-- Upper estimate from the first two terms and the telescoping tail. -/
def seriesBound (x y : ℝ) : ℝ :=
  1 / ((1 + x)^2 - y) + 1 / ((2 + x)^2 - y) + 1 / (x + 5/2)

theorem telescope_one {t y : ℝ} (ht : 3 ≤ t) (hy : y ≤ 1/4) :
    1 / (t^2 - y) ≤ 1 / (t - 1/2) - 1 / (t + 1/2) := by
  have h₁ : 0 < t - 1/2 := by linarith
  have h₂ : 0 < t + 1/2 := by linarith
  calc
    _ ≤ 1 / ((t - 1/2) * (t + 1/2)) := by
      apply one_div_le_one_div_of_le (mul_pos h₁ h₂)
      linarith
    _ = _ := by
      have aux : ∀ a b : ℝ, 0 < a → 0 < b → b - a = 1 → 1/(a*b) = 1/a - 1/b := by
        intro a b ha hb he
        field_simp
        linarith
      exact aux _ _ h₁ h₂ (by ring)

theorem telescope_tail {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1/4) (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / (((k : ℝ) + 3 + x)^2 - y) ≤
      1 / (x + 5/2) - 1 / (N + x + 5/2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hn : (0 : ℝ) ≤ n := by positivity
    have h := telescope_one (t := n + 3 + x) (by linarith) hy
    rw [show (n : ℝ) + 3 + x - 1/2 = n + x + 5/2 by ring,
      show (n : ℝ) + 3 + x + 1/2 = n + 1 + x + 5/2 by ring] at h
    linarith

theorem series_constants :
    (12/17 : ℝ) * seriesBound (8/17) (16/289) =
      68/203 + 51/437 + 24/101 ∧
    (9/17 : ℝ) * seriesBound (4/17) (45/289) =
      17/44 + 153/1399 + 6/31 ∧
    (68/203 + 51/437 + 24/101 : ℝ) < 0.69 ∧
    (17/44 + 153/1399 + 6/31 : ℝ) < 0.69 ∧
    (0.69 : ℝ) < 2 * (1/3 + 1/81) := by
  norm_num [seriesBound]

/-- The sign conclusion for both logarithmic estimates in Section 6.
Here u is (log W₂)' and v is (log λ₀)/α. -/
theorem series_negative {u v L : ℝ} (hL : 2 * (1/3 + 1/81) < L)
    (hu : u + L ≤ 12/17 * seriesBound (8/17) (16/289))
    (hv : v + L ≤ 9/17 * seriesBound (4/17) (45/289)) :
    u < 0 ∧ v < 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := series_constants
  constructor <;> linarith


/-- The summand denoted by 1 / ((k + x)² - y) in the paper, reindexed. -/
def summand (x y : ℝ) (k : ℕ) := 1 / (((k : ℝ) + 1 + x)^2 - y)

def S (x y : ℝ) := ∑' k : ℕ, summand x y k

theorem series_sum {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1/4) :
    Summable (summand x y) ∧ S x y ≤ seriesBound x y := by
  have shift : ∀ k : ℕ, summand x y (k + 2) = 1 / (((k : ℝ) + 3 + x)^2 - y) := by
    intro k
    unfold summand
    push_cast
    ring
  have pos : ∀ k : ℕ, 0 ≤ summand x y (k + 2) := by
    intro k
    rw [shift]
    have hk : 0 ≤ (k : ℝ) := by positivity
    apply one_div_nonneg.mpr
    nlinarith [sq_nonneg ((k : ℝ) + x)]
  have partial_bound : ∀ N : ℕ, ∑ k ∈ Finset.range N, summand x y (k + 2) ≤ 1 / (x + 5/2) := by
    intro N
    simp_rw [shift]
    exact (telescope_tail hx hy N).trans (sub_le_self _ (by positivity))
  have tail := summable_of_sum_range_le pos partial_bound
  have all : Summable (summand x y) := (summable_nat_add_iff 2).mp tail
  refine ⟨all, ?_⟩
  rw [S, ← all.sum_add_tsum_nat_add 2, seriesBound]
  have first : ∑ k ∈ Finset.range 2, summand x y k =
      1 / ((1 + x)^2 - y) + 1 / ((2 + x)^2 - y) := by
    norm_num [Finset.sum_range_succ, summand]
  rw [first]
  exact add_le_add le_rfl (tail.tsum_le_of_sum_range_le partial_bound)

/-- First two terms of twice the odd log series at 1/3, with positive tail. -/
theorem log_two_odd : 2*((1:ℝ)/3+1/81) < Real.log 2 := by
  obtain ⟨hid,hlt⟩ := Lp.Numerical.artanh_one_third
  exact hlt.trans_eq hid.symm

theorem log_two_lower : (0.69 : ℝ) < Real.log 2 :=
  lt_trans (by norm_num) log_two_odd

theorem derivative_margin :
    (12/17 : ℝ) * S (8/17) (16/289) < Real.log 2 := by
  have hs := (series_sum (x := 8/17) (y := 16/289) (by norm_num) (by norm_num)).2
  obtain ⟨h₁, _, h₃, _, _⟩ := series_constants
  linarith only [hs, h₁, h₃, log_two_lower]

theorem lambda_margin :
    (9/17 : ℝ) * S (4/17) (45/289) < Real.log 2 := by
  have hs := (series_sum (x := 4/17) (y := 45/289) (by norm_num) (by norm_num)).2
  obtain ⟨_, h₂, _, h₄, _⟩ := series_constants
  linarith only [hs, h₂, h₄, log_two_lower]

/-- Scalar logarithmic majorant, verified by differentiating the error. -/
theorem neg_log_bound {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/4) :
    -Real.log (1 - v) ≤ 9*v / (9 - 5*v) := by
  let f := fun t : ℝ => 9*t/(9-5*t) + Real.log (1-t)
  let d := fun t : ℝ =>
    ((9*1)*(9-5*t) - (9*t)*(-(5*1))) / (9-5*t)^2 + (-1)/(1-t)
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) (1/4), HasDerivAt f (d t) t := by
    intro t ht
    have h₁ : 9 - 5*t ≠ 0 := by linarith [ht.2]
    have h₂ : 1 - t ≠ 0 := by linarith [ht.2]
    have hi := hasDerivAt_id' t
    exact ((hi.const_mul 9).div ((hi.const_mul 5).const_sub 9) h₁).add
      ((hi.const_sub 1).log h₂)
  have hm : MonotoneOn f (Set.Icc (0 : ℝ) (1/4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have h : t ∈ Set.Icc (0 : ℝ) (1/4) := interior_subset ht
    rw [(hd t h).deriv]
    have h₁ : 0 < 9-5*t := by linarith [h.2]
    have h₂ : 0 < 1-t := by linarith [h.2]
    have h₃ := mul_nonneg h.1 (show 0 ≤ 9-25*t by linarith [h.2])
    unfold d
    field_simp
    linarith only [h₃]
  have h := hm (show (0 : ℝ) ∈ Set.Icc 0 (1/4) from ⟨le_rfl, by norm_num⟩) ⟨hv,hv'⟩ hv
  have hf : f 0 = 0 := by norm_num [f]
  rw [hf] at h
  unfold f at h
  linarith

/-- Compare each summand to its value at the cutoff 4/17. -/
theorem derivative_series_lt {q : ℝ} (hq : 0 < q) (hq' : q ≤ 4/17) :
    3*q * S (2*q) (q^2) < Real.log 2 := by
  have hs : q^2 ≤ 1/4 := by nlinarith
  have h₁ := (series_sum (x := 2*q) (by positivity) hs).1
  have h₂ := (series_sum (x := 8/17) (y := 16/289) (by norm_num) (by norm_num)).1
  refine lt_of_le_of_lt ?_ derivative_margin
  unfold S
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine (h₁.mul_left _).tsum_le_tsum ?_ (h₂.mul_left _)
  intro k
  let t := (k : ℝ) + 1
  have ht : 1 ≤ t := by unfold t; simp
  have ht' : 1 ≤ t^2 := by nlinarith
  have hd : 0 < (t + 2*q)^2 - q^2 := by nlinarith [mul_pos (show 0 < t by linarith) hq]
  have hd' : 0 < (t + 8/17)^2 - 16/289 := by nlinarith
  have h := mul_nonneg (sub_nonneg.mpr hq') (show 0 ≤ t^2 - 3*q*(4/17) by linarith)
  change 3*q * (1/((t + 2*q)^2 - q^2)) ≤ (12/17)*(1/((t + 8/17)^2 - 16/289))
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hd hd']
  linarith only [h]

/-- The derivative identity in §6 suffices to conclude the negative sign. -/
theorem log_derivative_negative {q u : ℝ} (hq : 0 < q) (hq' : q ≤ 4/17)
    (h : u + Real.log 2 = 3*q * S (2*q) (q^2)) : u < 0 := by
  linarith only [h, derivative_series_lt hq hq']

/-- The contribution of one factor of Euler's product for λ₀. -/
def eulerTerm (q : ℝ) (k : ℕ) : ℝ :=
  -Real.log (1 - (1-2*q)^2 / ((k : ℝ) + 1 + q)^2) / (1-2*q)

/-- The bound on the kth Euler logarithm decreases for every q in the interval. -/
def lambdaTerm (k : ℕ) (q : ℝ) := (1-2*q)*summand q (5*(1-2*q)^2/9) k

theorem lambdaTerm_strict (k : ℕ) : StrictAntiOn (lambdaTerm k) (Set.Ico (4/17:ℝ) (1/2)) := by
  intro x hx y hy hxy
  have hx₀ : 4/17 ≤ x := hx.1
  have hx₁ : x < 1/2 := hx.2
  have hy₁ : y < 1/2 := hy.2
  have hk : (0:ℝ) ≤ k := by positivity
  have h₁ : 0 < ((k:ℝ)+1+x)^2 - 5*(1-2*x)^2/9 := by
    have hh : (1-2*x)^2 ≤ (9/17:ℝ)^2 := by gcongr <;> linarith
    have hl : (1:ℝ)^2 ≤ ((k:ℝ)+1+x)^2 := by gcongr; linarith
    linarith
  have h₂ : ((k:ℝ)+1+x)^2 - 5*(1-2*x)^2/9 ≤ ((k:ℝ)+1+y)^2 - 5*(1-2*y)^2/9 := by
    nlinarith [mul_nonneg hk (sub_nonneg.mpr hxy.le)]
  unfold lambdaTerm summand
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le h₁ h₂)
      (by linarith)) (mul_lt_mul_of_pos_right (by linarith) (by positivity))

theorem euler_term_lambda {q : ℝ} (hq : 4/17 ≤ q) (hq' : q < 1/2) (k : ℕ) :
    0 ≤ eulerTerm q k ∧ eulerTerm q k ≤ lambdaTerm k q := by
  let a := 1-2*q
  let t := (k : ℝ) + 1 + q
  let t₀ := (k : ℝ) + 1 + 4/17
  have ha : 0 < a := by unfold a; linarith
  have ha' : a ≤ 9/17 := by unfold a; linarith
  have ha₂ : a^2 ≤ (9/17)^2 := by nlinarith
  have ht₀ : 21/17 ≤ t₀ := by unfold t₀; linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht : t₀ ≤ t := by unfold t₀ t; linarith
  have ht₂ : t₀^2 ≤ t^2 := by nlinarith
  have ht₀₂ : (21/17)^2 ≤ t₀^2 := by nlinarith
  have htpos : 0 < t^2 := by linarith
  have h₀ : 0 < t₀^2 - 45/289 := by linarith
  have h₁ : t₀^2 - 45/289 ≤ t^2 - 5*a^2/9 := by linarith
  have h₂ : 0 < t^2 - 5*a^2/9 := h₀.trans_le h₁
  have hv : 0 ≤ a^2/t^2 := by positivity
  have hv' : a^2/t^2 ≤ 9/49 := (div_le_iff₀ htpos).mpr (by linarith)
  have hv'' : a^2/t^2 ≤ 1/4 := by linarith
  have hd : 0 < 9 - 5 * (a^2/t^2) := by linarith
  change 0 ≤ -Real.log (1 - a^2/t^2) / a ∧
    -Real.log (1 - a^2/t^2) / a ≤ a * (1 / (t^2 - 5*a^2/9))
  constructor
  · exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))) ha.le
  calc
    _ ≤ (9*(a^2/t^2) / (9-5*(a^2/t^2))) / a :=
      div_le_div_of_nonneg_right (neg_log_bound hv hv'') ha.le
    _ = a * (1 / (t^2 - 5*a^2/9)) := by
      rw [div_eq_iff ha.ne', div_eq_iff hd.ne', ← mul_div_assoc a 1,
        div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff h₂.ne']
      have htp : 0 < t := by linarith
      field_simp

theorem euler_term_bounds {q : ℝ} (hq : 4/17 ≤ q) (hq' : q < 1/2) (k : ℕ) :
    0 ≤ eulerTerm q k ∧ eulerTerm q k ≤ 9/17 * summand (4/17) (45/289) k := by
  obtain ⟨h₀,h⟩ := euler_term_lambda hq hq' k
  refine ⟨h₀, h.trans ?_⟩
  have hz := (lambdaTerm_strict k).antitoneOn
    (show (4/17:ℝ) ∈ Set.Ico (4/17:ℝ) (1/2) from ⟨le_rfl,by norm_num⟩) ⟨hq,hq'⟩ hq
  unfold lambdaTerm at hz
  norm_num at hz ⊢
  exact hz

/-- The full, scaled Euler logarithm is bounded uniformly by the second
rational comparison. In particular the logarithmic sum is convergent. -/
theorem euler_series_lt {q : ℝ} (hq : 4/17 ≤ q) (hq' : q < 1/2) :
    Summable (eulerTerm q) ∧ (∑' k, eulerTerm q k) < Real.log 2 := by
  have hm := (series_sum (x := 4/17) (y := 45/289) (by norm_num) (by norm_num)).1.mul_left
    (9/17 : ℝ)
  have hs := Summable.of_nonneg_of_le (fun k => (euler_term_bounds hq hq' k).1)
    (fun k => (euler_term_bounds hq hq' k).2) hm
  refine ⟨hs, lt_of_le_of_lt ?_ lambda_margin⟩
  rw [S, ← tsum_mul_left]
  exact hs.tsum_le_tsum (fun k => (euler_term_bounds hq hq' k).2) hm

/-- The Euler product identity, in logarithmic form, implies λ₀ < 1. -/
theorem lambda_lt_one {q l : ℝ} (hq : 4/17 ≤ q) (hq' : q < 1/2) (hl : 0 < l)
    (h : Real.log l / (1 - 2*q) + Real.log 2 = ∑' k, eulerTerm q k) : l < 1 := by
  have hn : Real.log l / (1-2*q) < 0 := by linarith only [h, (euler_series_lt hq hq').2]
  have hneg := (div_lt_iff₀ (show 0 < 1-2*q by linarith)).mp hn
  exact (Real.log_lt_log_iff hl one_pos).mp (by simpa using hneg)

open Set Filter Topology

/-- The logarithmic derivative formula for W₂ yields its strict decrease. -/
theorem strictAnti_cutoff {w : ℝ → ℝ}
    (hpos : ∀ q ∈ Ioc (0 : ℝ) (4/17), 0 < w q)
    (hd : ∀ q ∈ Ioc (0 : ℝ) (4/17),
      HasDerivAt (fun r => Real.log (w r)) (3*q*S (2*q) (q^2) - Real.log 2) q) :
    StrictAntiOn w (Ioc (0 : ℝ) (4/17)) := by
  have anti : StrictAntiOn (fun r => Real.log (w r)) (Ioc (0 : ℝ) (4/17)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      (fun q hq => (hd q hq).continuousAt.continuousWithinAt) ?_
    intro q hq
    have hq' : q ∈ Ioc (0 : ℝ) (4/17) := interior_subset hq
    rw [(hd q hq').deriv]
    exact sub_neg.mpr (derivative_series_lt hq'.1 hq'.2)
  intro q hq r hr hqr
  exact (Real.log_lt_log_iff (hpos r hr) (hpos q hq)).mp (anti hq hr hqr)

/-- If the second derivative at the origin is positive, an interior point
beats the left endpoint. Only the right derivative of F' is used. -/
theorem improve_origin {F G : ℝ → ℝ} {c : ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (G t) t)
    (hg : G 0 = 0) (hdg : HasDerivAt G c 0) (hc : 0 < c) :
    ∃ t ∈ Ioo (0 : ℝ) 1, F 0 < F t := by
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < G t := by
    filter_upwards [eventually_mem_nhdsWithin,
      hdg.tendsto_slope_zero_right.eventually (lt_mem_nhds hc)] with t ht he
    have ht' : 0 < t := ht
    simp only [zero_add, hg, sub_zero, smul_eq_mul] at he
    by_contra! hno
    exact he.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hno)
  obtain ⟨u, hu, hup⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset
    (s := {t | 0 < G t}) (show (0 : ℝ) < 1 by norm_num)).mp hp
  have hm : StrictMonoOn F (Icc (0 : ℝ) u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hd t ⟨ht.1, ht.2.trans hu.2⟩).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t ⟨ht.1.le, ht.2.le.trans hu.2⟩).deriv]
    exact hup ht
  obtain ⟨t, ht, htu⟩ := exists_between hu.1
  exact ⟨t, ⟨ht, htu.trans_le hu.2⟩, hm ⟨le_rfl, hu.1.le⟩ ⟨ht.le, htu.le⟩ ht⟩

/-- The §5 arc estimate, Euler's identity and the second derivative formula
yield the second comparison of Lemma 6.2. Here F is normalized by W₂. -/
theorem cutoff_compare {F G : ℝ → ℝ} {q l u v : ℝ}
    (hq : 4/17 ≤ q) (hq' : q < 1/2) (hl : 0 < l)
    (h : Real.log l / (1 - 2*q) + Real.log 2 = ∑' k, eulerTerm q k)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (G t) t)
    (hg : G 0 = 0) (hdg : HasDerivAt G ((1-l)/2) 0)
    (hu : 0 < u) (h₀ : F 0 = 1)
    (harc : ∀ t ∈ Ioo (0 : ℝ) 1, u * F t < max u v) : u < v := by
  have hl' := lambda_lt_one hq hq' hl h
  obtain ⟨t, ht, ht'⟩ := improve_origin hd hg hdg (by linarith)
  have hgt := mul_lt_mul_of_pos_left ht' hu
  rw [h₀, mul_one] at hgt
  exact (lt_max_iff.mp (hgt.trans (harc t ht))).resolve_left (lt_irrefl _)

end
end Lp.Bounds
end


/-! ## 08 · 从分析估计到临界点比较 -/
section
/-!
# Section 6. From Fourier and Euler estimates to the crossing theorem
The remaining analytic assumptions are collected in `ComparisonInputs`.
All comparisons use q = 1/p. The limits are taken over integer dimensions.
-/
open Set Filter Topology

namespace Lp

/-- The remainder estimate of Lemma 6.1 implies convergence as soon as
the normalized first lobe tends to 1. -/
theorem fourier_tail_limit {w P : ℕ → ℝ} (hp : Tendsto P atTop (𝓝 1))
    (herr : ∀ n : ℕ, 4 ≤ n →
      |w n - P n| ≤ Real.sqrt ((n : ℝ)/4) * (2/9)^(n-4) * (w 4-P 4)) :
    Tendsto w atTop (𝓝 1) := by
  let c := |w 4 - P 4| / (2/9)^4
  let b := fun n : ℕ => (n : ℝ) * (2/9)^n * c
  have hb : Tendsto b atTop (𝓝 0) := by
    have hg := tendsto_pow_const_mul_const_pow_of_lt_one 1
      (show (0 : ℝ) ≤ 2/9 by norm_num) (by norm_num)
    simpa only [b, pow_one, zero_mul] using hg.mul_const c
  have hdom : ∀ᶠ n in atTop, |w n - P n| ≤ b n := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hn' : 4 ≤ (n : ℝ) := by exact_mod_cast hn
    have hs : Real.sqrt ((n : ℝ)/4) ≤ n := by
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hpow : (2/9 : ℝ)^(n-4) = (2/9)^n / (2/9)^4 := by
      apply (eq_div_iff (by norm_num : (2/9 : ℝ)^4 ≠ 0)).mpr
      rw [← pow_add, Nat.sub_add_cancel hn]
    calc
      _ ≤ _ := herr n hn
      _ ≤ Real.sqrt ((n : ℝ)/4) * (2/9)^(n-4) * |w 4 - P 4| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ (n : ℝ) * (2/9)^(n-4) * |w 4 - P 4| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity)) (abs_nonneg _)
      _ = b n := by rw [hpow]; unfold b c; ring
  have hz : Tendsto (fun n => w n - P n) atTop (𝓝 0) := by
    have hn : Tendsto (fun n => -b n) atTop (𝓝 0) := by simpa using hb.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hn hb
      (hdom.mono fun n h => (abs_le.mp h).1) (hdom.mono fun n h => (abs_le.mp h).2)
  simpa only [sub_add_cancel, zero_add] using hz.add hp

/-- Inputs to the two comparisons, expressed at the derivative and integral
level. The strict inequalities between W₂ and W₃ are not assumed. -/
structure ComparisonInputs (W : ℕ → ℝ → ℝ) : Prop where
  cont_two : ContinuousOn (W 2) (Ioo 0 (1/2))
  origin : ∃ c : ℝ, 1 < c ∧ Tendsto (W 2) (𝓝[>] 0) (𝓝 c)
  positive : ∀ q ∈ Ioo (0 : ℝ) (1/2), 0 < W 2 q
  cont : ∀ {n}, 3 ≤ n → ContinuousOn (W n) (Ioo 0 (1/2))
  deriv_pos : ∀ {n}, 3 ≤ n → ∀ q ∈ Ioo (0 : ℝ) (1/2), 0 < deriv (W n) q
  inc_n : ∀ {q}, q ∈ Ioo (0 : ℝ) (1/2) → StrictMonoOn (fun n => W n q) (Ici 3)
  fourier : ∀ q ∈ Ioo (0 : ℝ) (1/2), ∃ P : ℕ → ℝ, Tendsto P atTop (𝓝 1) ∧
    ∀ n : ℕ, 4 ≤ n →
      |W n q - P n| ≤ Real.sqrt ((n : ℝ)/4) * (2/9)^(n-4) * (W 4 q - P 4)
  log_deriv : ∀ q ∈ Ioc (0 : ℝ) (4/17),
    HasDerivAt (fun r => Real.log (W 2 r)) (3*q*Bounds.S (2*q) (q^2) - Real.log 2) q
  origin_arc : ∀ q ∈ Ico (4/17 : ℝ) (1/2), ∃ (l : ℝ) (F G : ℝ → ℝ),
    0 < l ∧ (Real.log l / (1-2*q) + Real.log 2 = ∑' k, Bounds.eulerTerm q k) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (G t) t) ∧ G 0 = 0 ∧
    HasDerivAt G ((1-l)/2) 0 ∧ F 0 = 1 ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, W 2 q * F t < max (W 2 q) (W 3 q))

variable {W : ℕ → ℝ → ℝ}

theorem ComparisonInputs.toCrossing (h : ComparisonInputs W) : CrossingHyp W where
  cont_two := h.cont_two
  cont := h.cont
  near_zero := by
    obtain ⟨c, hc, hlim⟩ := h.origin
    exact hlim.eventually (lt_mem_nhds hc)
  inc_q := by
    intro n hn
    exact strictMonoOn_of_deriv_pos (convex_Ioo _ _) (h.cont hn)
      (fun q hq => h.deriv_pos hn q (interior_subset hq))
  inc_n := h.inc_n
  conv := by
    intro q hq
    obtain ⟨P, hp, herr⟩ := h.fourier q hq
    exact fourier_tail_limit hp herr
  dec_two := Bounds.strictAnti_cutoff
    (fun q hq => h.positive q ⟨hq.1, hq.2.trans_lt (by norm_num)⟩) h.log_deriv
  vs_three := by
    intro q hq
    obtain ⟨l, F, G, hl, he, hd, hg, hdg, h₀, harc⟩ := h.origin_arc q hq
    exact Bounds.cutoff_compare hq.1 hq.2 hl he hd hg hdg
      (h.positive q ⟨lt_of_lt_of_le (by norm_num) hq.1, hq.2⟩) h₀ harc

theorem ComparisonInputs.thresholds (h : ComparisonInputs W) :
    ∃ (p : ℕ → ℝ) (pInf : ℝ), Thresholds W p pInf :=
  exists_thresholds h.toCrossing

end Lp
end


/-! ## 09 · 附录中的定量结论 -/
section
/-!
# Appendix A • quantitative estimates

The inputs about the analytic functions are listed in `Crossings`, `LowTests`
and `HighTests`. The constants in the inequalities are exact rationals. In this
file `W n p` denotes the manuscript's Wₙ(1/p) (the variable here is **p**).
-/
namespace Lp.Bounds
noncomputable section

/-! ## Appendix A. Algebra in the main part and uniform estimate. -/

theorem moment_lower {θ η : ℝ} (ht : 0 < θ) (hu : θ ≤ 2/5)
    (h : 1 - 5/2 * θ ≤ 1 - 7/2 * η) :
    6*θ^2/7 ≤ (1-θ) * (θ - (1-θ)*η) := by
  have h₁ : 0 ≤ (1-θ)^2*(5*θ-7*η) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have h₂ : 0 ≤ θ * (1+θ) * (2-5*θ) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- Rational lower bound for dx/dz, after the analytic estimate. -/
theorem derivative_comparison {z : ℝ} (hu : z < 1) :
    1 + (64*z - 28*z^2)/(8-7*z)^2 ≤
      1/(1-z) + 3*z^2/(7*(1-z)^2) := by
  have h₁ : 0 < 1-z := by linarith
  have h₂ : 0 < 8-7*z := by linarith
  have h₃ : 0 < 52-49*z := by linarith
  have h : 0 ≤ z^2*(52-49*z)/(7*(1-z)^2*(8-7*z)^2) := by positivity
  have he : 1/(1-z) + 3*z^2/(7*(1-z)^2) - (1 + (64*z - 28*z^2)/(8-7*z)^2) =
      z^2*(52-49*z)/(7*(1-z)^2*(8-7*z)^2) := by
    have hm : 8 - z * 7 ≠ 0 := by linarith
    field_simp [h₁.ne', h₂.ne', hm]
    ring
  linarith

/-- Inversion step, with z = θΛ(s), x = θs and u = √(z/x). -/
theorem cubic_inverse {x z u : ℝ} (hx : 0 < x) (hz : z < 1) (hu : 0 ≤ u)
    (he : z = x * u^2) (hb : z + 4*z^2/(8-7*z) ≤ x) :
    u ≤ 1 - x/4 + 3*x^3/64 := by
  have hd : 0 < 8-7*z := by linarith
  have hz' : z ≤ x := le_trans (le_add_of_nonneg_right (by positivity)) hb
  have hu₂ : u^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ hx
    rw [← he, mul_one]
    exact hz'
  have hu₁ : u ≤ 1 := by nlinarith [sq_nonneg (u-1)]
  have hp := (div_le_iff₀ hd).mp (show 4*z^2/(8-7*z) ≤ x-z by linarith)
  rw [he] at hp
  have hall : x * (u^2*(7-3*u^2)) ≤ 8*(1-u^2) := by
    apply le_of_mul_le_mul_left _ hx
    linarith
  have hlow : 2*(1+u)*(1-3*(1-u)^2) ≤ u^2*(7-3*u^2) := by
    linarith [mul_nonneg (sq_nonneg (1-u)) (show 0 ≤ 4-3*u^2 by linarith)]
  have hhalf : x*(1-3*(1-u)^2) ≤ 4*(1-u) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(1+u) by positivity)
    linarith [mul_le_mul_of_nonneg_left hlow hx.le]
  by_cases hcase : 1-u ≤ x/4
  · have hsq : (1-u)^2 ≤ (x/4)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ x/4-(1-u) by linarith)
        (show 0 ≤ x/4+(1-u) by linarith)]
    linarith [mul_le_mul_of_nonneg_left hsq hx.le]
  · linarith [show 0 ≤ x^3 by positivity]

/-- Tangent bound for the differential inequality in Step 2. -/
theorem kappa_tangent {θ κ : ℝ} (hθ : 0 < θ) (hu : θ ≤ 2/5) :
    κ*(1-κ) - 3*θ/(7*(1-θ))*(1-κ)^2 ≤
      4*θ*(1-θ)/7 + (1-8*θ/7)*(κ-θ) := by
  have hm : 0 < 1-θ := by linarith
  have hp : 0 ≤ (7-4*θ)*(κ-θ)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  field_simp
  linarith

theorem coefficient_bounds {θ : ℝ} (hl : 10/27 < θ) (hu : θ ≤ 2/5) :
    0 < (4*θ*(1-θ)/7 - 5*θ^2/8)/12 ∧
    1 - 8*θ/7 < 25*θ/16 ∧
    25*θ/16 ≤ 2*θ - 21*θ^2/(32*(1-θ)) := by
  have ht : 0 < θ := by linarith
  have hm : 0 < 1-θ := by linarith
  have hp := mul_nonneg ht.le (show 0 ≤ 2-5*θ by linarith)
  refine ⟨?_, by linarith, ?_⟩
  · linarith
  · field_simp
    linarith

/-- The numerical bounds behind the uniform two-sided error estimate. -/
def beta (θ : ℝ) : ℝ := (4*θ*(1-θ)/7 - 5*θ^2/8)/12
def A (θ : ℝ) : ℝ := 3*θ/8

theorem uniform_constants {θ t : ℝ} (ht : 6 ≤ t) (hl : 10/27 < θ)
    (hu : θ ≤ 2/5) :
    315*θ^3/(512*t) + 0.009 < 1/60 ∧
    1/60 < A θ / (8+1/t) ∧
    (15*beta θ/4+1/400) / A θ < 1/8 := by
  have hθ : 0 < θ := by linarith
  have hp : 0 < t := by linarith
  have hA : 0 < A θ := by unfold A; positivity
  have hc : θ^3 ≤ (2/5 : ℝ)^3 := pow_le_pow_left₀ hθ.le hu 3
  refine ⟨?_, ?_, ?_⟩
  · rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity : (0:ℝ) < 512*t)]
    linarith
  · rw [lt_div_iff₀ (by positivity : (0:ℝ) < 8+1/t)]
    unfold A
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 6) ht]
  · have he : (15*beta θ/4+1/400) / A θ =
        10*(1-θ)/21 - 25*θ/48 + 1/(150*θ) := by
      unfold beta A
      field_simp
      ring
    rw [he]
    have hinv : 1/(150*θ) < 9/500 := by
      rw [div_lt_iff₀ (by positivity : (0:ℝ) < 150*θ)]
      linarith
    linarith

/-- Algebraic part of Lemma uniformdiag.
P denotes the integral up to the first zero. The asymmetric bounds for the
tail use the nonnegative even tail in dimension six. -/
theorem uniform_bound {θ t P w : ℝ} (ht : 6 ≤ t) (hl : 10/27 < θ)
    (hu : θ ≤ 2/5) (hw : w < 1)
    (hmain₁ : A θ/t - 315*θ^3/(512*t^3) ≤ 1-P)
    (hmain₂ : 1-P ≤ A θ/t + 15*beta θ/(4*t^2))
    (htail₁ : t^2*(w-P) ≤ 0.009) (htail₂ : t^2*(P-w) ≤ 1/400) :
    |A θ/(1-w) - t| < 1/8 := by
  have ht₀ : 0 < t := by linarith
  have hpos : 0 < A θ := by unfold A; linarith
  have hw₀ : 0 < 1-w := by linarith
  have ha : 0 < t-1/8 := by linarith
  have hb : 0 < t+1/8 := by linarith
  obtain ⟨h₁,h₂,h₃⟩ := uniform_constants ht hl hu
  have up : A θ/(t+1/8) < 1-w := by
    calc
      _ = A θ/t - (A θ/(8+1/t))/t^2 := by field_simp; ring
      _ < A θ/t - (315*θ^3/(512*t) + 0.009)/t^2 := by
        exact sub_lt_sub_left (div_lt_div_of_pos_right (h₁.trans h₂) (by positivity)) _
      _ ≤ 1-w := by
        have htail : w-P ≤ 0.009/t^2 :=
          (le_div_iff₀ (by positivity : 0 < t^2)).mpr (by linarith)
        rw [add_div, show 315*θ^3/(512*t)/t^2 = 315*θ^3/(512*t^3) by field_simp]
        linarith
  have low : 1-w < A θ/(t-1/8) := by
    calc
      _ ≤ A θ/t + (15*beta θ/4 + 1/400)/t^2 := by
        have htail : P-w ≤ (1/400)/t^2 :=
          (le_div_iff₀ (by positivity : 0 < t^2)).mpr (by linarith)
        rw [add_div (15*beta θ/4), show 15*beta θ/4/t^2 = 15*beta θ/(4*t^2)
          by field_simp]
        linarith
      _ < A θ/t + (1/8*A θ)/t^2 := by
        exact add_lt_add_left (div_lt_div_of_pos_right ((div_lt_iff₀ hpos).mp h₃)
          (by positivity : 0 < t^2)) _
      _ ≤ _ := by
        have ht' : 0 < t*8 - 1 := by linarith
        field_simp [ht']
        linarith
  have h₄ := (div_lt_iff₀ hw₀).mpr (show A θ < (t+1/8)*(1-w) by
    linarith [(div_lt_iff₀ hb).mp up])
  have h₅ := (lt_div_iff₀ hw₀).mpr (show (t-1/8)*(1-w) < A θ by
    linarith [(lt_div_iff₀ ha).mp low])
  rw [abs_lt]
  constructor <;> linarith

/-! ## Low-dimensional arithmetic. -/

theorem dirichlet_three {u : ℝ}
    (h₁ : 1 - 17/5 * (9/221) ≤ u)
    (h₂ : u ≤ 1 - 3 * (9/221) + 6 * (8/99 * (9/221))) :
    6/7 < u ∧ u < 9/10 := by
  constructor <;> linarith

/-- Dirichlet constants at (n,j,h) = (4,1,3) and (5,2,4), with the
upper values m_h = 6/5 and p = 10. The factorials are computed in ℕ. -/
theorem dirichlet_four_five :
    (6/5 : ℝ) * (3+10)*(3+20)*(3+30) *
      ((Nat.factorial 3 : ℝ)*(Nat.factorial 6 : ℝ)^3)/(Nat.factorial 24 : ℝ) < 1/100000 ∧
    (6/5 : ℝ) * (4+10)*(4+20)*(4+30) *
      (2^31*(Nat.factorial 4 : ℝ)*(Nat.factorial 8 : ℝ)^3)/(Nat.factorial 31 : ℝ) < 1/100000 := by
  norm_num [Nat.factorial]

/-- Comparison of the second derivatives in the error estimate for Γ. -/
theorem gamma_remainder_step {x : ℝ} (hx : 0 < x) :
    0 < 1/(6*x^3*(x+1)^3) ∧
    1/(6*x^3*(x+1)^3) < (1/x^5 - 1/(x+1)^5)/30 := by
  constructor
  · positivity
  · field_simp
    linarith [sq_nonneg x]

/-- Squared n-dependent part of the bound for the Fourier tail. -/
def tailFactor (n : ℕ) : ℝ := (n:ℝ)^5 / 21^(n-1)

theorem tailFactor_le {n m : ℕ} (hm : 6 ≤ m) (hmn : m ≤ n) :
    tailFactor n ≤ tailFactor m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    refine le_trans ?_ ih
    have hn : (6:ℝ) ≤ n := by exact_mod_cast hm.trans h
    have hpow : ((n:ℝ)+1)^5 ≤ 21*(n:ℝ)^5 := by
      calc
        _ ≤ (7/6*(n:ℝ))^5 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    unfold tailFactor
    rw [Nat.cast_succ, show n.succ - 1 = n - 1 + 1 by omega, pow_succ (21:ℝ) (n-1)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hpow (show (0:ℝ) ≤ 21^(n-1) by positivity)]

def bracket (C d t : ℝ) : ℝ :=
  C*t/(t-1) - 9/5*d*(1+t*d/(t+1))

theorem bracket_bound {C d t m : ℝ} (hC : C ≤ 0.59) (hd : 0 ≤ d)
    (hd₂ : d^2 = 1/21) (hm : 6 ≤ m) (ht : m ≤ t) :
    bracket C d t ≤ 0.59*m/(m-1) - 9/5*0.218 - 9/5*(1/21)*m/(m+1) := by
  have hs : 0.218 ≤ d := by nlinarith
  have ht₀ : 0 < t := by linarith
  have hm₀ : 0 < m := by linarith
  have hm₁ : 0 < m-1 := by linarith
  have ht₁ : 0 < t-1 := by linarith
  have ha : C*t/(t-1) ≤ 0.59*m/(m-1) := by
    calc
      _ ≤ 0.59*t/(t-1) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC ht₀.le) ht₁.le
      _ ≤ _ := by rw [div_le_div_iff₀ ht₁ hm₁]; linarith
  have hb : 9/5*(1/21)*m/(m+1) ≤ 9/5*(1/21)*t/(t+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have he : 9/5*d*(1+t*d/(t+1)) = 9/5*d + 9/5*(1/21)*t/(t+1) := by
    rw [← hd₂]
    ring
  unfold bracket
  linarith

/-- The bracket estimate applied to the appendix's integrated majorant.
The input t is the nonnegative prefactor and d = 1/√21. -/
theorem tail_constants {C d t E : ℝ} {n : ℕ}
    (hn : 6 ≤ n) (hC : C ≤ 0.59) (hd : 0 ≤ d) (hd₂ : d^2 = 1/21)
    (ht : 0 ≤ t) (ht₂ : 3.14*t^2 ≤ 2*tailFactor n)
    (h : (n:ℝ)^2*|E| ≤ t*bracket C d n) :
    (n:ℝ)^2*E ≤ 0.009 ∧ (7 ≤ n → (n:ℝ)^2*(-E) ≤ 1/400) := by
  have hg : (6:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · have h₁ := tailFactor_le (by decide : 6 ≤ 6) hn
    have h₂ : t ≤ 0.035 := by
      have hb : 2*tailFactor 6 < 3.14*0.035^2 := by norm_num [tailFactor]
      nlinarith only [h₁, hb, ht₂, sq_nonneg (t-0.035)]
    have h₃ : bracket C d n ≤ 0.243 := (bracket_bound hC hd hd₂ le_rfl hg).trans (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self E) (sq_nonneg _))
      (h.trans ((mul_le_mul_of_nonneg_left h₃ ht).trans (by linarith)))
  · intro hn'
    have h₁ := tailFactor_le (by decide : 6 ≤ 7) hn'
    have h₂ : t ≤ 0.0112 := by
      have hb : 2*tailFactor 7 < 3.14*0.0112^2 := by norm_num [tailFactor]
      nlinarith only [h₁, hb, ht₂, sq_nonneg (t-0.0112)]
    have h₃ : bracket C d n ≤ 0.222 :=
      (bracket_bound hC hd hd₂ (by norm_num : (6:ℝ) ≤ 7) (by exact_mod_cast hn')).trans
        (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_left (neg_le_abs E) (sq_nonneg _))
      (h.trans ((mul_le_mul_of_nonneg_left h₃ ht).trans (by linarith)))

/-! ## From explicit tests to the sharp constants. -/

def B (θ : ℝ → ℝ) (W : ℕ → ℝ → ℝ) (p : ℝ) : ℝ :=
  A (θ p)/(1-W 2 p)

/-- Section 6 hypotheses in the p variable. -/
structure Crossings (θ : ℝ → ℝ) (W : ℕ → ℝ → ℝ) (pn : ℕ → ℝ) (pInf : ℝ) : Prop where
  thetaPos : ∀ p, 17/4 ≤ p → 0 < θ p
  thetaInc : ∀ a b, 17/4 ≤ a → a < b → θ a < θ b
  twoInc   : ∀ a b, 17/4 ≤ a → a < b → W 2 a < W 2 b
  twoLt    : ∀ p, 17/4 ≤ p → (W 2 p < 1 ↔ p < pInf)
  diagLt   : ∀ n p, 3 ≤ n → 17/4 ≤ p → W n p < 1
  root     : ∀ n, 3 ≤ n → W n (pn n) = W 2 (pn n)
  left     : ∀ n p, 3 ≤ n → 17/4 ≤ p → W 2 p < W n p → p < pn n
  right    : ∀ n p, 3 ≤ n → 17/4 ≤ p → W n p < W 2 p → pn n < p
  range    : ∀ n, 3 ≤ n → 17/4 ≤ pn n ∧ pn n < pInf
  increasing : ∀ n k, 3 ≤ n → n ≤ k → pn n ≤ pn k

/-- The endpoint comparisons required from the convolution and Γ estimates.
They are hypotheses, independent of the claimed maxima. -/
structure LowTests (θ : ℝ → ℝ) (W : ℕ → ℝ → ℝ) : Prop where
  left3  : W 2 4.997 < W 3 4.997
  right3 : W 3 5 < W 2 5
  left4  : W 2 7.5 < W 4 7.5
  right4 : W 4 7.75 < W 2 7.75
  left5  : W 2 9.048 < W 5 9.048
  right5 : W 5 9.05 < W 2 9.05
  at3    : 2.7106 < B θ W 4.997 ∧ B θ W 5 < 2.7122
  at4    : 3.932 < B θ W 7.5 ∧ B θ W 7.75 < 4.074
  at5    : 4.868 < B θ W 9.048 ∧ B θ W 9.05 < 4.870
  at10   : W 2 10 < 1 ∧ B θ W 10 < 5.54

/-- Appendix A integral estimates required in large dimensions. -/
structure HighTests (θ : ℝ → ℝ) (W P : ℕ → ℝ → ℝ) : Prop where
  theta  : ∀ p, 10 ≤ p → 10/27 < θ p ∧ θ p ≤ 2/5
  first  : ∀ (n : ℕ) p, 6 ≤ n → 10 ≤ p →
    A (θ p)/n - 315*(θ p)^3/(512*(n:ℝ)^3) ≤ 1-P n p
  second : ∀ (n : ℕ) p, 6 ≤ n → 10 ≤ p →
    1-P n p ≤ A (θ p)/n + 15*beta (θ p)/(4*(n:ℝ)^2)
  majorant : ∀ (n : ℕ) p, 6 ≤ n → 10 ≤ p →
    ∃ C d t : ℝ, C ≤ 0.59 ∧ 0 ≤ d ∧ d^2 = 1/21 ∧ 0 ≤ t ∧
      3.14*t^2 ≤ 2*tailFactor n ∧ (n:ℝ)^2*|W n p-P n p| ≤ t*bracket C d n
  even6  : ∀ p, 10 ≤ p → P 6 p ≤ W 6 p

variable {θ : ℝ → ℝ} {W P : ℕ → ℝ → ℝ} {pn : ℕ → ℝ} {pInf : ℝ}

theorem B_strict (c : Crossings θ W pn pInf) {a b : ℝ}
    (ha : 17/4 ≤ a) (hab : a < b) (hb : b < pInf) :
    B θ W a < B θ W b := by
  have hA : 0 < A (θ a) := by unfold A; linarith [c.thetaPos a ha]
  have hB : A (θ a) < A (θ b) := by unfold A; linarith [c.thetaInc a b ha hab]
  have h₂ : 0 < 1 - W 2 b := by
    linarith [(c.twoLt b (ha.trans hab.le)).mpr hb]
  have h₁ : 1-W 2 b < 1-W 2 a := by linarith [c.twoInc a b ha hab]
  exact lt_trans (div_lt_div_of_pos_left hA h₂ h₁) (div_lt_div_of_pos_right hB h₂)

theorem high_estimate (c : Crossings θ W pn pInf) (h : HighTests θ W P)
    {n : ℕ} {p : ℝ} (hn : 6 ≤ n) (hp : 10 ≤ p) :
    |A (θ p)/(1-W n p) - (n:ℝ)| < 1/8 := by
  obtain ⟨C,d,t,hC,hd,hd₂,ht,ht₂,hmaj⟩ := h.majorant n p hn hp
  obtain ⟨tail6,tail7⟩ := tail_constants hn hC hd hd₂ ht ht₂ hmaj
  refine uniform_bound (t := n) (P := P n p) (by exact_mod_cast hn)
    (h.theta p hp).1 (h.theta p hp).2 (c.diagLt n p (by omega) (by linarith))
    (h.first n p hn hp) (h.second n p hn hp) tail6 ?_
  by_cases he : n = 6
  · subst n
    norm_num
    linarith [h.even6 p hp]
  · simpa only [neg_sub] using tail7 (by omega)

theorem p_six (c : Crossings θ W pn pInf) (l : LowTests θ W) (h : HighTests θ W P) :
    10 < pn 6 := by
  have est := (abs_lt.mp (high_estimate c h (n := 6) (p := 10)
    (by decide) (by norm_num))).1
  norm_num at est
  apply c.left 6 10 (by decide) (by norm_num)
  by_contra! hn
  have hθ : 0 < A (θ 10) := by unfold A; linarith [(h.theta 10 le_rfl).1]
  have hd : 0 < 1-W 2 10 := by linarith [l.at10.1]
  have hle : A (θ 10)/(1-W 6 10) ≤ B θ W 10 :=
    div_le_div_of_nonneg_left hθ.le hd (by linarith)
  linarith [l.at10.2]

theorem error_ge_six (c : Crossings θ W pn pInf) (l : LowTests θ W)
    (h : HighTests θ W P) {n : ℕ} (hn : 6 ≤ n) :
    |B θ W (pn n) - (n:ℝ)| < 1/8 := by
  have hp := (p_six c l h).le.trans (c.increasing 6 n (by decide) hn)
  unfold B
  rw [← c.root n (by omega)]
  exact high_estimate c h hn hp

theorem low_intervals (c : Crossings θ W pn pInf) (l : LowTests θ W) :
    (4.997 < pn 3 ∧ pn 3 < 5) ∧ (7.5 < pn 4 ∧ pn 4 < 7.75) ∧
    (9.048 < pn 5 ∧ pn 5 < 9.05) := by
  exact ⟨⟨c.left 3 _ (by decide) (by norm_num) l.left3,
          c.right 3 _ (by decide) (by norm_num) l.right3⟩,
        ⟨c.left 4 _ (by decide) (by norm_num) l.left4,
          c.right 4 _ (by decide) (by norm_num) l.right4⟩,
        ⟨c.left 5 _ (by decide) (by norm_num) l.left5,
          c.right 5 _ (by decide) (by norm_num) l.right5⟩⟩

theorem low_values (c : Crossings θ W pn pInf) (l : LowTests θ W) :
    (2.7106 < B θ W (pn 3) ∧ B θ W (pn 3) < 2.7122) ∧
    (3.932 < B θ W (pn 4) ∧ B θ W (pn 4) < 4.074) ∧
    (4.868 < B θ W (pn 5) ∧ B θ W (pn 5) < 4.870) := by
  have hi := (c.twoLt 10 (by norm_num)).mp l.at10.1
  obtain ⟨⟨h3,h3'⟩, ⟨h4,h4'⟩, ⟨h5,h5'⟩⟩ := low_intervals c l
  exact ⟨⟨l.at3.1.trans (B_strict c (by norm_num) h3 (by linarith)),
          (B_strict c (by linarith) h3' (by linarith)).trans l.at3.2⟩,
        ⟨l.at4.1.trans (B_strict c (by norm_num) h4 (by linarith)),
          (B_strict c (by linarith) h4' (by linarith)).trans l.at4.2⟩,
        ⟨l.at5.1.trans (B_strict c (by norm_num) h5 (by linarith)),
          (B_strict c (by linarith) h5' (by linarith)).trans l.at5.2⟩⟩

/-- A maximum value and the full equality case, without any convention on
the value of a supremum of an empty set. -/
def UniqueMaximum (f : ℕ → ℝ) (start winner : ℕ) (value : ℝ) : Prop :=
  start ≤ winner ∧ f winner = value ∧
    ∀ n, start ≤ n → n ≠ winner → f n < value

theorem UniqueMaximum.bound {f : ℕ → ℝ} {start winner : ℕ} {value : ℝ}
    (h : UniqueMaximum f start winner value) {n : ℕ} (hn : start ≤ n) :
    f n ≤ value := by
  by_cases he : n = winner
  · subst n
    exact h.2.1.le
  · exact (h.2.2 n hn he).le

theorem sharp_constants (c : Crossings θ W pn pInf) (l : LowTests θ W)
    (h : HighTests θ W P) :
    UniqueMaximum (fun n => |B θ W (pn n) - (n:ℝ)|) 3 3 (3-B θ W (pn 3)) ∧
    (0.2878 < 3-B θ W (pn 3) ∧ 3-B θ W (pn 3) < 0.2894) ∧
    UniqueMaximum (fun n => |B θ W (pn n) - (n:ℝ)|) 4 5 (5-B θ W (pn 5)) ∧
    (0.130 < 5-B θ W (pn 5) ∧ 5-B θ W (pn 5) < 0.132) := by
  obtain ⟨⟨h3,h3'⟩, ⟨h4,h4'⟩, ⟨h5,h5'⟩⟩ := low_values c l
  have hs : UniqueMaximum (fun n => |B θ W (pn n) - (n:ℝ)|) 4 5 (5-B θ W (pn 5)) := by
    refine ⟨by decide, ?_, ?_⟩
    · norm_num
      rw [abs_of_neg (by linarith : B θ W (pn 5)-5 < 0)]
      ring
    · intro n hn he
      by_cases h₄ : n = 4
      · subst n
        norm_num
        rw [abs_lt]
        constructor <;> linarith
      · exact (error_ge_six c l h (show 6 ≤ n by omega)).trans (by linarith)
  refine ⟨⟨by decide, ?_, ?_⟩, ⟨by linarith, by linarith⟩, hs, ⟨by linarith, by linarith⟩⟩
  · norm_num
    rw [abs_of_neg (by linarith : B θ W (pn 3)-3 < 0)]
    ring
  · intro n hn he
    exact lt_of_le_of_lt (hs.bound (show 4 ≤ n by omega)) (by linarith)

/-- The order argument used to locate the switching dimension. -/
theorem compare_threshold (c : Crossings θ W pn pInf) {n : ℕ} {p r : ℝ}
    (hn : 3 ≤ n) (hp : 17/4 ≤ p) (hp' : p < pInf)
    (err : |B θ W (pn n) - (n:ℝ)| < r) :
    ((n:ℝ) ≤ B θ W p - r → pn n < p) ∧
    (B θ W p + r ≤ (n:ℝ) → p < pn n) := by
  obtain ⟨lo,hi⟩ := abs_lt.mp err
  obtain ⟨hn₁,hn₂⟩ := c.range n hn
  constructor
  · intro hc
    rcases lt_trichotomy p (pn n) with h | h | h
    · linarith [B_strict c hp h hn₂]
    · rw [h] at hc
      linarith
    · exact h
  · intro hc
    rcases lt_trichotomy p (pn n) with h | h | h
    · exact h
    · rw [h] at hc
      linarith
    · linarith [B_strict c hn₁ h hp']

theorem locate (c : Crossings θ W pn pInf) (l : LowTests θ W)
    (h : HighTests θ W P) {p : ℝ} (hp : 17/4 ≤ p) (hp' : p < pInf) :
    (∀ n : ℕ, 3 ≤ n →
      ((n:ℝ) ≤ B θ W p - 0.29 → pn n < p) ∧
      (B θ W p + 0.29 ≤ (n:ℝ) → p < pn n)) ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n:ℝ) ≤ B θ W p - 0.132 → pn n < p) ∧
      (B θ W p + 0.132 ≤ (n:ℝ) → p < pn n)) := by
  obtain ⟨h₃, ⟨_,h₃'⟩, h₅, ⟨_,h₅'⟩⟩ := sharp_constants c l h
  constructor
  · intro n hn
    exact compare_threshold c hn hp hp' (lt_of_le_of_lt (h₃.bound hn) (by linarith))
  · intro n hn
    exact compare_threshold c (show 3 ≤ n by omega) hp hp'
      (lt_of_le_of_lt (h₅.bound hn) h₅')

/-- Any open interval of length at most one contains at most one
natural number. This covers r = 0.29 and r = 0.132 at b = B(p). -/
theorem at_most_one {b r : ℝ} (hr : 2*r ≤ 1) {n m : ℕ}
    (hn : b-r < (n:ℝ) ∧ (n:ℝ) < b+r)
    (hm : b-r < (m:ℝ) ∧ (m:ℝ) < b+r) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · have hgap : (n:ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
    linarith
  · exact h
  · have hgap : (m:ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
    linarith

end
end Lp.Bounds
end


/-! ## 10 · 临界指数与定位误差 -/
section
/-!
# Connecting Appendix A to the Section 6 crossing argument

Only the positivity and monotonicity of θ are additional inputs here.
The switch from q to p is part of the statement.
-/

namespace Lp.Bounds

variable {θ : ℝ → ℝ} {W : ℕ → ℝ → ℝ} {pn : ℕ → ℝ} {pInf : ℝ}

private theorem q_range {a : ℝ} (ha : 17/4 ≤ a) :
    1/a ∈ Set.Ioc (0 : ℝ) (4/17) := by
  have hp : 0 < a := by linarith
  exact ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith)⟩

theorem of_thresholds (h : CrossingHyp W) (k : Thresholds W pn pInf)
    (pos : ∀ p, 17/4 ≤ p → 0 < θ p)
    (inc : ∀ a b, 17/4 ≤ a → a < b → θ a < θ b) :
    Crossings θ (fun n p => W n (1/p)) pn pInf where
  thetaPos := pos
  thetaInc := inc
  twoInc := by
    intro a b ha hab
    exact h.dec_two (q_range (ha.trans hab.le)) (q_range ha)
      (one_div_lt_one_div_of_lt (by linarith) hab)
  twoLt := by
    intro p hp
    exact k.inf_above (by linarith : 2 < p)
  diagLt := by
    intro n p hn hp
    obtain ⟨hp₁,hp₂⟩ := q_range hp
    exact h.lt_one hn ⟨hp₁, by linarith⟩
  root := by
    intro n hn
    exact (k.tie hn (k.gt_two hn)).mpr rfl
  left := by
    intro n p hn hp
    exact (k.above hn (by linarith : 2 < p)).mp
  right := by
    intro n p hn hp
    exact (k.below hn (by linarith : 2 < p)).mp
  range := by
    intro n hn
    exact ⟨(k.lower hn).le, k.bounded hn⟩
  increasing := by
    intro n m hn hnm
    exact k.increasing.monotoneOn hn (hn.trans hnm) hnm

/-- Once Section 6 gives the roots, only the endpoint and integral tests
are needed beyond the properties of θ to conclude the sharp bounds. -/
theorem sharp_of_thresholds (h : CrossingHyp W) (k : Thresholds W pn pInf)
    (pos : ∀ p, 17/4 ≤ p → 0 < θ p)
    (inc : ∀ a b, 17/4 ≤ a → a < b → θ a < θ b)
    {P : ℕ → ℝ → ℝ}
    (l : LowTests θ (fun n p => W n (1/p)))
    (u : HighTests θ (fun n p => W n (1/p)) P) :
    let b := B θ (fun n p => W n (1/p))
    UniqueMaximum (fun n => |b (pn n) - (n:ℝ)|) 3 3 (3-b (pn 3)) ∧
    (0.2878 < 3-b (pn 3) ∧ 3-b (pn 3) < 0.2894) ∧
    UniqueMaximum (fun n => |b (pn n) - (n:ℝ)|) 4 5 (5-b (pn 5)) ∧
    (0.130 < 5-b (pn 5) ∧ 5-b (pn 5) < 0.132) :=
  sharp_constants (of_thresholds h k pos inc) l u

/-- The two limiting endpoint tests from the last paragraph of Appendix A.
These inequalities on W₂ still require the analytic bounds for Γ. -/
theorem limit_interval (k : Thresholds W pn pInf)
    (lo : W 2 (1/26.2645) < 1) (hi : 1 < W 2 (1/26.2655)) :
    26.2645 < pInf ∧ pInf < 26.2655 :=
  ⟨(k.inf_above (by norm_num : (2 : ℝ) < 26.2645)).mp lo,
   (k.inf_below (by norm_num : (2 : ℝ) < 26.2655)).mp hi⟩

end Lp.Bounds
end


/-! ## 11 · 主定理的条件证明 -/
/-! # Theorem 1.1, reduced to explicit analytic inputs
Only actual Euclidean volumes occur in the conclusion. The derivation
uses the seven inputs assembled in MainTheorem. The reduction is in ExactReduction.
-/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp

variable {n : ℕ} {p : ℝ}

def sigma (q : ℝ) : ℝ := √(Gamma (3*q) / Gamma q)
def G (p : ℝ) : ℝ := Gamma (1 + 1/p) / sigma (1/p) * √(2 / Real.pi)
def scale (n : ℕ) (p : ℝ) : ℝ := (volume (ballP (n-1) p)).toReal * G p
def W (k : ℕ) (q : ℝ) : ℝ := sectionVol (1/q) (diag k k) / scale k (1/q)

theorem G_pos (hp : 2 < p) : 0 < G p := by
  have hq : 0 < 1/p := by
    have : 0 < p := by linarith
    positivity
  have a := Real.Gamma_pos_of_pos hq
  have b := Real.Gamma_pos_of_pos (show 0 < 3*(1/p) by positivity)
  have c := Real.Gamma_pos_of_pos (show 0 < 1 + 1/p by positivity)
  unfold G sigma
  positivity

theorem scale_pos (n : ℕ) (hp : 2 < p) : 0 < scale n p :=
  mul_pos (ballVolume_pos _ (by linarith : 0 < p)) (G_pos hp)

theorem diagonal_identity (n : ℕ) (p : ℝ) :
    W n (1 / p) = sectionVol p (diag n n) / scale n p := by
  simp [W]

theorem planar_pair (hp : 2 < p) :
    sectionVol p (diag 2 2) / scale 2 p = (factor p)⁻¹ / G p := by
  have h : 0 < p := by linarith
  change sectionVol p (diag 2 2) / ((volume (ballP 1 p)).toReal * G p) = _
  have he : |diag 2 2 0| = |diag 2 2 1| := by
    apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs,sq_abs,Planar.diag_square,Planar.diag_square]
  have hd := (Planar.sharp_length hp Planar.unit_diag).2.mpr he
  rw [hd,Planar.unit_line_volume h,factor,inv_div]
  ring

theorem normalized_pair (m : ℕ) (hp : 2 < p) :
    sectionVol p (diag (m+2) 2) / scale (m+2) p = (factor p)⁻¹ / G p := by
  have hvol := ballVolume_pos (m+1) (show 0 < p by linarith)
  rw [pair_volume m (show 0 < p by linarith), scale]
  change _ / ((volume (ballP (m+1) p)).toReal * G p) = _
  rw [mul_comm (volume (ballP (m+1) p)).toReal, mul_div_mul_right _ _ hvol.ne']

/-- Smooth expression for the two-coordinate diagonal, valid up to q=0. -/
def pairLimitFn (q : ℝ) :=
  ((2:ℝ) ^ q / √2)⁻¹ /
    (Gamma (1+q) / √(Gamma (3*q+1)/(3*Gamma (q+1))) * √(2/Real.pi))

theorem q_domain {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) : 2 < 1/q :=
  (lt_div_iff₀ hq.1).mpr (by linarith [hq.2])

theorem W_two_eq {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) : W 2 q = pairLimitFn q := by
  have hq' := hq.1
  have he : Gamma (3*q+1) / (3*Gamma (q+1)) = Gamma (3*q) / Gamma q := by
    rw [Gamma_add_one (by positivity : 3*q ≠ 0), Gamma_add_one hq'.ne']
    have hg := Real.Gamma_pos_of_pos hq'
    field_simp
  unfold W
  rw [planar_pair (q_domain hq)]
  simp only [pairLimitFn, factor, G, sigma, one_div, inv_inv, he]

private theorem gamma_cont {x : ℝ} (hx : 0 < x) : ContinuousAt Gamma x := by
  apply DifferentiableAt.continuousAt (𝕜 := ℝ)
  apply Real.differentiableAt_Gamma
  intro k
  exact ne_of_gt (lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg k)) hx)

theorem pairLimit_cont {q : ℝ} (hq : 0 ≤ q) : ContinuousAt pairLimitFn q := by
  have ha : 0 < 3*q+1 := by positivity
  have hb : 0 < q+1 := by positivity
  have hc : 0 < 1+q := by positivity
  have hga := Gamma_pos_of_pos ha
  have hgb := Gamma_pos_of_pos hb
  have hgc := Gamma_pos_of_pos hc
  have ca : ContinuousAt (fun r => Gamma (3*r+1)) q :=
    (gamma_cont ha).comp (f := fun r => 3*r+1) (by fun_prop)
  have cb : ContinuousAt (fun r => Gamma (r+1)) q :=
    (gamma_cont hb).comp (f := fun r => r+1) (by fun_prop)
  have cc : ContinuousAt (fun r => Gamma (1+r)) q :=
    (gamma_cont hc).comp (f := fun r => 1+r) (by fun_prop)
  have cd : ContinuousAt (fun r : ℝ => (2 : ℝ) ^ r) q :=
    (Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).continuousAt
  have hx : 0 < √(Gamma (3*q+1) / (3*Gamma (q+1))) :=
    Real.sqrt_pos.mpr (div_pos hga (mul_pos (by norm_num) hgb))
  have hy : 0 < Gamma (1+q) / √(Gamma (3*q+1)/(3*Gamma (q+1))) * √(2/Real.pi) :=
    mul_pos (div_pos hgc hx) (Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos))
  have hz : 0 < (2:ℝ)^q / √2 := by positivity
  unfold pairLimitFn
  exact ((cd.div_const _).inv₀ hz.ne').div
    ((cc.div ((ca.div (continuousAt_const.mul cb)
      (mul_pos (show (0:ℝ) < 3 by norm_num) hgb).ne').sqrt)
      hx.ne').mul continuousAt_const) hy.ne'

theorem pairLimit_origin : ∃ c : ℝ, 1 < c ∧ Tendsto (W 2) (𝓝[>] 0) (𝓝 c) := by
  refine ⟨pairLimitFn 0, ?_, ?_⟩
  · have he : (pairLimitFn 0)^2 = Real.pi/3 := by
      simp only [pairLimitFn, Real.rpow_zero, mul_zero, zero_add, add_zero, Gamma_one, mul_one,
        div_pow, inv_pow, mul_pow, one_pow]
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3),
        Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2/Real.pi)]
      have := Real.pi_pos
      field_simp
    have hn : 0 ≤ pairLimitFn 0 := by
      simp only [pairLimitFn, Real.rpow_zero, mul_zero, zero_add, add_zero, Gamma_one]
      positivity
    nlinarith [Real.pi_gt_three]
  · apply (pairLimit_cont (le_refl (0 : ℝ))).continuousWithinAt.tendsto.congr'
    filter_upwards [eventually_mem_nhdsWithin, (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num) :
      ∀ᶠ q in 𝓝 (0:ℝ), q < 1/2).filter_mono nhdsWithin_le_nhds] with q hq hq'
    exact (W_two_eq ⟨hq,hq'⟩).symm

theorem W_two_positive {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/2)) : 0 < W 2 q := by
  unfold W
  rw [planar_pair (q_domain hq)]
  exact div_pos (inv_pos.mpr (factor_pos _)) (G_pos (q_domain hq))

/-- The true normalized three-dimensional arc. The extension by t² near
zero is the even extension used in the calculation of the second derivative. -/
def arcThree (q t : ℝ) : ℝ :=
  sectionVol (1/q) (arc 3 (t^2)) / sectionVol (1/q) (diag 3 2)

/-- Open analytic estimates for the present manuscript. -/
structure AnalyticInputs : Prop where
  balancing : ∀ {n : ℕ} {p : ℝ}, 3 ≤ n → 2 < p → BalanceInput n p
  arc_estimates : ∀ {n : ℕ} {p : ℝ}, 3 ≤ n → 2 < p →
    ArcInputs n p (fun s => sectionVol p (arc n s))
  deriv_pos : ∀ {n}, 3 ≤ n → ∀ q ∈ Ioo (0 : ℝ) (1/2), 0 < deriv (W n) q
  inc_n : ∀ {q}, q ∈ Ioo (0 : ℝ) (1/2) → StrictMonoOn (fun n => W n q) (Ici 3)
  fourier : ∀ q ∈ Ioo (0 : ℝ) (1/2), ∃ P : ℕ → ℝ, Tendsto P atTop (𝓝 1) ∧
    ∀ n : ℕ, 4 ≤ n →
      |W n q - P n| ≤ Real.sqrt ((n : ℝ)/4) * (2/9)^(n-4) * (W 4 q - P 4)
  log_deriv : ∀ q ∈ Ioc (0 : ℝ) (4/17),
    HasDerivAt (fun r => Real.log (W 2 r)) (3*q*Bounds.S (2*q) (q^2) - Real.log 2) q
  curvature : ∀ q ∈ Ico (4/17 : ℝ) (1/2), ∃ (l : ℝ) (g : ℝ → ℝ),
    0 < l ∧ (Real.log l / (1-2*q) + Real.log 2 = ∑' k, Bounds.eulerTerm q k) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (arcThree q) (g t) t) ∧ g 0 = 0 ∧
    HasDerivAt g ((1-l)/2) 0

end Lp
end
