import Restore5Primitive

/-! The interval ε-δ formulation of absolute continuity for both
zero-extended branches, deduced from the integral representatives. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace Lp.Overlap.Manuscript
variable {q R ε : ℝ} {f : ℝ → ℝ}

def IntervalAC (f : ℝ → ℝ) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (a b : ℕ → ℝ),
      (∀ i ∈ Finset.range n, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ R) →
      Set.Pairwise (↑(Finset.range n)) (fun i j => Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j))) →
      (∑ i ∈ Finset.range n, (b i - a i)) < δ →
      (∑ i ∈ Finset.range n, |f (b i) - f (a i)|) < ε

private theorem truncate_tail (hi : IntegrableOn f (Ioc 0 R)) (hε : 0 < ε) :
    ∃ (M : ℝ) (h : ℝ → ℝ), 0 < M ∧ IntegrableOn h (Ioc 0 R) ∧
      (∀ x, 0 ≤ h x) ∧ (∀ x, ‖f x‖ ≤ h x + M) ∧
      (∫ x in Ioc 0 R, h x) < ε := by
  let F (n : ℕ) (x : ℝ) := max (‖f x‖-(n:ℝ)) 0
  have hp (n : ℕ) (x : ℝ) : 0 ≤ F n x := le_max_right _ _
  have hb (n : ℕ) (x : ℝ) : ‖F n x‖ ≤ ‖f x‖ := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hp n x)]
    exact max_le (sub_le_self _ (by positivity)) (norm_nonneg _)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (Ioc 0 R)) :=
    (hi.integrable.aestronglyMeasurable.norm.sub aestronglyMeasurable_const).sup
      aestronglyMeasurable_const
  have hl (x : ℝ) : Tendsto (fun n => F n x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ‖f x‖)] with n hn
    exact (max_eq_right (sub_nonpos.mpr hn)).symm
  have h := tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ))
    (fun x => ‖f x‖) hm hi.integrable.norm (fun n => Eventually.of_forall (hb n))
      (Eventually.of_forall hl)
  rw [integral_zero] at h
  obtain ⟨n,hn,hn'⟩ := ((h.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  refine ⟨n,F n,by exact_mod_cast hn',hi.integrable.norm.mono' (hm n)
    (Eventually.of_forall (hb n)),hp n,?_,hn⟩
  exact fun x => sub_le_iff_le_add.mp (le_max_left _ _)

private theorem increment_le {a b M : ℝ} {h : ℝ → ℝ} (hr : Recovers f a b)
    (ha : a ≤ b) (hi : IntegrableOn h (Ioc a b)) (hb : ∀ x, ‖deriv f x‖ ≤ h x + M) :
    |f b - f a| ≤ (∫ x in Ioc a b, h x) + (b-a)*M := by
  have hj : IntegrableOn (fun _ : ℝ => M) (Ioc a b) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hk := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp hr.1
  rw [← hr.2,intervalIntegral.integral_of_le ha,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have he : (∫ x in Ioc a b, h x + M) = (∫ x in Ioc a b, h x) + (b-a)*M := by
    rw [integral_add hi.integrable hj.integrable,setIntegral_const,smul_eq_mul,
      Real.volume_real_Ioc_of_le ha]
  rw [← he]
  exact integral_mono hk.integrable.norm (hi.integrable.add hj) hb

theorem recovers_absolute (hR : 0 ≤ R)
    (hr : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → Recovers f x y) :
    IntervalAC f R := by
  intro ε hε
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp (hr le_rfl hR).1
  obtain ⟨M,h,hM,hint,hp,hb,he⟩ := truncate_tail hi (half_pos hε)
  refine ⟨ε/2/M,by positivity,?_⟩
  intro n a b ha hd hl
  let t := Finset.range n
  let S := fun i => Ioc (a i) (b i)
  have hs (i) (hi : i ∈ t) : S i ⊆ Ioc 0 R :=
    Ioc_subset_Ioc (ha i hi).1 (ha i hi).2.2
  have hu : (⋃ i ∈ t, S i) ⊆ Ioc 0 R := iUnion₂_subset hs
  have hj (i) (hi : i ∈ t) : IntegrableOn h (S i) := hint.mono_set (hs i hi)
  have hk := setIntegral_mono_set hint (Eventually.of_forall hp)
    (show (⋃ i ∈ t, S i) ≤ᵐ[volume] Ioc 0 R from Eventually.of_forall fun _ => @hu _)
  rw [integral_biUnion_finset t (s := S) (fun _ _ => measurableSet_Ioc) hd hj] at hk
  calc
    _ ≤ ∑ i ∈ t, ((∫ x in S i, h x) + (b i-a i)*M) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hx,hxy,_⟩ := ha i hi
      exact increment_le (hr hx (hx.trans hxy)) hxy (hj i hi) hb
    _ < ε := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul]
      have ht : (∑ i ∈ t, (b i-a i))*M < ε/2 := (lt_div_iff₀ hM).mp hl
      linarith only [ht,hk,he]

theorem N_absolute (hq : q ∈ Ioo (0:ℝ) (1/2)) (hR : 0 ≤ R) :
    IntervalAC (N q) R := recovers_absolute hR (fun hx hy => N_AC hq hx hy)

theorem L_absolute (hq : q ∈ Ioo (0:ℝ) (1/2)) (hR : 0 ≤ R) :
    IntervalAC (L q) R := recovers_absolute hR (fun hx hy => L_AC hq hx hy)

/-- A single δ works for all finite disjoint families on the half-axis,
with no upper bound on their endpoints. -/
def HalfLineAC (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (a b : ℕ → ℝ),
      (∀ i ∈ Finset.range n, 0 ≤ a i ∧ a i ≤ b i) →
      Set.Pairwise (↑(Finset.range n)) (fun i j => Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j))) →
      (∑ i ∈ Finset.range n, (b i - a i)) < δ →
      (∑ i ∈ Finset.range n, |f (b i) - f (a i)|) < ε

theorem IntervalAC.constant_tail (h : IntervalAC f R) (hR : 0 ≤ R)
    (ht : ∀ x, R ≤ x → f x = 0) : HalfLineAC f := by
  intro ε hε
  obtain ⟨δ,hδ,hf⟩ := h ε hε
  refine ⟨δ,hδ,?_⟩
  intro n a b ha hd hl
  have sub (i : ℕ) : Ioc (min (a i) R) (min (b i) R) ⊆ Ioc (a i) (b i) := by
    intro x hx
    obtain ⟨hb,hx'⟩ := le_min_iff.mp hx.2
    exact ⟨(min_lt_iff.mp hx.1).resolve_right hx'.not_gt,hb⟩
  have eq (x : ℝ) : f (min x R) = f x := by
    rcases le_total x R with hx|hx
    · rw [min_eq_left hx]
    rw [min_eq_right hx,ht R le_rfl,ht x hx]
  have len : (∑ i ∈ Finset.range n, (min (b i) R - min (a i) R)) < δ := by
    refine lt_of_le_of_lt (Finset.sum_le_sum ?_) hl
    intro i hi
    rcases le_total (a i) R with hx|hx
    · rw [min_eq_left hx]
      exact sub_le_sub (min_le_left _ _) le_rfl
    rw [min_eq_right hx,min_eq_right (hx.trans (ha i hi).2),sub_self]
    exact sub_nonneg.mpr (ha i hi).2
  have hh := hf n (fun i => min (a i) R) (fun i => min (b i) R)
    (fun i hi => ⟨le_min (ha i hi).1 hR,min_le_min (ha i hi).2 le_rfl,min_le_right _ _⟩)
    (fun {i} hi {j} hj hij => (hd hi hj hij).mono (sub i) (sub j)) len
  simpa only [eq] using hh

theorem branches_absolute (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    HalfLineAC (N q) ∧ HalfLineAC (L q) := by
  have hq' : q < 1 := by linarith [hq.2]
  have hb := (zero_lt_one.trans (b_gt hq')).le
  exact ⟨(N_absolute hq hb).constant_tail hb (fun _ hx => (vanish hq.1 hq' hx).2),
    (L_absolute hq hb).constant_tail hb (fun _ hx => (vanish hq.1 hq' hx).1)⟩

theorem HalfLineAC.continuousAt (h : HalfLineAC f) {z : ℝ} (hz : 0 < z) :
    ContinuousAt f z := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hf⟩ := h ε hε
  refine ⟨min δ z,lt_min hδ hz,?_⟩
  intro u hu
  rw [Real.dist_eq,lt_min_iff] at hu
  have hu₀ : 0 ≤ u := by linarith [(abs_lt.mp hu.2).1]
  have one (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hd : y-x < δ) :
      |f y - f x| < ε := by
    have hp : Set.Pairwise (↑(Finset.range 1)) (fun _ _ : ℕ => Disjoint (Ioc x y) (Ioc x y)) := by
      intro i hi j hj hij
      have hi' : i = 0 := by simpa using hi
      have hj' : j = 0 := by simpa using hj
      exact (hij (hi'.trans hj'.symm)).elim
    simpa using hf 1 (fun _ => x) (fun _ => y) (fun _ _ => ⟨hx,hxy⟩) hp (by simpa using hd)
  rw [Real.dist_eq]
  rcases le_total z u with he|he
  · exact one z u hz.le he (abs_lt.mp hu.1).2
  rw [abs_sub_comm]
  exact one u z hu₀ he (by linarith [(abs_lt.mp hu.1).1])
end Lp.Overlap.Manuscript
end

#print axioms Lp.Overlap.Manuscript.N_absolute
#print axioms Lp.Overlap.Manuscript.L_absolute
