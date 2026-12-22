import Restore5Tonelli
import Restore5AC
import OverlapU

/-! §5, 1376–1384. Absolute continuity before multiplying the primitive
by the singular Beta weight. -/

noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap.Manuscript
variable {q r z t x y R : ℝ}

def scalePrimitive (q r z : ℝ) := z * L q (r/z^q)
def rawPrimitive (q r z : ℝ) := scalePrimitive q r z - z * L q r

theorem scale_cont (hq : q ∈ Ioo (0:ℝ) (1/2)) (r : ℝ) :
    ContinuousOn (scalePrimitive q r) (Ici 0) := by
  have hc := L_cont hq.1 (by linarith [hq.2])
  intro t ht₀
  apply ContinuousAt.continuousWithinAt
  by_cases ht : t = 0
  · subst t
    rw [ContinuousAt,show scalePrimitive q r 0 = 0 by simp [scalePrimitive]]
    have h : Tendsto (fun x : ℝ => ‖x‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.norm.tendsto (0:ℝ))
    refine squeeze_zero_norm' (Eventually.of_forall fun z => ?_) h
    have hv := L_bounds hq.1 (by linarith [hq.2]) (r/z^q)
    rw [scalePrimitive,norm_mul,Real.norm_of_nonneg hv.1]
    exact mul_le_of_le_one_right (norm_nonneg _) hv.2
  have hp := Real.rpow_pos_of_pos (lt_of_le_of_ne (mem_Ici.mp ht₀) (Ne.symm ht)) q
  unfold scalePrimitive
  fun_prop (disch := first | exact hp.ne' | exact ht | exact Or.inl ht | exact hq.1.le)

theorem scale_recovers (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : 0 < r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : Recovers (scalePrimitive q r) x y := by
  have hq' : q < 1 := by linarith [hq.2]
  have hp := zero_lt_one.trans (b_gt hq')
  let a := (r/b q)^(1/q)
  have ha : 0 < a := Real.rpow_pos_of_pos (div_pos hr hp) _
  have step (u v : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) (hne : ∀ z ∈ Ioo u v, z ≠ a) :
      Recovers (scalePrimitive q r) u v := by
    have hd (z : ℝ) (hz : z ∈ Ioo u v) :
        HasDerivAt (scalePrimitive q r) (-deriv (N q) (r/z^q)) z := by
      have hz₀ := hu.trans_lt hz.1
      apply scaled_L_derivative hq hr hz₀
      intro he
      have ht : r/b q = z^q := (div_eq_iff hp.ne').mpr (by
        rw [mul_comm];exact (div_eq_iff (Real.rpow_pos_of_pos hz₀ q).ne').mp he)
      apply hne z hz
      rw [show a = (r/b q)^(1/q) from rfl,ht,← Real.rpow_mul hz₀.le,
        mul_one_div_cancel hq.1.ne',Real.rpow_one]
    have hc : ContinuousOn (scalePrimitive q r) (Icc u v) :=
      (scale_cont hq r).mono (fun _ hz => hu.trans hz.1)
    have hi : IntervalIntegrable (deriv (scalePrimitive q r)) volume u v := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hv).mpr
      refine intervalIntegral.integrableOn_deriv_of_nonneg hc
        (fun _ hz => (hd _ hz).differentiableAt.hasDerivAt) ?_
      intro z hz
      rw [(hd z hz).deriv,neg_nonneg]
      have hz₀ := div_pos hr (Real.rpow_pos_of_pos (hu.trans_lt hz.1) q)
      rcases lt_or_ge (r/z^q) (b q) with h|h
      · exact (N_deriv_neg hq ⟨hz₀,h⟩).le
      have hm : IsLocalMin (N q) (r/z^q) := Eventually.of_forall fun w =>
        (vanish hq.1 hq' h).2.trans_le (N_bounds hq.1 hq' w).1
      exact hm.deriv_eq_zero.le
    exact ⟨hi,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv hc
      (fun _ hz => (hd _ hz).differentiableAt.hasDerivAt) hi⟩
  have he (t : ℝ) (ht : 0 ≤ t) : Recovers (scalePrimitive q r) 0 t := by
    rcases le_total t a with h|h
    · exact step _ _ le_rfl ht (fun _ hz => (hz.2.trans_le h).ne)
    exact (step _ _ le_rfl ha.le (fun _ hz => hz.2.ne)).add
      (step _ _ ha.le h (fun _ hz => hz.1.ne'))
  exact (he x hx).rev.add (he y hy)

variable {ε : ℝ} {f g : ℝ → ℝ}
private theorem cut_tail (hi : IntegrableOn f (Ioc 0 R)) (hε : 0 < ε) :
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

private theorem ac_increment_le {a b M : ℝ} {h : ℝ → ℝ} (hr : IntervalIntegrable g volume a b ∧ (∫ z in a..b, g z) = f b - f a)
    (ha : a ≤ b) (hi : IntegrableOn h (Ioc a b)) (hb : ∀ x, ‖g x‖ ≤ h x + M) :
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

theorem integral_absolute (hR : 0 ≤ R)
    (hr : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → IntervalIntegrable g volume x y ∧
      (∫ z in x..y, g z) = f y - f x) :
    IntervalAC f R := by
  intro ε hε
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp (hr le_rfl hR).1
  obtain ⟨M,h,hM,hint,hp,hb,he⟩ := cut_tail hi (half_pos hε)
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
      exact ac_increment_le (hr hx (hx.trans hxy)) hxy (hj i hi) hb
    _ < ε := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul]
      have ht : (∑ i ∈ t, (b i-a i))*M < ε/2 := (lt_div_iff₀ hM).mp hl
      linarith only [ht,hk,he]

theorem raw_absolute (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : 0 < r) (hR : 0 ≤ R) :
    IntervalAC (rawPrimitive q r) R := by
  apply integral_absolute (g := fun t => deriv (scalePrimitive q r) t - L q r) hR
  intro u v hu hv
  obtain ⟨hi,he⟩ := scale_recovers hq hr hu hv
  have hj : IntervalIntegrable (fun _ => L q r) volume u v := intervalIntegrable_const
  refine ⟨hi.sub hj,?_⟩
  rw [intervalIntegral.integral_sub hi hj,he,intervalIntegral.integral_const,smul_eq_mul]
  unfold rawPrimitive
  ring

theorem U_absolute (hq : q ∈ Ioo (0:ℝ) (1/2)) (hR : 0 ≤ R) :
    IntervalAC (U q) R := by
  apply integral_absolute (g := fun t => -negAverage q t) hR
  intro u v hu hv
  obtain ⟨hi,he⟩ := U_tonelli hq hu
  obtain ⟨hj,he'⟩ := U_tonelli hq hv
  have hk := hi.symm.trans hj
  refine ⟨hk.neg,?_⟩
  rw [intervalIntegral.integral_neg]
  linarith only [intervalIntegral.integral_add_adjacent_intervals hi hk,he,he']

theorem raw_bounds (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hz : z ∈ Ioo (0:ℝ) 1) (ht : r ≤ t) (ht' : t < 1) :
    ‖rawPrimitive q r z‖ ≤ z ∧ ‖rawPrimitive q r z‖ ≤ (1-z)*(1/(1-t)) := by
  have hl := L_bounds hq.1 (by linarith [hq.2]) (r/z^q)
  have hr' := L_bounds hq.1 (by linarith [hq.2]) r
  have hw := weight_pos hq.2 0 hz
  have hp := sub_pos.mpr hz.2
  constructor
  · rw [rawPrimitive,scalePrimitive,← mul_sub,norm_mul,Real.norm_of_nonneg hz.1.le]
    exact mul_le_of_le_one_right hz.1.le (by rw [Real.norm_eq_abs,abs_le]; constructor <;>
      linarith [hl.1,hl.2,hr'.1,hr'.2])
  have he : weight q 0 z * rawPrimitive q r z = (1-z)*fullLoss q r z := by
    rw [rawPrimitive,scalePrimitive,fullLoss,factor]
    field_simp
  apply le_of_mul_le_mul_left _ hw
  rw [← Real.norm_of_nonneg hw.le,← norm_mul,he,norm_mul,Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg hw.le,mul_left_comm (weight q 0 z)]
  exact mul_le_mul_of_nonneg_left (fullLoss_bound hq hr hz ht ht') hp.le

end Lp.Overlap.Manuscript
end
#print axioms Lp.Overlap.Manuscript.raw_absolute
#print axioms Lp.Overlap.Manuscript.U_absolute
#print axioms Lp.Overlap.Manuscript.raw_bounds
