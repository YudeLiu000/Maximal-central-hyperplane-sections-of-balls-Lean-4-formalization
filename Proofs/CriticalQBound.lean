import CriticalQSmall

/-!
# The upper logarithmic derivative bound on Q

The two uses of Cauchy--Schwarz can be combined into one pointwise
quadratic bound before integration.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Lp.Overlap
variable {q r s : ℝ}

def k (q s : ℝ) := (1-s^(1/q))^(-2*q)
def xi (q r s : ℝ) := s^2 * LStar q (r*s)
def numerator (q r s : ℝ) := k q s * deriv (xi q r) s
def denominator (q r s : ℝ) := k q s * xi q r s / s
def gapTerm (q r s : ℝ) := (1-s^2)*numerator q r s
def edgeTerm (q r s : ℝ) :=
  2 * (1-(1-s^2)/(1-s^(1/q))) * denominator q r s
def T (q r : ℝ) := 4+(1-delta q r) + r*deriv (Q q) r/Q q r

def middle (q : ℝ) := 1/2 + q
def c (q : ℝ) := 2-5/2*j q
def gap (q d : ℝ) := d * (c q * middle q + j q*d*(middle q)^2)
def gradient (q d : ℝ) := d * (c q + 2*j q*d*middle q)

theorem middle_facts (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : 0 < slope0 q) :
    0 < c q ∧ 0 < middle q ∧ 2*q ≤ middle q ^ 2 ∧
      1-2*q*j q < c q * middle q := by
  obtain ⟨hj,hq'⟩ := slope_pos hq hs
  obtain ⟨hj₀,_,he⟩ := j_facts hq
  unfold c middle
  refine ⟨by linarith,by linarith [hq.1],by nlinarith [sq_nonneg (1/2-q)],?_⟩
  linarith only [he,mul_pos hj₀ (show 0 < 3/4-5/2*q by linarith)]

theorem gap_gt (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : 0 < slope0 q) {d : ℝ} (hd : 0 < d) :
    d - threshold q d < gap q d := by
  obtain ⟨_,_,hm,hc⟩ := middle_facts hq hs
  have hj := (j_facts hq).1
  unfold threshold gap
  linarith only [mul_lt_mul_of_pos_left hc hd,
    mul_le_mul_of_nonneg_left hm (mul_pos hj (sq_pos_of_pos hd)).le]

theorem gradient_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : 0 < slope0 q) {d : ℝ} (hd : 0 < d) :
    0 < gradient q d := by
  obtain ⟨hc,hm,_⟩ := middle_facts hq hs
  have hj := (j_facts hq).1
  unfold gradient
  positivity

theorem quadratic_gap (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : 0 < slope0 q)
    {D d u A B : ℝ} (hd : 0 < d) (hD : d*s^2 ≤ D)
    (hu : c q * D + j q*D^2 ≤ 3-u)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (he : A = (2+u)*B) (t : ℝ) :
    (gap q d + gradient q d*(1-middle q))*A - gradient q d*((1-s^2)*A) ≤
      (5-2*t)*A+t^2*B := by
  have hj := (j_facts hq).1
  obtain ⟨hc,hm,_⟩ := middle_facts hq hs
  have hlow : gap q d + gradient q d*(s^2-middle q) ≤ 3-u := by
    unfold gap gradient
    linarith only [hu,mul_le_mul_of_nonneg_left hD hc.le,
      mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 2*j q*d*middle q),
      mul_nonneg hj.le (sq_nonneg (D-d*middle q))]
  have ha' := mul_le_mul_of_nonneg_right hlow ha
  rw [he] at ha' ⊢
  linarith only [ha',mul_nonneg (sq_nonneg (2+u-t)) hb]

theorem scaled_unit (hr : r ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1) :
    r*s ∈ Ioo (0:ℝ) 1 :=
  ⟨mul_pos hr.1 hs.1, (mul_lt_of_lt_one_right hr.1 hs.2).trans hr.2⟩

theorem scaled_delta (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) 1) (hφ : MonotoneOn (Phi q) (Ioo 0 1)) :
    delta q r * s^2 ≤ delta q (r*s) := by
  have hr' := scaled_unit hr hs
  have hδ := (delta_range hq hr).1
  have hδ' := (delta_range hq hr').1
  have h₁ : 0 < (r*s)^2 := sq_pos_of_pos hr'.1
  have h₂ : 0 < r^2 := sq_pos_of_pos hr.1
  have he := hφ (show (r*s)^2 ∈ Ioo (0:ℝ) 1 from ⟨h₁,pow_lt_one₀ hr'.1.le hr'.2 (by decide)⟩)
    (show r^2 ∈ Ioo (0:ℝ) 1 from ⟨h₂,pow_lt_one₀ hr.1.le hr.2 (by decide)⟩)
    (pow_le_pow_left₀ hr'.1.le (mul_le_of_le_one_right hr.1.le hs.2.le) _)
  rw [Phi,Phi,if_neg h₁.ne',if_neg h₂.ne',Real.sqrt_sq hr'.1.le,Real.sqrt_sq hr.1.le,
    div_le_div_iff₀ hδ' hδ] at he
  apply le_of_mul_le_mul_left _ h₂
  linarith only [he]

theorem denominator_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) 1) : 0 < denominator q r s := by
  have hv := scaled_unit hr hs
  have hp := Real.rpow_lt_one hs.1.le hs.2 (one_div_pos.mpr hq.1)
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hp) _)
    (mul_pos (sq_pos_of_pos hs.1) (mul_pos (delta_range hq hv).1 (L_pos_unit hq hv)))) hs.1

theorem numerator_eq (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) 1) (hd : DifferentiableAt ℝ (LStar q) (r*s)) :
    numerator q r s = (2+wStar q (r*s))*denominator q r s := by
  have hv := scaled_unit hr hs
  have hl : 0 < LStar q (r*s) :=
    mul_pos (delta_range hq hv).1 (L_pos_unit hq hv)
  let g := fun u : ℝ => r*u
  have hd' : HasDerivAt (LStar q) (deriv (LStar q) (r*s)) (g s) := hd.hasDerivAt
  have h₁ : HasDerivAt (fun u => LStar q (r*u)) (deriv (LStar q) (r*s)*(r*1)) s :=
    hd'.comp s ((hasDerivAt_id' s).const_mul r)
  have h₂ := ((hasDerivAt_id' s).fun_pow 2).mul h₁
  have hs₀ := hs.1
  rw [numerator, show deriv (xi q r) s = _ from h₂.deriv, denominator,xi,wStar]
  norm_num
  generalize LStar q (r*s) = a at hl ⊢
  field_simp

theorem edge_bound (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    edgeTerm q r s ≤ 2*(1-2*q)*denominator q r s := by
  have ht := pow_unit (one_div_pos.mpr hq.1) hs
  have h := power_drop ht.1.le (by linarith [hq.1] : 0 ≤ 2*q) (by linarith [hq.2])
  rw [← Real.rpow_mul hs.1.le, show (1/q)*(2*q) = 2 by
    have h₀ := hq.1;field_simp, Real.rpow_two] at h
  exact mul_le_mul_of_nonneg_right (by
    linarith only [(le_div_iff₀ (sub_pos.mpr ht.2)).mpr h])
    (denominator_pos hq hr hs).le


/-- Hypotheses from the inverse-branch estimates and the two differentiations
of the Q integral. The derived inequalities in Q are conclusions below. -/
structure QIdentities (q r : ℝ) : Prop where
  phi : MonotoneOn (Phi q) (Ioo 0 1)
  smooth : ∀ v ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ (LStar q) v
  positive : ∀ v ∈ Ioo (0:ℝ) 1, 0 ≤ wStar q v
  estimate : ∀ v ∈ Ioo (0:ℝ) 1,
    c q * delta q v + j q*(delta q v)^2 ≤ 3-wStar q v
  log_derivative : T q r = (∫ s in Ioo (0:ℝ) 1, numerator q r s) /
    (∫ s in Ioo (0:ℝ) 1, denominator q r s)
  parts : (∫ s in Ioo (0:ℝ) 1, gapTerm q r s) =
    ∫ s in Ioo (0:ℝ) 1, edgeTerm q r s

theorem integrate_gap (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : 0 < slope0 q) (h : QIdentities q r) (ht : 4 < T q r) :
    gap q (delta q r) ≤ 5 - T q r := by
  let a := ∫ s in Ioo (0:ℝ) 1, numerator q r s
  let d := ∫ s in Ioo (0:ℝ) 1, denominator q r s
  let e := ∫ s in Ioo (0:ℝ) 1, gapTerm q r s
  have ht₀ : 0 < T q r := by linarith
  have hd : IntegrableOn (denominator q r) (Ioo 0 1) := by
    by_contra hn
    rw [h.log_derivative, integral_undef hn,div_zero] at ht₀
    exact lt_irrefl _ ht₀
  have hd₀ : 0 < d := integral_positive hd
    (fun _ hu => (denominator_pos hq hr hu).le) zero_lt_one (Subset.refl _)
    (fun _ hu => denominator_pos hq hr hu)
  have he : T q r * d = a := (eq_div_iff hd₀.ne').mp h.log_derivative
  have ha₀ : 0 < a := (mul_pos ht₀ hd₀).trans_eq he
  have ha : IntegrableOn (numerator q r) (Ioo 0 1) := by
    by_contra hn
    exact ha₀.ne' (integral_undef hn)
  have hi : IntegrableOn (gapTerm q r) (Ioo 0 1) := by
    apply Integrable.mono ha.integrable
    · exact (continuous_const.sub (continuous_id.pow 2)).aestronglyMeasurable.mul
        ha.integrable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [gapTerm,norm_mul,Real.norm_eq_abs,abs_of_nonneg
      (sub_nonneg.mpr (pow_le_one₀ hz.1.le hz.2.le))]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [sq_nonneg z])
  have hg : e ≤ 2*(1-2*q)*d := by
    unfold e d
    rw [h.parts]
    by_cases hj : IntegrableOn (edgeTerm q r) (Ioo 0 1)
    · rw [← integral_const_mul]
      apply integral_mono_ae hj.integrable (hd.integrable.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact edge_bound hq hr hz
    rw [integral_undef hj]
    exact (mul_pos (by linarith [hq.2]) hd₀).le
  have hg' : e ≤ (1-middle q)*a := by
    have hm : 0 < 1-middle q := by unfold middle; linarith [hq.2]
    have h₁ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right ht hd₀) hm
    rw [he] at h₁
    unfold middle at h₁ ⊢
    linarith only [h₁,hg]
  let C := gradient q (delta q r)
  let G := gap q (delta q r)
  have hC : 0 < C := gradient_pos hq hs (delta_range hq hr).1
  have h₁ : (G + C*(1-middle q))*a - C*e ≤ (5-2*T q r)*a+(T q r)^2*d := by
    unfold a e d
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (ha.integrable.const_mul _) (hi.integrable.const_mul _),
      ← integral_add (ha.integrable.const_mul _) (hd.integrable.const_mul _)]
    apply integral_mono_ae ((ha.integrable.const_mul _).sub (hi.integrable.const_mul _))
      ((ha.integrable.const_mul _).add (hd.integrable.const_mul _))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hv := scaled_unit hr hz
    have hB := denominator_pos hq hr hz
    have hN := numerator_eq hq hr hz (h.smooth _ hv)
    have hA : 0 ≤ numerator q r z := by
      rw [hN]
      exact mul_nonneg (add_nonneg (by norm_num) (h.positive _ hv)) hB.le
    exact quadratic_gap hq hs (delta_range hq hr).1 (scaled_delta hq hr hz h.phi)
      (h.estimate _ hv) hA hB.le hN (T q r)
  change G ≤ _
  apply le_of_mul_le_mul_right _ ha₀
  linarith only [h₁,mul_le_mul_of_nonneg_left hg' hC.le,congrArg (fun x => T q r*x) he]

theorem Q_upper (hq : q ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioo (0:ℝ) 1)
    (hs : 0 < slope0 q) (h : QIdentities q r) :
    r*deriv (Q q) r/Q q r < target q r := by
  have hd := delta_range hq hr
  rcases le_or_gt (T q r) 4 with ht|ht
  · have hpos : 0 < target q r := (threshold_range hq hd).1
    unfold T at ht
    linarith [hd.2]
  have hgap := (gap_gt hq hs hd.1).trans_le (integrate_gap hq hr hs h ht)
  unfold T at hgap
  unfold target
  linarith


end Lp.Overlap
end

