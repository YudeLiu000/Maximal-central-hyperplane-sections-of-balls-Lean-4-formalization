import ManuscriptLobe

noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier.LobeFamily
open Lp.FourierTail

variable {q s t y : ℝ}

def H₀ (q : ℝ) := (Icc 0 (rho q^2/2)).indicator (H q)


/-- The interpolation coordinate in §4 is the fourth moment of the actual arc. -/
theorem arc_fourth (m : ℕ) (hs : 0 ≤ s) :
    (∑ i, arc (m+2) s i ^ 4) = fourth m s := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hz (j : Fin m) : ¬j.val + 1 + 1 < 2 := by omega
  have h (x : ℝ) (hx : 0 ≤ x) : (√x)^4 = x^2 := by
    rw [show 4 = 2*2 from rfl, pow_mul, sq_sqrt hx]
  simp [arc,hz,div_pow,h _ hs,show (m:ℝ)+2-2=(m:ℝ) by ring,
    h _ (show 0 ≤ 2+(m:ℝ)*s by positivity),fourth]
  ring

/-- Integral on the whole positive axis, using the paper's truncated lobe. -/
def manuscriptI (q y : ℝ) := ∫ t in Ioi (0 : ℝ), (H₀ q (y*t^2)) ^ (1/y)

/-- Rescale an integral cut off at the first zero. -/
private theorem cutoff {a b : ℝ} (ha : 0 < a) (_hb : 0 < b)
    {g f : ℝ → ℝ}
    (h : ∀ t : ℝ, 0 < t → g t = (Ioc 0 b).indicator f (a*t)) :
    (∫ t in Ioi (0 : ℝ), g t) = a⁻¹ * ∫ r in Ioc (0 : ℝ) b, f r := by
  rw [setIntegral_congr_fun measurableSet_Ioi (show EqOn g (fun t => (Ioc 0 b).indicator f (a*t)) (Ioi 0) from fun t ht => h t ht), integral_comp_mul_left_Ioi _ _ ha, mul_zero, smul_eq_mul,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]

private theorem H₀_dilate (hq : q ∈ Ioo (0:ℝ) (1/2)) (ha : 0 ≤ s) (ht : 0 < t) :
    H₀ q (s*t^2/2) = if √s*t ≤ rho q then chi q (√s*t) else 0 := by
  have hp : 0 ≤ √s*t := by positivity
  have h : s*t^2/2 ∈ Icc 0 (rho q^2/2) ↔ √s*t ≤ rho q := by
    rw [Set.mem_Icc, and_iff_right (by positivity : 0 ≤ s*t^2/2),
      div_le_div_iff_of_pos_right two_pos,← sq_le_sq₀ hp (first_zero hq).1.le , mul_pow,sq_sqrt ha]
  unfold H₀
  by_cases hc : √s*t ≤ rho q
  · rw [Set.indicator_of_mem (h.mpr hc),if_pos hc,H, profile, show 2*(s*t^2/2)=s*t^2 by ring, sqrt_mul ha,sqrt_sq ht.le]
  · rw [Set.indicator_of_notMem (mt h.mp hc),if_neg hc]


theorem manuscriptI_eq (hq : q ∈ Ioo (0:ℝ) (1/2)) (hy : 0 < y) :
    manuscriptI q y = comparison q (rho q) y := by
  unfold manuscriptI comparison
  apply cutoff (by positivity) (first_zero hq).1
  intro t ht
  rw [show y*t^2=2*y*t^2/2 by ring,H₀_dilate hq (by positivity) ht]
  by_cases h : √(2*y)*t ≤ rho q
  · rw [if_pos h,Set.indicator_of_mem (show √(2*y)*t ∈ Ioc 0 (rho q) from ⟨by positivity,h⟩)]
  · rw [if_neg h,zero_rpow (by positivity : 1/y ≠ 0),
      Set.indicator_of_notMem (show √(2*y)*t ∉ Ioc 0 (rho q) from fun hz => h hz.2)]

theorem P_product (m : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : s ∈ Icc (0:ℝ) 1) :
    P m q (rho q) s =
    ∫ t in Ioi (0:ℝ), ∏ i, H₀ q (arc (m+2) s i ^ 2 * t^2) := by
  have hs0 := hs.1
  have hu : 0 < U m s := by unfold U; positivity
  unfold P
  rw [← inv_inv (√(U m s))]
  symm
  apply cutoff (by positivity) (first_zero hq).1
  intro t ht
  let r := (√(U m s))⁻¹ * t
  have hr : 0 < r := by unfold r; positivity
  have hd : 0 < 2+ (m:ℝ)*s := by positivity
  have h (a : ℝ) : (a / √(2+(m:ℝ)*s))^2 * t^2 = a^2*r^2/2 := by
    rw [div_pow, sq_sqrt hd.le, show r^2 = (U m s)⁻¹*t^2 by
      rw [show r = (√(U m s))⁻¹*t from rfl, mul_pow, inv_pow, sq_sqrt hu.le],
      show U m s = (2+(m:ℝ)*s)/2 by unfold U;ring]
    field_simp
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have hz (j : Fin m) : ¬j.val + 1 + 1 < 2 := by omega
  simp [arc,hz,show (m:ℝ)+2-2=(m:ℝ) by ring,h,sq_sqrt hs0]
  have h₁ : H₀ q (r^2/2) = if r ≤ rho q then chi q r else 0 := by
    simpa using H₀_dilate hq zero_le_one hr
  have hb : (√(2+(m:ℝ)*s)^2)⁻¹*t^2 = r^2/2 := by simpa using h 1
  rw [hb,h₁]
  by_cases hc : r ≤ rho q
  · have hk : √s*r ≤ rho q :=
      (mul_le_of_le_one_left hr.le (sqrt_le_one.mpr hs.2)).trans hc
    rw [if_pos hc,H₀_dilate hq hs0 hr,if_pos hk,
      Set.indicator_of_mem (show r ∈ Ioc 0 (rho q) from ⟨hr,hc⟩), F, sq, mul_assoc]
  · rw [if_neg hc,zero_mul,Set.indicator_of_notMem (show r ∉ Ioc 0 (rho q) from fun hh => hc hh.2)]


theorem product_majorant (m : ℕ) (hq : q ∈ Ioo (0:ℝ) (1/2)) (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ t in Ioi (0:ℝ), ∏ i, H₀ q (arc (m+2) s i ^ 2 * t^2)) ≤
      manuscriptI q (∑ i, arc (m+2) s i ^ 4) ∧
    (s = 0 ∨ s = 1 → P m q (rho q) s = manuscriptI q (fourth m s)) := by
  have hs0 := hs.1
  rw [← P_product m hq hs,arc_fourth m hs0,
    manuscriptI_eq hq (show 0 < fourth m s by unfold fourth;positivity),
    ← major_coord (theta_range hq)]
  rcases hs.1.eq_or_lt with h0|h0
  · subst s
    rw [major_left hq.1 (theta_range hq)]
    exact ⟨le_rfl, fun _ => rfl⟩
  rcases hs.2.eq_or_lt with h1|h1
  · subst s
    rw [major_right (theta_range hq)]
    exact ⟨le_rfl, fun _ => rfl⟩
  exact ⟨majorant m hq.1 (first_zero hq).1 (theta_range hq) ⟨h0,h1⟩
    (first_zero hq).2.2 (manuscript_potential hq), by rintro (rfl|rfl) <;> linarith⟩

theorem chi_from_H (q x : ℝ) : chi q x = H q (x^2/2) := by
  rw [H,profile,show 2*(x^2/2) = x^2 by ring, sqrt_sq_eq_abs]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,chi_neg]

/-- The identity holds on the whole line by evenness. -/
theorem chi_deriv_D (hq : q ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    HasDerivAt (chi q) (-t*D q (t^2/2)) t := by
  have hh : chi q = H q ∘ fun x : ℝ => x^2/2 := funext (chi_from_H q)
  have h := H_deriv hq (show 0 ≤ t^2/2 by positivity)
  rw [← D_expectation hq] at h
  have hd : HasDerivAt (fun x : ℝ => x^2/2) t t := by
    convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
    norm_num
  rw [hh]
  exact (h.comp_hasDerivAt t hd (Eventually.of_forall fun x => by
    change 0 ≤ x^2/2
    positivity)).congr_deriv (by ring)

theorem first_minimum (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    ∃ yD : ℝ, rho q^2/2 < yD ∧ D q yD = 0 ∧
      (∀ x ∈ Ico 0 yD, 0 < D q x) ∧
      deriv (D q) yD = -(∫ v, v^2*D q (v^2*yD) ∂law q) ∧ deriv (D q) yD < 0 ∧
      IsLocalMin (chi q) (√(2*yD)) ∧
      ∀ t ∈ Ioo 0 (√(2*yD)), ¬ IsLocalMin (chi q) t := by
  obtain ⟨yD,hr,hG⟩ := (shape_statement hq).2
  have hd0 : 0 < yD := by nlinarith [sq_nonneg (rho q)]
  have hD := hG.zero
  have hp' := hG.positive
  have hn : deriv (D q) yD < 0 := by
    have h := D_alternating hq hd0 hp' 0 (right_mem_Icc.mpr hd0.le)
    rw [Nat.zero_add,pow_one,neg_one_mul,iteratedDerivWithin_one,
      derivWithin_of_mem_nhds (Ici_mem_nhds hd0)] at h
    exact neg_pos.mp h
  have hv : 0 < √(2*yD) := by positivity
  have hd' (t : ℝ) (ht : t ∈ Ioo 0 (√(2*yD))) : deriv (chi q) t < 0 := by
    have h : t^2 < 2*yD := by
      rw [← sq_sqrt (show 0 ≤ 2*yD by positivity)]
      exact sq_lt_sq' (by linarith [ht.1]) ht.2
    rw [(chi_deriv_D hq t).deriv]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos ht.1) (hp' _ ⟨by positivity,by linarith⟩)
  refine ⟨yD,hr,hD,hp',
    ((D_deriv hq hd0.le).hasDerivAt (Ici_mem_nhds hd0)).deriv,hn,?_,fun t ht hm =>
      (hd' t ht).ne hm.deriv_eq_zero⟩
  apply isLocalMin_of_deriv (chi_deriv_D hq _).continuousAt
    (Eventually.of_forall fun t => (chi_deriv_D hq t).differentiableAt)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hv)]
      with t ht ht' using (hd' t ⟨ht',ht⟩).le
  have hh := (differentiableAt_of_deriv_ne_zero hn.ne).hasDerivAt
  have hevent : ∀ᶠ z in 𝓝[>] yD, D q z < 0 := by
    have hh' := (hasDerivAt_iff_tendsto_slope.mp hh).eventually (gt_mem_nhds hn)
    filter_upwards [hh'.filter_mono (nhdsWithin_mono _ (show Ioi yD ⊆ {yD}ᶜ from fun z hz => (show yD < z from hz).ne')),
      self_mem_nhdsWithin] with z hz hz'
    change slope (D q) yD z < 0 at hz
    rw [slope_def_field,hD,sub_zero] at hz
    by_contra! hh0
    exact hz.not_ge (div_nonneg hh0 (sub_pos.mpr hz').le)
  have hlimit : Tendsto (fun t : ℝ => t^2/2) (𝓝[>] (√(2*yD))) (𝓝[>] yD) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun t : ℝ => t^2/2) := by fun_prop
      simpa only [sq_sqrt (show 0 ≤ 2*yD by positivity),show 2*yD/2=yD by ring] using
        (hc.continuousAt (x := √(2*yD))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (√(2*yD))))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hh := sq_lt_sq' (by linarith [show √(2*yD) < t from ht]) (show √(2*yD) < t from ht)
      rw [sq_sqrt (show 0 ≤ 2*yD by positivity)] at hh
      change yD < t^2/2
      linarith
  filter_upwards [hlimit.eventually hevent,self_mem_nhdsWithin] with t ht ht'
  rw [(chi_deriv_D hq _).deriv]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hv.trans ht').le) ht.le

end Lp.Arc.Fourier.LobeFamily
end

#print axioms Lp.Arc.Fourier.LobeFamily.arc_fourth
#print axioms Lp.Arc.Fourier.LobeFamily.product_majorant
#print axioms Lp.Arc.Fourier.LobeFamily.first_minimum


