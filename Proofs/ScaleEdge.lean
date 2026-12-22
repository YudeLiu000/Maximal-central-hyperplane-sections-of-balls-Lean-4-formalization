import MomentWindow
import ChordMoments

/-! # Integration by parts for the dimensionless scale law

With s=(1+w)^(-2q), the integration variable w has density proportional to
w^(-2q)(1+w)^(-1-q). The boundary term at zero is O(w^(1-2q)). -/
noncomputable section
open MeasureTheory Set Filter Real Topology
namespace Lp.Arc.Fourier
open Lp.FourierTail Lp.Layers
namespace Scale
variable {q w : ℝ} {G G' H : ℝ → ℝ}

def s (q w : ℝ) := (1+w)^(-2*q)
private def near (q : ℝ) (G : ℝ → ℝ) (w : ℝ) := (1+w)^(-q) * G (s q w)
private def edge (q : ℝ) (G : ℝ → ℝ) (w : ℝ) := w^(-2*q) * near q G w

theorem s_eq (_hq : 0 < q) (hw : 0 < w) : s q w = shrink q w ^ 2 := by
  rw [shrink, s, ← Real.rpow_mul_natCast (by positivity)]
  congr 1
  norm_num
  ring

theorem s_range (hq : 0 < q) (hw : 0 < w) : s q w ∈ Ioo (0:ℝ) 1 := by
  rw [s_eq hq hw]
  have h := shrink_range hq hw
  exact ⟨sq_pos_of_pos h.1,pow_lt_one₀ h.1.le h.2 (by decide)⟩

private theorem shift (hw : 0 ≤ w) (a : ℝ) :
    HasDerivAt (fun w => (1+w)^a) (a*(1+w)^a/(1+w)) w := by
  have h : 0 < 1+w := by positivity
  convert ((hasDerivAt_id' w).const_add 1).rpow_const
    (p := a) (Or.inl h.ne') using 1
  rw [Real.rpow_sub_one h.ne']
  ring

theorem s_deriv (hw : 0 ≤ w) :
    HasDerivAt (s q) ((-2*q)*s q w/(1+w)) w := shift hw _

private theorem near_deriv (hw : 0 ≤ w) (hd : HasDerivAt G (G' (s q w)) (s q w)) :
    HasDerivAt (near q G)
      ((1+w)^(-q) * ((-q)*G (s q w) - 2*q*s q w*G' (s q w))/(1+w)) w := by
  convert (shift hw (-q)).mul (hd.comp w (s_deriv hw)) using 1
  simp only [Function.comp_apply]
  ring

private theorem edge_deriv (hw : 0 < w) (hd : HasDerivAt G (G' (s q w)) (s q w)) :
    HasDerivAt (edge q G)
      (2*q * Layers.weight q w *
        (-s q w*G' (s q w) - 3/2*G (s q w) - G (s q w)/w)) w := by
  have h := Real.hasDerivAt_rpow_const (x := w) (p := -2*q) (Or.inl hw.ne')
  convert h.mul (near_deriv hw.le hd) using 1
  unfold near Layers.weight
  rw [Real.rpow_sub_one hw.ne', show -(1+q) = -q-1 by ring,
    Real.rpow_sub_one (show (1+w) ≠ 0 by positivity)]
  field_simp
  ring

open Asymptotics in
/-- At the upper endpoint of the original scale integral, the boundary
term is O((1-z)^(1-2q)) for either power r, even before changing variables. -/
theorem boundary_bigO (hq : q ∈ Ioo (0:ℝ) (1/2)) (hg : G 1 = 0)
    (hd : HasDerivAt G (G' 1) 1) {r : ℝ} (hr : 0 ≤ r) :
    (fun z => z^r * omegaS q z * G z) =O[𝓝[<] (1:ℝ)]
      (fun z => (1-z)^(1-2*q)) := by
  obtain ⟨C,hC⟩ := isBigO_iff.mp (HasDerivAtFilter.isBigO_sub hd)
  refine IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num),
    (show ∀ᶠ z in 𝓝[<] (1:ℝ), ‖G z - G 1‖ ≤ C * ‖z - 1‖ from
      hC.filter_mono nhdsWithin_le_nhds)] with z hz hv
  have hz₁ := sub_pos.mpr hz.2
  rw [hg,sub_zero,norm_sub_rev,Real.norm_of_nonneg hz₁.le] at hv
  have hq₀ := hq.1
  have he : z^(1/(2*q)) ≤ z :=
    (Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2.le
      ((le_div_iff₀ (by positivity : 0<2*q)).mpr (by linarith [hq.2]))).trans_eq
        (Real.rpow_one z)
  have ho : 0 < omegaS q z := Real.rpow_pos_of_pos (by linarith : 0 < 1-z^(1/(2*q))) _
  have hw : z^r * omegaS q z ≤ (1-z)^(-2*q) :=
    (mul_le_of_le_one_left ho.le (Real.rpow_le_one hz.1.le hz.2.le hr)).trans
      (Real.rpow_le_rpow_of_nonpos hz₁ (by linarith) (by linarith))
  rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hz.1.le _) ho.le),
    Real.norm_of_nonneg (Real.rpow_nonneg hz₁.le _),show 1-2*q = -2*q+1 by ring,
    Real.rpow_add_one hz₁.ne']
  exact (mul_le_mul hw hv (norm_nonneg _) (Real.rpow_nonneg hz₁.le _)).trans_eq (by ring)

private theorem edge_zero (hq : q ∈ Ioo (0:ℝ) (1/2)) (hg : G 1 = 0)
    (hd : HasDerivAt G (G' 1) 1) : ContinuousWithinAt (edge q G) (Ici 0) 0 := by
  have hs : s q 0 = 1 := by simp [s]
  have hu : Tendsto (s q) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h := (s_deriv (q:=q) (le_refl (0:ℝ))).continuousAt.tendsto
      rw [hs] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht using (s_range hq.1 ht).2
  have he : 0 < 1-2*q := by linarith [hq.2]
  have hl : Tendsto (fun z : ℝ => (1-z)^(1-2*q)) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ => (1-z)^(1-2*q)) :=
      (Real.continuous_rpow_const he.le).comp (continuous_const.sub continuous_id')
    simpa only [sub_self,Real.zero_rpow he.ne'] using
      (hc.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have h := ((boundary_bigO hq hg hd (show (0:ℝ) ≤ 3/2 by norm_num)).trans_tendsto hl).comp hu
  rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,
    show edge q G 0 = 0 by simp [edge,near,hs,hg]]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : 0 < t := ht
  have hp : 0 < 1+t := by positivity
  have hq₀ := hq.1
  change (s q t)^((3:ℝ)/2) * omegaS q (s q t) * G (s q t) = edge q G t
  have heq : 1-(s q t)^(1/(2*q)) = t/(1+t) := by
    rw [s,← Real.rpow_mul hp.le,show -2*q*(1/(2*q)) = -1 by field_simp,
      Real.rpow_neg_one]; field_simp; ring
  rw [edge,near,omegaS,heq, Real.div_rpow ht₀.le hp.le,s,
    ← Real.rpow_mul hp.le,show -2*q*(3/2) = -q + -2*q by ring,Real.rpow_add hp]
  have hne := (Real.rpow_pos_of_pos hp (-2*q)).ne'
  field_simp


private theorem edge_top (hq : 0 < q) (hc : ContinuousAt G 0) :
    Tendsto (edge q G) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (show 0 < 2*q by positivity)
  rw [← neg_mul] at h
  have h' : Tendsto (fun w : ℝ => 1+w) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  simpa only [zero_mul, Function.comp_def] using h.mul (((tendsto_rpow_neg_atTop hq).comp h').mul
    (hc.tendsto.comp (h.comp h')))

theorem parts (hq : q ∈ Ioo (0:ℝ) (1/2)) (hg : G 1 = 0)
    (hc : ContinuousAt G 0) (hd : ∀ z ∈ Ioc (0:ℝ) 1, HasDerivAt G (G' z) z)
    (hm : Measurable H) (hi : Integrable H (mix (1/q)))
    (hh : ∀ w : ℝ, 0 < w →
      -s q w*G' (s q w) - 3/2*G (s q w) - G (s q w)/w ≤ H (shrink q w)) :
    0 ≤ ∫ v, H v ∂mix (1/q) := by
  rw [mix_integral _ hm, one_div_one_div]
  rw [mix_int_iff _ hm,one_div_one_div] at hi
  have hi' : IntegrableOn (fun w => 2*q * Layers.weight q w * H (shrink q w)) (Ioi 0) := by
    simp_rw [mul_assoc (2*q)]
    exact hi.const_mul _
  have h₀ := hd 1 (right_mem_Ioc.mpr zero_lt_one)
  have hc₀ := edge_zero hq hg h₀
  have hd' (w : ℝ) (hw : 0 < w) := edge_deriv (q := q) hw
    (hd _ ⟨(s_range hq.1 hw).1,(s_range hq.1 hw).2.le⟩)
  have hc' : ContinuousOn (edge q G) (Ici 0) := by
    intro w hw
    rcases (show 0 ≤ w from hw).eq_or_lt with hw | hw
    · subst w; exact hc₀
    exact (hd' w hw).continuousAt.continuousWithinAt
  have hv : ∀ᶠ b : ℝ in atTop, edge q G b ≤
      ∫ w in (0:ℝ)..b, 2*q * Layers.weight q w * H (shrink q w) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
    have hi'' := hi'.mono_set (show Ioc 0 b ⊆ Ioi 0 from fun _ h => h.1)
    rw [← integrableOn_Icc_iff_integrableOn_Ioc] at hi''
    have he := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hb
      (hc'.mono (show Icc 0 b ⊆ Ici 0 from fun _ h => h.1))
      (fun w hw => (hd' w hw.1).hasDerivWithinAt) hi''
      (fun w hw => mul_le_mul_of_nonneg_left (hh w hw.1)
        (mul_nonneg (mul_nonneg two_pos.le hq.1.le) (weight_pos q hw.1).le))
    rwa [show edge q G 0 = 0 by simp [edge,near,s,hg],sub_zero] at he
  have he := le_of_tendsto_of_tendsto (edge_top hq.1 hc)
    (intervalIntegral_tendsto_integral_Ioi _ hi' tendsto_id) hv
  simp only [mul_assoc, integral_const_mul] at he
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right he two_pos) hq.1

end Scale

end Lp.Arc.Fourier

end

#print axioms Lp.Arc.Fourier.Scale.parts
