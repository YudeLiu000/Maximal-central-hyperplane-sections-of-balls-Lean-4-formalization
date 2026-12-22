import Introduction
import CitedStatements

/-! Ball's cube statement (Section 1) follows by letting the finite exponents
tend to infinity.  It is recorded as a corollary; it supplies no hypothesis
to the finite-p classification. -/
noncomputable section
open MeasureTheory Set Real Filter Topology
open scoped RealInnerProductSpace ENNReal Pointwise
namespace Lp.Cited

variable {n : ℕ}

private theorem unit_cube_max (hn : 2 ≤ n) {a : E n} (ha : ‖a‖ = 1) :
    cubeSectionVol a ≤ cubeSectionVol (diag n 2) := by
  obtain ⟨_,pInf,_,h⟩ := Introduction.intro_corollaries
  have bound (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
      ENNReal.ofReal (c ^ Module.finrank ℝ (plane a)) * cubeSectionVol a ≤
      cubeSectionVol (diag n 2) := by
    have hlim : Tendsto (fun m : ℕ => (n:ℝ) * c^m) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').const_mul (n:ℝ)
    have hnat : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    obtain ⟨m,hm,h2,hm'⟩ := ((hlim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).and
      ((hnat.eventually (eventually_gt_atTop 2)).and
        (hnat.eventually (eventually_ge_atTop pInf)))).exists
    have hm₀ : 0 < (m:ℝ) := lt_trans two_pos h2
    have hmax := ((h m h2).2.1.mpr hm' n hn).2 a ha
    have hv : volume (slice m a) ≤ volume (slice m (diag n 2)) :=
      (ENNReal.toReal_le_toReal (slice_compact hm₀ _).measure_lt_top.ne
        (slice_compact hm₀ _).measure_lt_top.ne).mp hmax
    unfold cubeSectionVol
    rw [← Measure.addHaar_smul_of_nonneg volume hc.le]
    refine le_trans (measure_mono ?_) (hv.trans (measure_mono ?_))
    · rintro _ ⟨x,hx,rfl⟩
      change ∑ i, |((c • x : plane a) : E n) i| ^ (m:ℝ) ≤ 1
      refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin n => c^m) ?_).trans ?_
      · intro i _
        rw [Real.rpow_natCast]
        apply pow_le_pow_left₀ (abs_nonneg _)
        change |c * (x : E n) i| ≤ c
        rw [abs_mul,abs_of_pos hc]
        exact mul_le_of_le_one_right hc.le (hx i)
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hm.le
    · intro x hx i
      have hi : |(x : E n) i| ^ (m:ℝ) ≤ 1 :=
        (Finset.single_le_sum (f := fun j => |(x : E n) j| ^ (m:ℝ))
          (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)).trans hx
      exact le_of_not_gt (fun hxi => (Real.one_lt_rpow hxi hm₀).not_ge hi)
  have hlim : Tendsto (fun c : ℝ => ENNReal.ofReal (c ^ Module.finrank ℝ (plane a)))
      (𝓝[<] 1) (𝓝 1) := by
    have h₀ : Tendsto (fun c : ℝ => c) (𝓝[<] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [one_pow, ENNReal.ofReal_one] using
      ENNReal.tendsto_ofReal (h₀.pow (Module.finrank ℝ (plane a)))
  have ht := ENNReal.Tendsto.mul_const (b := cubeSectionVol a) hlim (Or.inl one_ne_zero)
  rw [one_mul] at ht
  exact le_of_tendsto ht (by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with c hc
    exact bound _ hc.1 hc.2)

theorem ball_cube_maximal : BallCubeMaximal := by
  intro n hn a ha
  let b := ‖a‖⁻¹ • a
  have hp := norm_pos_iff.mpr ha
  have hb : ‖b‖ = 1 := by
    unfold b
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
      inv_mul_cancel₀ hp.ne']
  have he : plane b = plane a := by
    ext x
    change ⟪‖a‖⁻¹ • a,x⟫ = 0 ↔ ⟪a,x⟫ = 0
    rw [real_inner_smul_left,mul_eq_zero,or_iff_right (inv_pos.mpr hp).ne']
  have h := unit_cube_max hn hb
  have hv : cubeSectionVol b = cubeSectionVol a :=
    congrArg (fun S : Submodule ℝ (E n) => volume {x : S | (x : E n) ∈ cube n}) he
  exact hv.ge.trans h

end Lp.Cited
end

#print axioms Lp.Cited.ball_cube_maximal
