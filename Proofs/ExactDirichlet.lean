import LowTailMono
import LowJensen

/-! Appendix 1878–1885. The normalized Dirichlet law at p=5. -/
noncomputable section
open MeasureTheory Set Real Filter
namespace Lp.Low
open AllDim

def Y (z : ℝ × ℝ) : ℝ := z.1^5+z.2^5
def Dweight (z : ℝ × ℝ) := 84 * mon 4 4 z
def Dmean (g : ℝ → ℝ) := 4950 * ∫ z, Dweight z * g (Y z) ∂plane 1
def dpow (y : ℝ) := (1+y)^(-(17/5):ℝ)

theorem Dmass : (∫ z, Dweight z ∂plane 1) = 1/4950 := by
  unfold Dweight
  rw [integral_const_mul,mon_val]
  norm_num [triCoeff,coeff,Nat.factorial]

theorem Dweight_valid : Val (plane 1) Dweight (1/4950) :=
  ⟨(mon_int 4 4).const_mul 84,Dmass⟩

theorem DY_first : Val (plane 1) (fun z => Dweight z * Y z) (9/221/4950) := by
  have h := ((mon_value 9 4).add (mon_value 4 9)).scale 84
  have he : (fun z => Dweight z * Y z) = fun z => 84 * (mon 9 4 z + mon 4 9 z) := by
    ext z; unfold Dweight Y mon; ring
  rw [he]
  convert h using 1
  norm_num [triCoeff,coeff,Nat.factorial]

set_option maxHeartbeats 1500000 in
theorem DY_second : Val (plane 1) (fun z => Dweight z * (Y z)^2) (8/99*(9/221)/4950) := by
  have h := (((mon_value 14 4).add ((mon_value 9 9).scale 2)).add (mon_value 4 14)).scale 84
  have he : (fun z => Dweight z * (Y z)^2) =
      fun z => 84 * (mon 14 4 z + 2 * mon 9 9 z + mon 4 14 z) := by
    ext z; unfold Dweight Y mon; ring
  rw [he]
  convert h using 1
  norm_num [triCoeff,coeff,Nat.factorial]

theorem Dmoments : Dmean (fun _ => 1) = 1 ∧ Dmean id = 9/221 ∧
    Dmean (fun x => x^2) = 8/99 * Dmean id := by
  simp only [Dmean,id_eq,mul_one,Dmass,DY_first.eq,DY_second.eq]
  norm_num

theorem dpow_bounds {y : ℝ} (hy : 0 ≤ y) :
    1-17/5*y ≤ dpow y ∧ dpow y ≤ (1+y)^(-3:ℝ) ∧
    (1+y)^(-3:ℝ) ≤ 1-3*y+6*y^2 := by
  have hp : 0 < 1+y := by positivity
  have hh := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ y) (by norm_num : 0 ≤ (2/5:ℝ)) (by norm_num : (2/5:ℝ) ≤ 1)
  have he : 1-(17/5)*y ≤ dpow y := by
    by_cases hl : 0 ≤ 1-(17/5)*y
    · rw [dpow,Real.rpow_neg hp.le,← one_div,le_div_iff₀ (by positivity)]
      rw [show (17/5:ℝ) = 3 + 2/5 by norm_num,Real.rpow_add hp,Real.rpow_ofNat]
      rw [show (17/5:ℝ) = 3+2/5 by norm_num] at hl
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (1+y)^3)) hl).trans
      linarith only [sq_nonneg y,pow_nonneg hy 3,pow_nonneg hy 4,pow_nonneg hy 5]
    exact (le_of_not_ge hl).trans (Real.rpow_pos_of_pos hp _).le
  refine ⟨he,Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num),?_⟩
  rw [Real.rpow_neg hp.le,Real.rpow_ofNat,← one_div,div_le_iff₀ (by positivity)]
  linarith only [pow_nonneg hy 3,pow_nonneg hy 4,pow_nonneg hy 5]

theorem DY_int : Integrable (fun z => Dweight z * dpow (Y z)) (plane 1) := by
  have hm : Measurable (fun z => Dweight z * dpow (Y z)) := by unfold Dweight mon cut dpow Y; fun_prop
  apply Dweight_valid.int.norm.mono' hm.aestronglyMeasurable
  filter_upwards [plane_pos 1] with z hz
  have hy : 0 ≤ Y z := by unfold Y; have := hz.1; have := hz.2; positivity
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [dpow,Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)

set_option maxHeartbeats 1200000 in
theorem DY_formula : 4950 * L 5 3 1 / m 5 2 = Dmean dpow := by
  have h := (L_ratio (n:=3) (j:=1) (by norm_num : (2:ℝ)<5) (by decide) (by decide)).2 rfl
  change L 5 3 1 / m 5 2 = ratioBound 5 3 1 at h
  rw [mul_div_assoc,h,Dmean,plane,integral_prod _ DY_int]
  apply congrArg (fun x : ℝ => 4950*x)
  unfold ratioBound
  dsimp only
  rw [← pref_product]
  norm_num [simplex,pref,Real.rpow_ofNat]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [slab_pos 1] with x hx
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [slab_pos 1] with y hy
  dsimp only [Dweight,mon,Y,dpow]
  rw [Real.rpow_neg (by positivity : 0 ≤ 1+(x^5+y^5))]
  ring

theorem DY_bounds : 6/7 < 4950 * L 5 3 1 / m 5 2 ∧ 4950 * L 5 3 1 / m 5 2 < 9/10 := by
  rw [DY_formula]
  obtain ⟨h0,h1,h2⟩ := Dmoments
  rw [h1] at h2
  have lo := Dweight_valid.sub (DY_first.scale (17/5))
  have hi := (Dweight_valid.sub (DY_first.scale 3)).add (DY_second.scale 6)
  have hlo : (∫ z, Dweight z - 17/5 * (Dweight z * Y z) ∂plane 1) ≤
      ∫ z, Dweight z * dpow (Y z) ∂plane 1 := by
    apply integral_mono_ae lo.int DY_int
    filter_upwards [plane_pos 1] with z hz
    have hy : 0 ≤ Y z := by unfold Y; have := hz.1; have := hz.2; positivity
    have hw : 0 ≤ Dweight z := by unfold Dweight mon cut; positivity
    linarith only [mul_le_mul_of_nonneg_left (dpow_bounds hy).1 hw]
  have hhi : (∫ z, Dweight z * dpow (Y z) ∂plane 1) ≤
      ∫ z, Dweight z - 3 * (Dweight z * Y z) + 6 * (Dweight z * (Y z)^2) ∂plane 1 := by
    apply integral_mono_ae DY_int hi.int
    filter_upwards [plane_pos 1] with z hz
    have hy : 0 ≤ Y z := by unfold Y; have := hz.1; have := hz.2; positivity
    have hw : 0 ≤ Dweight z := by unfold Dweight mon cut; positivity
    have h := (dpow_bounds hy).2
    linarith only [mul_le_mul_of_nonneg_left (h.1.trans h.2) hw]
  rw [integral_sub Dweight_valid.int (DY_first.int.const_mul _),integral_const_mul] at hlo
  rw [integral_add (Dweight_valid.sub (DY_first.scale 3)).int (DY_second.scale 6).int,
    integral_sub Dweight_valid.int (DY_first.int.const_mul _),integral_const_mul,integral_const_mul] at hhi
  simp only [Dmean,id_eq,mul_one] at h0 h1 h2 ⊢
  exact Bounds.dirichlet_three (by linarith only [hlo,h0,h1]) (by linarith only [hhi,h0,h1,h2])

theorem D_lower_near {p : ℝ} (hp : 2 < p) (hp' : p ≤ 5) :
    6/7 < 4950 * L p 3 1 / m p 2 := by
  have h := L3_mono hp (by norm_num : (5:ℝ) ∈ Ioi (2:ℝ)) hp'
  have hh := DY_bounds.1
  rw [mul_div_assoc] at hh ⊢
  exact hh.trans_le (mul_le_mul_of_nonneg_left h (by norm_num))

end Lp.Low
end
#print axioms Lp.Low.DY_bounds
#print axioms Lp.Low.Dmoments
#print axioms Lp.Low.D_lower_near
