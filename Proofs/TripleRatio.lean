import Triple
noncomputable section
open Real Set
namespace Lp.Triple

def weight (p u : ℝ) := u^(p-1)*(1-u)^(p-1)
def phase (p α β γ u : ℝ) :=
  β^(-p)*u^p + γ^(-p)*(1-u)^p - α^(-p)
def phaseD (p β γ u : ℝ) :=
  p*(β^(-p)*u^(p-1)-γ^(-p)*(1-u)^(p-1))

variable {p α β γ : ℝ}

theorem phase_deriv (p α β γ : ℝ) (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (phase p α β γ) (phaseD p β γ u) u := by
  have h₁ := (hasDerivAt_id' u).rpow_const (p := p) (Or.inl hu.1.ne')
  have h₂ := ((hasDerivAt_id' u).const_sub 1).rpow_const (p := p)
    (Or.inl (sub_pos.mpr hu.2).ne')
  have hh := ((h₁.const_mul (β^(-p))).add (h₂.const_mul (γ^(-p)))).sub_const (α^(-p))
  unfold phase phaseD
  convert hh using 1
  ring

theorem phase_ratio_strict (hp : 2 < p) (hβ : 0 < β) (hγ : 0 < γ) :
    StrictMonoOn (fun u => phaseD p β γ u / weight p u) (Ioo 0 1) := by
  have he (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
      phaseD p β γ u / weight p u =
      p*(β^(-p)/(1-u)^(p-1) - γ^(-p)/u^(p-1)) := by
    have h1 := hu.1
    have h2 := sub_pos.mpr hu.2
    unfold phaseD weight
    field_simp
  intro x hx y hy hxy
  dsimp only
  rw [he x hx,he y hy]
  have hr : 0 < p-1 := by linarith
  apply mul_lt_mul_of_pos_left _ (by linarith)
  exact sub_lt_sub
    (div_lt_div_of_pos_left (Real.rpow_pos_of_pos hβ _) (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) _)
      (Real.rpow_lt_rpow (sub_nonneg.mpr hy.2.le) (by linarith) hr))
    (div_lt_div_of_pos_left (Real.rpow_pos_of_pos hγ _) (Real.rpow_pos_of_pos hx.1 _)
      (Real.rpow_lt_rpow hx.1.le hxy hr))

theorem phase_ratio (hp : 2 < p) (hβ : 0 < β) (hγ : 0 < γ) :
    MonotoneOn (fun u => phaseD p β γ u / weight p u) (Ioo 0 1) :=
  (phase_ratio_strict hp hβ hγ).monotoneOn

theorem scale_identity (hp : 2 < p) (hb : 0 < β) :
    β^(-p)*(β^(p/(p-1)))^p = β^(p/(p-1)) := by
  have h : p-1 ≠ 0 := by linarith
  rw [← Real.rpow_mul hb.le,← Real.rpow_add hb]
  congr 1
  field_simp
  ring


theorem phase_minimum (hp : 2 < p) (hβ : 0 < β) (hγ : 0 < γ) (α : ℝ) :
    let B := β^(p/(p-1))
    let C := γ^(p/(p-1))
    let T := B+C
    IsMinOn (phase p α β γ) (Icc 0 1) (B/T) ∧
      phase p α β γ (B/T) = T/T^p - α^(-p) := by
  intro B C T
  have hb : 0 < B := Real.rpow_pos_of_pos hβ _
  have hc : 0 < C := Real.rpow_pos_of_pos hγ _
  have hT : 0 < T := add_pos hb hc
  have hw : B/T + C/T = 1 := by rw [← add_div]; exact div_self hT.ne'
  have hv : phase p α β γ (B/T) = T/T^p - α^(-p) := by
    unfold phase
    rw [show 1-B/T = C/T by linarith only [hw],Real.div_rpow hb.le hT.le,
      Real.div_rpow hc.le hT.le,← mul_div_assoc,← mul_div_assoc,
      show β^(-p)*B^p = B from scale_identity hp hβ,
      show γ^(-p)*C^p = C from scale_identity hp hγ,← add_div]
  refine ⟨?_,hv⟩
  intro u hu
  have hu' : 0 ≤ 1-u := sub_nonneg.mpr hu.2
  have h := (strictConvexOn_rpow (by linarith : 1 < p)).convexOn.2
    (show u/B ∈ Ici (0:ℝ) from div_nonneg hu.1 hb.le)
    (show (1-u)/C ∈ Ici (0:ℝ) from div_nonneg hu' hc.le)
    (div_pos hb hT).le (div_pos hc hT).le hw
  simp only [smul_eq_mul] at h
  rw [show B/T*(u/B)+C/T*((1-u)/C) = 1/T by field_simp;ring,
    Real.div_rpow zero_le_one hT.le,Real.one_rpow,Real.div_rpow hu.1 hb.le,
    Real.div_rpow hu' hc.le] at h
  change phase p α β γ (B/T) ≤ phase p α β γ u
  rw [hv]
  unfold phase
  refine sub_le_sub ?_ le_rfl
  rw [show β^(-p) = B/B^p from (eq_div_iff (Real.rpow_pos_of_pos hb _).ne').mpr
      (scale_identity hp hβ),
    show γ^(-p) = C/C^p from (eq_div_iff (Real.rpow_pos_of_pos hc _).ne').mpr
      (scale_identity hp hγ)]
  convert mul_le_mul_of_nonneg_left h hT.le using 1 <;> field_simp

theorem phase_minimum_exact (hp : 2 < p) (hβ : 0 < β) (hγ : 0 < γ) (α : ℝ) :
    let B := β^(p/(p-1))
    let C := γ^(p/(p-1))
    let T := B+C
    IsMinOn (phase p α β γ) (Icc 0 1) (B/T) ∧
      phase p α β γ (B/T) = T^(1-p) - α^(-p) := by
  intro B C T
  have hT : 0 < T := add_pos (Real.rpow_pos_of_pos hβ _) (Real.rpow_pos_of_pos hγ _)
  rw [Real.rpow_sub hT,Real.rpow_one]
  exact phase_minimum hp hβ hγ α

theorem block_minimum (hp : 2 < p) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (ht : α^(p/(p-1)) ≤ β^(p/(p-1)) + γ^(p/(p-1))) :
    ∃ u ∈ Ioo (0:ℝ) 1, phase p α β γ u ≤ 0 := by
  let r := p/(p-1)
  let B := β^r
  let C := γ^r
  let T := B+C
  have hb : 0 < B := Real.rpow_pos_of_pos hβ _
  have hc : 0 < C := Real.rpow_pos_of_pos hγ _
  have hT : 0 < T := add_pos hb hc
  have h : p-1 ≠ 0 := by linarith
  refine ⟨B/T, ⟨div_pos hb hT,(div_lt_one hT).mpr (lt_add_of_pos_right _ hc)⟩,?_⟩
  have e₂ : α^(-p) = ((α^r)^(p-1))⁻¹ := by
    rw [Real.rpow_neg hα.le,← Real.rpow_mul hα.le,show r*(p-1) = p from div_mul_cancel₀ _ h]
  have e₃ : T^(1-p) = (T^(p-1))⁻¹ := by
    rw [show 1-p = -(p-1) by ring,Real.rpow_neg hT.le]
  have he : T^(1-p) ≤ α^(-p) := by
    rw [e₂,e₃]
    simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hα r) _)
      (Real.rpow_le_rpow (Real.rpow_nonneg hα.le _) ht (by linarith : 0 ≤ p-1))
  rw [(phase_minimum_exact hp hβ hγ α).2]
  exact sub_nonpos.mpr he

theorem triple_increasing (hp : 2 < p) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (ht : Triangle p α β γ) :
    StrictMonoOn (fun s => ratio (weight p) (phase p α β γ) (s^p)) (Ioi 0) := by
  obtain ⟨a,ha,hmin⟩ := block_minimum hp hα hβ hγ ht.1
  have hp' : 0 < p := by linarith
  have h1 : 0 < p-1 := by linarith
  have hw : Continuous (weight p) := by unfold weight; fun_prop (disch := positivity)
  have hc : Continuous (phase p α β γ) := by unfold phase; fun_prop (disch := positivity)
  have hd : Continuous (phaseD p β γ) := by unfold phaseD; fun_prop (disch := positivity)
  have hpos (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : 0 < weight p u :=
    mul_pos (Real.rpow_pos_of_pos hu.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)
  intro x hx y hy hxy
  exact strict_ratio hw hpos hc hd (phase_deriv p α β γ) (phase_ratio hp hβ hγ) ha hmin
    (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _) (Real.rpow_lt_rpow (le_of_lt hx) hxy hp')

end Lp.Triple
end
#print axioms Lp.Triple.triple_increasing
