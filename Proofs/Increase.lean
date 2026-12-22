import Uniform

noncomputable section
open Real Set
namespace Lp
variable {n : ℕ} {p t : ℝ}

def squaredVolume (n : ℕ) (p : ℝ) (x : Fin n → ℝ) := sectionVol p (roots x)

/-- Smoothness is required only at the interior points of this curve. -/
def SquaredRegular (n : ℕ) (p : ℝ) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) (stopAt n), DifferentiableAt ℝ (squaredVolume (n+1) p) (along n t)

theorem line_derivative {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (h : DifferentiableAt ℝ f x) (d : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (x + (r-t) • d)) (fderiv ℝ f x d) t := by
  have hg : HasDerivAt (fun r : ℝ => x + (r-t) • d) d t := by
    simpa using (((hasDerivAt_id' t).sub_const t).smul_const d).const_add x
  have hh : HasFDerivAt f (fderiv ℝ f x) (x + (t-t) • d) := by
    simpa using h.hasFDerivAt
  exact hh.comp_hasDerivAt t hg

theorem drop_permutation (n : ℕ) (i r : Fin n) (t δ : ℝ) :
    Orbit (balance (uniformPath n t) i.castSucc (Fin.last n) δ)
      (balance (uniformPath n t) r.castSucc (Fin.last n) δ) := by
  let σ := Equiv.swap i.castSucc r.castSucc
  have hf : σ (Fin.last n) = Fin.last n :=
    Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm (Fin.castSucc_ne_last _).symm
  have hr : σ r.castSucc = i.castSucc := Equiv.swap_apply_right _ _
  have hi : uniformPath n t i.castSucc = uniformPath n t r.castSucc := by
    simp [uniformPath,roots,along]
  refine ⟨σ, fun k => ?_⟩
  have h₁ : σ k = i.castSucc ↔ k = r.castSucc := by
    exact ⟨fun h => σ.injective (h.trans hr.symm),fun h => h ▸ hr⟩
  have h₂ : σ k = Fin.last n ↔ k = Fin.last n :=
    ⟨fun h => σ.injective (h.trans hf.symm),fun h => h ▸ hf⟩
  have he : uniformPath n t (σ k) = uniformPath n t k := by
    simp only [uniformPath,roots,along,PiLp.toLp_apply,h₂]
  simp only [balance,PiLp.toLp_apply,h₁,h₂,he,hi]

theorem drop_positive (hn : 3 ≤ n) (hp : 2 < p) (h : RadialInput (n+1) p)
    (ht : t ∈ Ioo (0:ℝ) (stopAt n)) (i : Fin n) :
    0 < deriv (fun δ => sectionVol p (balance (uniformPath n t) i.castSucc (Fin.last n) δ)) 0 := by
  let r : Fin n := ⟨n-1, by omega⟩
  have hr : r.val = n-1 := rfl
  have hr' : r.castSucc.val = n-1 := rfl
  let a := uniformPath n t
  have htop (j : Fin (n+1)) (hj : j.val < n) : a j = √((1-t)/(n:ℝ)) := by
    have hne : j ≠ Fin.last n := by intro e; simp [e] at hj
    simp [a,uniformPath,roots,along,hne]
  have hbot : a (Fin.last n) = √t := by simp [a,uniformPath,roots,along]
  have hlt : a (Fin.last n) < a r.castSucc := by
    rw [hbot,htop r.castSucc r.isLt]
    apply Real.sqrt_lt_sqrt ht.1.le
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have ht' := ht.2
    unfold stopAt at ht'
    rw [lt_div_iff₀ hn']
    linarith [(lt_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp ht']
  have hel : Eligible a r.castSucc (Fin.last n) := by
    refine ⟨by simp [hr]; omega,.inr ⟨by omega,?_,?_⟩⟩
    · exact fun k l hk hl => (htop k (by omega)).trans (htop l (by omega)).symm
    exact fun k _ hk => (htop k (by omega)).trans (htop r.castSucc r.isLt).symm
  have hd : Antitone (fun k => a k) := by
    intro k l hkl
    change a l ≤ a k
    have hlast : (Fin.last n).val = n := rfl
    by_cases hk : k = Fin.last n
    · rw [show k = l by omega]
    rw [htop k (by omega)]
    by_cases hl : l = Fin.last n
    · rw [hl, ← htop r.castSucc r.isLt]; exact hlt.le
    rw [htop l (by omega)]
  have ha (j) : 0 ≤ a j := Real.sqrt_nonneg _
  have heq := funext (fun δ => (drop_permutation n i r t δ).volume_eq p)
  rw [heq]
  exact h.origin_positive (uniform_norm hn (Ioo_subset_Icc_self ht)) ha
    (Fin.castSucc_ne_last r) hlt (hel.split hp ha hd hlt)
    (by change 0 < a (Fin.last n); rw [hbot]; exact Real.sqrt_pos.mpr ht.1)


theorem uniform_increase (hn : 3 ≤ n) (hp : 2 < p) (h : RadialInput (n+1) p)
    (hr : SquaredRegular n p) :
    StrictMonoOn (fun t => sectionVol p (uniformPath n t)) (Icc 0 (stopAt n)) := by
  have hct : ContinuousOn (fun t => sectionVol p (uniformPath n t)) (Icc 0 (stopAt n)) := by
    apply (section_continuous (n+1) (by linarith : 0 < p)).comp (uniform_cont n).continuousOn
    intro t ht
    rw [Metric.mem_sphere,dist_zero_right,uniform_norm hn ht]
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hct
  intro t ht
  rw [interior_Icc] at ht
  have hlin := hr t ht
  let L := fderiv ℝ (squaredVolume (n+1) p) (along n t)
  have hd (i : Fin n) : 0 < L (dropDirection i.castSucc (Fin.last n)) := by
    have he := line_derivative hlin (dropDirection i.castSucc (Fin.last n)) 0
    have haux : (fun r : ℝ => squaredVolume (n+1) p
        (along n t + (r-0) • dropDirection i.castSucc (Fin.last n))) =
        (fun r => sectionVol p (balance (uniformPath n t) i.castSucc (Fin.last n) r)) := by
      funext r
      rw [sub_zero, squaredVolume, roots_drop (along_pos hn (Ioo_subset_Icc_self ht))]
      rfl
    rw [haux] at he
    exact (drop_positive hn hp h ht i).trans_eq he.deriv
  have he := line_derivative hlin (uniformSlope n) t
  have haux : (fun s : ℝ => squaredVolume (n+1) p
      (along n t + (s-t) • uniformSlope n)) = (fun s => sectionVol p (uniformPath n s)) := by
    funext s
    rw [← along_affine hn]
    rfl
  rw [haux] at he
  rw [he.deriv]
  change 0 < L (uniformSlope n)
  rw [uniformSlope,map_smul,map_sum,smul_eq_mul]
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact mul_pos (by positivity) (Finset.sum_pos (fun i _ => hd i) ⟨⟨0, by omega⟩,Finset.mem_univ _⟩)

theorem diag_step (hn : 3 ≤ n) (hp : 2 < p) (h : RadialInput (n+1) p)
    (hr : SquaredRegular n p) :
    sectionVol p (diag (n+1) n) < sectionVol p (diag (n+1) (n+1)) := by
  have hst := stopAt_pos n
  have hlt := uniform_increase hn hp h hr (left_mem_Icc.mpr hst.le)
    (right_mem_Icc.mpr hst.le) hst
  simpa only [uniform_start,uniform_end hn] using hlt

end Lp
end
