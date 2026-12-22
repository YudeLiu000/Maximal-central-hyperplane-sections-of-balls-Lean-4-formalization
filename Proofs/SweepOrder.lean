import SmallScales
import InsertedCone

/-! Reordering the actual coordinates so that the paired and triangular
blocks come first, followed by every remaining small singleton. -/
noncomputable section
open MeasureTheory Filter Set Real Topology
namespace Lp.Layers

inductive Bundle (p : ℝ) : List ℝ → Prop
| nil : Bundle p []
| pair {a : ℝ} {l : List ℝ} :
    0 < a → Bundle p l → Bundle p (a :: a :: l)
| triple {a b c : ℝ} {l : List ℝ} :
    0 < a → 0 < b → 0 < c → Triangle p a b c → Bundle p l →
    Bundle p (a :: b :: c :: l)

variable {n : ℕ} {p c₀ : ℝ}

theorem unbundle {a : E n} (ha : ∀ k, 0 ≤ a k) {s : Finset (Fin n)}
    (hs : Split p a c₀ s) :
    ∃ l v : List ℝ, (s.toList.map (fun k => a k)).Perm (l ++ v) ∧
      Bundle p l ∧ ∀ t ∈ v, 0 ≤ t ∧ t ≤ c₀ := by
  induction hs with
  | nil => exact ⟨[],[],by simp,.nil,by simp⟩
  | @small s i hi he _ ih =>
    obtain ⟨l,v,h,hl,hv⟩ := ih
    refine ⟨l,a i :: v,?_,hl,List.forall_mem_cons.mpr ⟨⟨ha i,he⟩,hv⟩⟩
    have h₀ := (Finset.toList_insert hi).map (fun k => a k)
    exact (h₀.trans (h.cons (a i))).trans (List.perm_middle.symm)
  | @pair s i j hi hj hij hpos he _ ih =>
    obtain ⟨l,v,h,hl,hv⟩ := ih
    refine ⟨a i :: a i :: l,v,?_,.pair hpos hl,hv⟩
    have hi' : i ∉ insert j s := by simp [hij,hi]
    have h₀ := (Finset.toList_insert hi').map (fun k => a k)
    have h₁ := (Finset.toList_insert hj).map (fun k => a k)
    have h₂ := h₀.trans ((h₁.trans (h.cons (a j))).cons (a i))
    simpa only [he,List.cons_append] using h₂
  | @triple s i j k hi hj hk hij hjk hik h₁ h₂ h₃ ht _ ih =>
    obtain ⟨l,v,h,hl,hv⟩ := ih
    refine ⟨a i :: a j :: a k :: l,v,?_,.triple h₁ h₂ h₃ ht hl,hv⟩
    have hi' : i ∉ insert j (insert k s) := by simp [hij,hik,hi]
    have hj' : j ∉ insert k s := by simp [hjk,hj]
    have hx := (Finset.toList_insert hi').map (fun k => a k)
    have hy := (Finset.toList_insert hj').map (fun k => a k)
    have hz := (Finset.toList_insert hk).map (fun k => a k)
    exact hx.trans ((hy.trans ((hz.trans (h.cons (a k))).cons (a j))).cons (a i))

theorem tail_perm (a : E (n+2)) {i j : Fin (n+2)} (hij : i ≠ j) :
    (List.ofFn (tail a i j)).Perm ((rest i j).toList.map (fun k => a k)) := by
  let φ := fun k : Fin n => pivot i j k.succ.succ
  have hinj : Function.Injective φ := fun _ _ h =>
    Fin.succ_injective _ (Fin.succ_injective _ ((pivot i j).injective h))
  have he : (List.ofFn φ).Perm (rest i j).toList := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hinj) (Finset.nodup_toList _)).mpr
    intro k
    rw [Finset.mem_toList,List.mem_ofFn]
    constructor
    · rintro ⟨u,rfl⟩
      exact tail_mem _ _ hij u
    intro hk
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hk
    obtain ⟨v,rfl⟩ := (pivot i j).surjective k
    revert h₁ h₂
    refine Fin.cases ?_ (fun u => Fin.cases ?_ (fun t => ?_) u) v
    · exact fun _ h => (h (pivot_zero hij)).elim
    · exact fun h _ => (h (pivot_one i j)).elim
    exact fun _ _ => ⟨t,rfl⟩
  have ht := he.map (fun k => a k)
  rw [List.map_ofFn] at ht
  exact ht

def sweep (p : ℝ) (l : List ℝ) (H : ℝ → ℝ) := l.foldr (fun a G => plus p a G) H

theorem sweep_cons (p a : ℝ) (l : List ℝ) (H : ℝ → ℝ) :
    sweep p (a :: l) H = plus p a (sweep p l H) := rfl

theorem sweep_append (p : ℝ) (l v : List ℝ) (H : ℝ → ℝ) :
    sweep p (l ++ v) H = sweep p l (sweep p v H) := by simp [sweep]

theorem sweep_eq (hp : 2 < p) (v : Fin n → ℝ) {H : ℝ → ℝ} (hH : TestControl H) :
    sweep p (List.ofFn v) H = offset (remainder p v) H := by
  obtain ⟨C,hC⟩ := hH.bounded
  induction n with
  | zero =>
    funext x
    rw [offset_remainder hp _ _ hH.cont.measurable]
    have he (z : Fin 0 → ℝ) : dot v z = 0 := by simp [dot]
    simp_rw [he,add_zero]
    unfold tensor
    rw [integral_mul_const,integral_fintype_prod_volume_eq_pow,f_mass hp,one_pow,one_mul]
    simp [sweep]
  | succ n ih =>
    let v' := fun i : Fin n => v i.succ
    have hr : v = Fin.cons (v 0) v' := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [v']
    rw [hr,List.ofFn_cons,sweep_cons,ih v']
    funext x
    exact (offset_cons hp (v 0) v' x hH.cont.measurable hC).symm

theorem sweep_list (hp : 2 < p) (l : List ℝ) {H : ℝ → ℝ} (hH : TestControl H) :
    sweep p l H = offset (remainder p l.get) H := by
  have h := sweep_eq hp l.get hH
  simpa using h

theorem sweep_control (hp : 2 < p) (l : List ℝ) {H : ℝ → ℝ} (hH : TestControl H) :
    TestControl (sweep p l H) := by
  letI := remainder_prob hp l.get
  rw [sweep_list hp l hH]
  exact hH.shifted _

theorem plus_comm (hp : 2 < p) (a b : ℝ) {H : ℝ → ℝ} (hH : TestControl H) :
    plus p a (plus p b H) = plus p b (plus p a H) := by
  obtain ⟨C,hC⟩ := hH.bounded
  funext x
  let G := fun y z => f p 1 y * (f p 1 z * H (x+a*y+b*z))
  have hc : Continuous (Function.uncurry G) := by
    have hf := f_cont hp 1
    have hh := hH.cont
    unfold Function.uncurry G
    fun_prop
  have hi : Integrable (Function.uncurry G) (volume.prod volume) := by
    apply (((f_one_int hp).norm.mul_prod (f_one_int hp).norm).mul_const C).mono'
      hc.aestronglyMeasurable
    filter_upwards with q
    simp only [Function.uncurry,G,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
  unfold plus
  simp_rw [← integral_const_mul]
  refine (integral_integral_swap (f := G) hi).trans ?_
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with y
  unfold G
  rw [show x+a*y+b*z = x+b*z+a*y by ring,mul_left_comm]

theorem sweep_perm (hp : 2 < p) {l v : List ℝ} (h : l.Perm v)
    {H : ℝ → ℝ} (hH : TestControl H) : sweep p l H = sweep p v H := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [sweep_cons,sweep_cons,ih]
  | swap a b l => exact plus_comm hp b a (sweep_control hp l hH)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem split_offset (hp : 2 < p) {a : E (n+2)} (ha : ∀ k, 0 ≤ a k)
    {i j : Fin (n+2)} (hij : i ≠ j) (hs : Split p a (a j) (rest i j))
    (hlarge : ∃ k ∈ rest i j, a j < a k) :
    ∃ (l : List ℝ) (m : ℕ) (v : Fin m → ℝ), Bundle p l ∧ l ≠ [] ∧
      (∀ k, 0 ≤ v k ∧ v k ≤ a j) ∧
      ∀ H : ℝ → ℝ, TestControl H →
        offset (remainder p (tail a i j)) H = sweep p l (offset (remainder p v) H) := by
  obtain ⟨l,w,he,hl,hw⟩ := unbundle ha hs
  have hne : l ≠ [] := by
    intro h
    obtain ⟨k,hk,hgt⟩ := hlarge
    have hmem : a k ∈ l ++ w := he.mem_iff.mp
      (List.mem_map.mpr ⟨k, Finset.mem_toList.mpr hk, rfl⟩)
    rw [h,List.nil_append] at hmem
    exact hgt.not_ge (hw _ hmem).2
  refine ⟨l,w.length,w.get,hl,hne,fun k => hw _ (List.get_mem w k),fun H hH => ?_⟩
  rw [← sweep_eq hp _ hH, sweep_perm hp ((tail_perm a hij).trans he) hH,
    sweep_append,sweep_list hp w hH]

end Lp.Layers
end
#print axioms Lp.Layers.split_offset
