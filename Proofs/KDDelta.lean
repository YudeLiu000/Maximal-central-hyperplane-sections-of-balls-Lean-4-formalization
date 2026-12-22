import TriplePerm
import KDLayer

noncomputable section
open Set Real MeasureTheory Filter
namespace Lp.Triple
open Layers
variable {p α β γ a b u v : ℝ}

def stagger (p β γ a t : ℝ) := two p β γ (t+a) - two p β γ (t-a)

theorem avg_kd_int (hp : 2 < p) (hb : 0 < β) (hc : 0 < γ) (a t : ℝ) :
    Integrable (fun b => ∫ c, kd a b c t ∂law p γ) (law p β) := by
  apply ((length_avg_int hp hb hc (t+a)).sub (length_avg_int hp hb hc (t-a))).congr
  filter_upwards [law_ae p β] with b hb'
  exact (integral_sub (length_int hp hc hb' _) (length_int hp hc hb' _)).symm

theorem kd_delta (hp : 2 < p) (hb : 0 < β) (hc : 0 < γ)
    (hu : 0 < u) (hv : u < v) (ha : 0 < a) :
    stagger p β γ a v / v - stagger p β γ a u / u =
      ∫ b, ∫ c, (cmp u v (b+c) a + cmp u v (a+c) b + cmp u v (a+b) c)
        ∂law p γ ∂law p β := by
  unfold stagger
  rw [kd_averaged hp hb hc,kd_averaged hp hb hc,← integral_div,← integral_div,
    ← integral_sub ((avg_kd_int hp hb hc a v).div_const v) ((avg_kd_int hp hb hc a u).div_const u)]
  apply integral_congr_ae
  filter_upwards [law_ae p β] with b hb'
  have hi (t : ℝ) : Integrable (fun c => kd a b c t) (law p γ) :=
    (length_int hp hc hb' _).sub (length_int hp hc hb' _)
  rw [← integral_div,← integral_div,← integral_sub ((hi v).div_const v) ((hi u).div_const u)]
  apply integral_congr_ae
  filter_upwards [law_ae p γ] with c hc'
  exact delta hu (hu.trans hv) a b c ha.le hb'.le hc'.le

theorem law_prod_sum {F G H : ℝ → ℝ → ℝ}
    (hf : Integrable (Function.uncurry F) ((law p β).prod (law p γ)))
    (hg : Integrable (Function.uncurry G) ((law p β).prod (law p γ)))
    (hh : Integrable (Function.uncurry H) ((law p β).prod (law p γ)))
    [IsFiniteMeasure (law p β)] [IsFiniteMeasure (law p γ)] :
    (∫ b, ∫ c, (F b c + G b c + H b c) ∂law p γ ∂law p β) =
      (∫ b, ∫ c, F b c ∂law p γ ∂law p β) + (∫ b, ∫ c, G b c ∂law p γ ∂law p β) +
        (∫ b, ∫ c, H b c ∂law p γ ∂law p β) := by
  have he := integral_prod _ ((hf.add hg).add hh)
  refine he.symm.trans ((integral_add (hf.add hg) hh).trans ?_)
  have he' : (∫ z, (Function.uncurry F + Function.uncurry G) z ∂(law p β).prod (law p γ)) =
      (∫ z, Function.uncurry F z ∂(law p β).prod (law p γ)) +
      ∫ z, Function.uncurry G z ∂(law p β).prod (law p γ) := integral_add hf hg
  rw [he',integral_prod _ hf,integral_prod _ hg,integral_prod _ hh]
  rfl

theorem delta_three (hp : 2 < p) (hb : 0 < β) (hc : 0 < γ)
    (hu : 0 < u) (hv : u < v) (ha : 0 < a) :
    stagger p β γ a v / v - stagger p β γ a u / u =
      (∫ b, ∫ c, cmp u v (b+c) a ∂law p γ ∂law p β) +
      (∫ b, ∫ c, cmp u v (a+c) b ∂law p γ ∂law p β) +
      (∫ b, ∫ c, cmp u v (a+b) c ∂law p γ ∂law p β) := by
  letI := width_finite hp hb
  letI := width_finite hp hc
  have hint (F : ℝ → ℝ → ℝ) (h : Continuous (Function.uncurry F))
      (hbnd : ∀ b c, 0 < b → 0 < c → ‖F b c‖ ≤ 1) :
      Integrable (Function.uncurry F) ((law p β).prod (law p γ)) := by
    apply (integrable_const (1:ℝ)).mono' h.aestronglyMeasurable
    filter_upwards [law_prod p β γ] with z hz
    exact hbnd _ _ hz.1 hz.2
  rw [kd_delta hp hb hc hu hv ha]
  apply law_prod_sum
  · exact hint _ ((cmp_cont hu hv).comp (f := fun z : ℝ × ℝ => (z.1+z.2,a)) (by fun_prop))
      (fun _ _ h k => cmp_le hu hv (add_pos h k) ha)
  · exact hint _ ((cmp_cont hu hv).comp (f := fun z : ℝ × ℝ => (a+z.2,z.1)) (by fun_prop))
      (fun _ _ h k => cmp_le hu hv (add_pos ha k) h)
  · exact hint _ ((cmp_cont hu hv).comp (f := fun z : ℝ × ℝ => (a+z.1,z.2)) (by fun_prop))
      (fun _ _ h k => cmp_le hu hv (add_pos ha h) k)

end Lp.Triple
end
