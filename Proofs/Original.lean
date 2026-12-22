import IntroConstants
import PlanarChords
import CitedCoordinate
import CitedCube
import CitedConcavity
import Restore4BE
import CitedStatements
import Restore2Laws
import Restore3Geometry
import Restore3Strict
import Restore3Endpoints
import Restore3Laplace
import Restore4Core
import Restore4Taylor
import Restore4Mirror
import Restore4Endpoint
import Restore4Product
import Restore4Root
import Restore4Sturm
import Restore4Peak
import Restore4Log
import Restore4Exact
import Restore4Support
import Restore4Bounds
import Restore4Curvature
import Restore4Window
import Restore5V
import Restore5AC
import Restore5Join
import Restore5Auxiliary
import Restore5Barrier
import Restore5Regular
import Restore5Curvature
import Restore5Expectation
import Restore5Smooth
import Restore5Primitive
import Restore5Tonelli
import Restore5Secant
import Restore5Parts
import Restore5Weights
import Restore5Crossings
import Restore5Beta
import Restore5Bounds
import Restore5Gain
import Restore5Q
import Restore5K
import Restore5Inputs
import Conditioning
import LowTailMono
import ThreeMinimum
import OverlapSign
import OverlapOrigin
import SectionContinuity
import AreaContinuity
import ScalarLaw
import PrelimDensity
import MainTheorem
import AppendixUniform
import MomentConvexity
import SphereLocal
import ChordFamily
import QuadraticMain
import SmallEndpoints
import FamilyPower
import TwoChordConclusion
import Corollary
import Statements
import SpaceRadii
import SpaceDirection
import SpaceSumLaw
import IntroSharp
import ManuscriptEnvelope
import PhiAnalytic

/-! Initial manuscript, Theorem 1.1.
Compare this statement with lines 149–159 of the saved source.
The corollary and asymptotic formula below use the same exponents. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace Lp

theorem original_main :
    ∃ (pn : ℕ → ℝ) (pInf : ℝ),
      (∀ n, 3 ≤ n → 2 < pn n) ∧
      (∀ n, 3 ≤ n → ∀ p, 2 < p →
        (sectionVol p (diag n n) = sectionVol p (diag n 2) ↔ p = pn n)) ∧
      (∀ n, 3 ≤ n → ∀ p, 2 < p → ∀ a : E n,
        Maximizes p a ↔
          (p ≤ pn n ∧ Orbit a (diag n n)) ∨ (pn n ≤ p ∧ Orbit a (diag n 2))) ∧
      StrictMonoOn pn (Ici 3) ∧ Tendsto pn atTop (𝓝 pInf) ∧ 2 < pInf ∧
      (∀ p, 2 < p →
        (Tendsto (fun n => sectionVol p (diag n 2) / sectionVol p (diag n n))
          atTop (𝓝 1) ↔ p = pInf)) :=
  main_theorem

open Asymptotics in
theorem original_with_bounds :
    ∃ (pn : ℕ → ℝ) (pInf : ℝ), Thresholds W pn pInf ∧
      (∀ n, 3 ≤ n → ∀ p, 2 < p →
        (sectionVol p (diag n n) = sectionVol p (diag n 2) ↔ p = pn n)) ∧
      (∀ n, 3 ≤ n → ∀ p, 2 < p → ∀ a : E n,
        Maximizes p a ↔
          (p ≤ pn n ∧ Orbit a (diag n n)) ∨ (pn n ≤ p ∧ Orbit a (diag n 2))) ∧
      Numerical.BoundsConclusion pn ∧ 26.2645 < pInf ∧ pInf < 26.2655 ∧
      0 < Appendix.leading pInf ∧
      ((fun n => pInf-pn n-Appendix.leading pInf/(n:ℝ)) =O[atTop]
        (fun n : ℕ => 1/(n:ℝ)^2)) ∧
      ((fun n => pInf-pn n) ~[atTop] (fun n : ℕ => Appendix.leading pInf/(n:ℝ))) := by
  obtain ⟨pn,pInf,h,hh⟩ := Numerical.appendix
  refine ⟨pn,pInf,h,?_,fun _ hn _ hp => classification all_inputs h hn hp,hh⟩
  intro n hn p hp
  rw [← h.tie hn hp,diagonal_identity,← padding hn hp]
  exact (div_left_inj' (scale_pos n hp).ne').symm


/- Both dimension criteria and the uniform expansion accompany the same
    thresholds as the classification, with no additional hypotheses. -/
open Arc.Fourier in
open Asymptotics in
theorem original_complete :
    ∃ (pn : ℕ → ℝ) (pInf : ℝ), Thresholds W pn pInf ∧
      (∀ n, 3 ≤ n → ∀ p, 2 < p →
        (sectionVol p (diag n n) = sectionVol p (diag n 2) ↔ p = pn n)) ∧
      (∀ n, 3 ≤ n → ∀ p, 2 < p → ∀ a : E n,
        Maximizes p a ↔
          (p ≤ pn n ∧ Orbit a (diag n n)) ∨ (pn n ≤ p ∧ Orbit a (diag n 2))) ∧
      Numerical.BoundsConclusion pn ∧ 26.2645 < pInf ∧ pInf < 26.2655 ∧
      0 < Appendix.leading pInf ∧
      ((fun n => pInf-pn n-Appendix.leading pInf/(n:ℝ)) =O[atTop]
        (fun n : ℕ => 1/(n:ℝ)^2)) ∧
      ((fun n => pInf-pn n) ~[atTop] (fun n : ℕ => Appendix.leading pInf/(n:ℝ))) ∧
      Introduction.Consequences pn pInf ∧
      Introduction.ComparisonOutside pInf ∧ Numerical.SharpComparison pn pInf ∧
      (∀ p, 2 < p → (Low.L p 4 1 ≤ Low.L p 4 2 ∧ -8 * Low.L p 4 1 ≤ 0) ∧
    (Low.L p 5 1 ≤ Low.L p 5 2 ∧ 10 * Low.L p 5 1 - 20 * Low.L p 5 2 ≤ 0)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ q ∈ Ioo (0:ℝ) (1/2), |Appendix.A (theta q)/(1-W n q)-(n:ℝ)| ≤ 48) := by
  obtain ⟨pn,pInf,h,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := original_with_bounds
  exact ⟨pn,pInf,h,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,Introduction.consequences_of h,
    Introduction.comparison_except_one_of h,
    Numerical.sharpComparison_of h,
    fun _ hp => Low.corrections_upper hp,Appendix.Bn_uniform_eventually⟩

end Lp
end

#print axioms Lp.original_complete

#print Lp.ballP
#print Lp.plane
#print Lp.sectionVol
#print Lp.diag
#print Lp.Orbit
#print Lp.Maximizes
#print Lp.all_inputs
#print Lp.Bounds.UniqueMaximum
#print Lp.Numerical.Bp
#print Lp.Numerical.error
#print Lp.Numerical.BoundsConclusion
#print Lp.Appendix.leading
#print Lp.original_main

-- Additional identities and corollaries, with the actual section volume.
#print axioms Lp.all_inputs
#print axioms Lp.Space.radius_gamma
#print axioms Lp.Space.radius_beta
#print axioms Lp.Introduction.sharp_all
#print axioms Lp.Numerical.limit_exponent
#print axioms Lp.Numerical.locate_dimension
#print axioms Lp.Arc.Fourier.mainpart
#print axioms Lp.Arc.Fourier.main_quadratic
#print axioms Lp.Low.low_table

-- Intermediate equalities and the critical-point argument used by the proofs.
#check Lp.FourierTail.variance_formula
#check Lp.FourierTail.standard_law
#check Lp.FourierTail.chi_expectation
#check Lp.C_origin
#check Lp.FourierTail.density_scaled
#check Lp.FourierTail.marginal_scaled
#check Lp.FourierTail.W_convolution
#check Lp.pair_explicit
#check Lp.pair_origin_exact
#check Lp.Arc.positive_interval_exact
#check Lp.Arc.critical_of_interval
#check Lp.Arc.critical_with_open_interval
#check Lp.Arc.critical_from_sign
#check Lp.Overlap.overlap_sign_interval
#check Lp.arc_bound_exact
#check Lp.Space.exact_radial
#check Lp.Space.exact_diagonal
#check Lp.Introduction.finite_maximum

-- Statements in manuscript order. Each type is printed by Lean.

-- thm:main
#check Lp.original_main
#print axioms Lp.original_main
#check Lp.original_with_bounds
#print axioms Lp.original_with_bounds

-- lem:moment-convexity
#check Lp.Moments.endpoints
#print axioms Lp.Moments.endpoints
#check Lp.Moments.C_strict
#print axioms Lp.Moments.C_strict
#check Lp.Moments.theta_strict
#print axioms Lp.Moments.theta_strict
#check Lp.Moments.log_strict
#print axioms Lp.Moments.log_strict
#check Lp.Moments.series
#print axioms Lp.Moments.series

-- lem:average
#check Lp.average
#print axioms Lp.average

-- prop:shape
#check Lp.shape_proved
#print axioms Lp.shape_proved
#check Lp.sphere_local_iff
#print axioms Lp.sphere_local_iff

-- cor:arcmonotone
#check Lp.arc_tail_increase
#print axioms Lp.arc_tail_increase
#check Lp.diagonal_increase
#print axioms Lp.diagonal_increase

-- lem:blocks
#check Lp.Space.groupLaw_eq
#print axioms Lp.Space.groupLaw_eq
#check Lp.Space.blocks
#print axioms Lp.Space.blocks

-- lem:product
#check Lp.Space.fixed_product
#print axioms Lp.Space.fixed_product

-- lem:twowidth
#check Lp.Width.two_width_inequality
#print axioms Lp.Width.two_width_inequality

-- prop:interpolate
#check Lp.Arc.Fourier.interpolate
#print axioms Lp.Arc.Fourier.interpolate

-- lem:fourshape
#check Lp.Arc.Fourier.LobeFamily.H_deriv
#print axioms Lp.Arc.Fourier.LobeFamily.H_deriv
#check Lp.Arc.Fourier.LobeFamily.shape_statement
#print axioms Lp.Arc.Fourier.LobeFamily.shape_statement
#check Lp.Arc.Fourier.LobeFamily.fourshape
#print axioms Lp.Arc.Fourier.LobeFamily.fourshape

-- lem:iconvex
#check Lp.Arc.Fourier.iconvex
#print axioms Lp.Arc.Fourier.iconvex

-- lem:fourzeros
#check Lp.Arc.Fourier.fourzeros
#print axioms Lp.Arc.Fourier.fourzeros

-- lem:lobeenvelope
#check Lp.Arc.Fourier.LobeFamily.lobeenvelope
#print axioms Lp.Arc.Fourier.LobeFamily.lobeenvelope

-- lem:tailuniform
#check Lp.Arc.Fourier.tailuniform
#print axioms Lp.Arc.Fourier.tailuniform

-- lem:tailsmall
#check Lp.Arc.Fourier.tailsmall
#print axioms Lp.Arc.Fourier.tailsmall

-- lem:arcintegral
#check Lp.Overlap.three_formula
#print axioms Lp.Overlap.three_formula

-- lem:signcondition
#check Lp.signcondition
#print axioms Lp.signcondition

-- lem:uvdecrease
#check Lp.Overlap.Manuscript.ratio
#print axioms Lp.Overlap.Manuscript.ratio

-- lem:overlapbounds
#check Lp.Overlap.Manuscript.overlapbounds
#print axioms Lp.Overlap.Manuscript.overlapbounds

-- lem:uvderivatives
#check Lp.Overlap.Manuscript.twice_differentiable
#print axioms Lp.Overlap.Manuscript.twice_differentiable
#check Lp.Overlap.Manuscript.overlap_curvature
#print axioms Lp.Overlap.Manuscript.overlap_curvature

-- lem:wn
#check Lp.wn
#print axioms Lp.wn

-- lem:wtwo
#check Lp.wtwo
#print axioms Lp.wtwo

-- cor:bounds
#check Lp.Numerical.cor_bounds
#print axioms Lp.Numerical.cor_bounds

-- lem:uniformdiag
#check Lp.Arc.Fourier.uniformdiag
#print axioms Lp.Arc.Fourier.uniformdiag

-- lem:lowdiag
#check Lp.Numerical.lowdiag
#print axioms Lp.Numerical.lowdiag

/- Initial manuscript, specific intermediate statements and proof methods. -/
#check Lp.Arc.Fourier.ClosedLayer.chord_deriv_within
#print axioms Lp.Arc.Fourier.ClosedLayer.chord_deriv_within
#check Lp.Arc.Fourier.ClosedLayer.inner_rescaled
#print axioms Lp.Arc.Fourier.ClosedLayer.inner_rescaled
#check Lp.Arc.Fourier.ClosedLayer.rescaled_strict_anti
#print axioms Lp.Arc.Fourier.ClosedLayer.rescaled_strict_anti
#check Lp.Arc.Fourier.ClosedLayer.support_deriv_double
#print axioms Lp.Arc.Fourier.ClosedLayer.support_deriv_double
#check Lp.Arc.Fourier.ClosedLayer.support_deriv_right
#print axioms Lp.Arc.Fourier.ClosedLayer.support_deriv_right
#check Lp.Arc.Fourier.ClosedLayer.support_deriv_strict
#print axioms Lp.Arc.Fourier.ClosedLayer.support_deriv_strict
#check Lp.Arc.Fourier.Scale.Equation.star_bound_closed
#print axioms Lp.Arc.Fourier.Scale.Equation.star_bound_closed
#check Lp.Arc.Fourier.Scale.Equation.star_cont_sq
#print axioms Lp.Arc.Fourier.Scale.Equation.star_cont_sq
#check Lp.Arc.Fourier.Scale.Equation.star_deriv_closed
#print axioms Lp.Arc.Fourier.Scale.Equation.star_deriv_closed
#check Lp.Arc.Fourier.Scale.Equation.star_second_closed
#print axioms Lp.Arc.Fourier.Scale.Equation.star_second_closed
#check Lp.Arc.Fourier.density_crossing
#print axioms Lp.Arc.Fourier.density_crossing
#check Lp.Arc.Fourier.density_tail_order
#print axioms Lp.Arc.Fourier.density_tail_order
#check Lp.Arc.Fourier.reverse_chebyshev_integral
#print axioms Lp.Arc.Fourier.reverse_chebyshev_integral
#check Lp.Arc.Fourier.section_interior
#print axioms Lp.Arc.Fourier.section_interior
#check Lp.Arc.fourth_convex
#print axioms Lp.Arc.fourth_convex
#check Lp.Arc.three_interior_original
#print axioms Lp.Arc.three_interior_original
#check Lp.Arc.three_signcondition
#print axioms Lp.Arc.three_signcondition
#check Lp.Diagonal.convex_sign
#print axioms Lp.Diagonal.convex_sign
#check Lp.Introduction.arc_bound_from
#print axioms Lp.Introduction.arc_bound_from
#check Lp.Numerical.R_second_step
#print axioms Lp.Numerical.R_second_step
#check Lp.Numerical.euler_second
#print axioms Lp.Numerical.euler_second
#check Lp.Numerical.second_telescope
#print axioms Lp.Numerical.second_telescope
#check Lp.Overlap.Manuscript.L_odd_factor
#print axioms Lp.Overlap.Manuscript.L_odd_factor
#check Lp.Overlap.Manuscript.L_odd_inverse
#print axioms Lp.Overlap.Manuscript.L_odd_inverse
#check Lp.Overlap.Manuscript.M_extension
#print axioms Lp.Overlap.Manuscript.M_extension
#check Lp.Overlap.Manuscript.ac_parts_interval
#print axioms Lp.Overlap.Manuscript.ac_parts_interval
#check Lp.Overlap.Manuscript.delta_coefficient
#print axioms Lp.Overlap.Manuscript.delta_coefficient
#check Lp.Overlap.Manuscript.negAverage_parts
#print axioms Lp.Overlap.Manuscript.negAverage_parts
#check Lp.Overlap.Manuscript.oddL
#print axioms Lp.Overlap.Manuscript.oddL
#check Lp.Overlap.Manuscript.raw_parts
#print axioms Lp.Overlap.Manuscript.raw_parts
#check Lp.PairKernel.Profile.ordered
#print axioms Lp.PairKernel.Profile.ordered
#check Lp.PairKernel.Profile.strict
#print axioms Lp.PairKernel.Profile.strict
#check Lp.Space.Joint.origin_profile
#print axioms Lp.Space.Joint.origin_profile
#check Lp.Space.Joint.strict_from_joint
#print axioms Lp.Space.Joint.strict_from_joint
#check Lp.Space.RadialRemainder.rotational
#print axioms Lp.Space.RadialRemainder.rotational
#check Lp.Space.RotationInvariant
#print axioms Lp.Space.RotationInvariant
#check Lp.Space.RotationInvariant.spherical
#print axioms Lp.Space.RotationInvariant.spherical
#check Lp.Space.rotation_transitive
#print axioms Lp.Space.rotation_transitive
#check Lp.Space.spatial_weak
#print axioms Lp.Space.spatial_weak
#check Lp.Space.sumDensity_marginal
#print axioms Lp.Space.sumDensity_marginal
#check Lp.Space.sumDensity_valid
#print axioms Lp.Space.sumDensity_valid
#check Lp.Width.conditionalMean_ratio
#print axioms Lp.Width.conditionalMean_ratio
#check Lp.Width.densityMean_ratio
#print axioms Lp.Width.densityMean_ratio
#check Lp.Width.radialMarginal_integrable
#print axioms Lp.Width.radialMarginal_integrable
#check Lp.Width.regular_coordinate
#print axioms Lp.Width.regular_coordinate
#check Lp.all_bounded
#print axioms Lp.all_bounded
#check Lp.arc_by_dimension
#print axioms Lp.arc_by_dimension
#check Lp.endpoint_only
#print axioms Lp.endpoint_only
#check Lp.sphere_global_iff
#print axioms Lp.sphere_global_iff
