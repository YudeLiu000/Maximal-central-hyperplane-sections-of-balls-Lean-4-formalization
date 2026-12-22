import Original
import Lean.Util.CollectAxioms

/-! Independent audit of the environment read from the compiled modules.
This file contains commands only. No theorem of the paper imports this file. -/
open Lean

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let expected : List String := ["MaximalSections", "Continuity", "Blocks", "Kernel", "Balance", "Levels", "AreaDef", "DensityLayer", "DensityKernel", "LogDerivative", "GeneralDensity", "DiagonalDensity", "DensityChart", "AreaGraph", "Pairing", "QOrder", "QAppend", "Trapezoid", "Fold", "WidthIntegral", "WidthDerivative", "Transfer", "WidthLambda", "WidthMeans", "TwoWidths", "MeanFactors", "MeanPairing", "MeanSum", "WidthComparison", "RayFormula", "GeneratedRay", "OverlapRatio", "CurvKernel", "PairGeometry", "PairSlope", "CurvModel", "LayerSlope", "Secant", "MomentSign", "StandardDensity", "BetaGamma", "RadialBeta", "ExactPower", "FourierTail", "StandardBridge", "TestDensity", "WeightMoments", "ScoreInt", "ScoreBound", "ProductDensity", "WTestDerivative", "ZeroMoments", "DerivativeTest", "PairOverlap", "BetaAverages", "OverlapIntegrals", "SpatialDensity", "WidthMix", "WidthLaw", "OffsetKernel", "ProductLaw", "Conditioning", "KernelPositive", "Uniform", "Increase", "SmoothVolume", "ExactConditional", "ExactArea", "LocalShape", "ShapeDerivative", "ShapeJoint", "ShapeBounds", "WidthCharge", "SymmetricPair", "MovingWidths", "WidthChange", "RayMotion", "SmoothRay", "Triple", "TripleRatio", "TripleWindow", "BoxIntegral", "BoxLayers", "OffsetBoxes", "SignedKernel", "GaussianShape", "SingleWidths", "InsertedCone", "RampGrid", "BallLimit", "RampLimit", "KernelDecay", "KernelLaplace", "KernelAnalytic", "BalanceCurve", "LayerBalance", "ActualDensity", "SmallScales", "ProfileDensity", "MarginalLaw", "MarginalPositive", "MarginalApprox", "GeneralProduct", "OriginDensity", "OriginProduct", "OriginSymmetry", "ScalarLaw", "AppendZero", "Dimension", "EulerLambda", "CurvIso", "Curvature", "SectionContinuity", "AreaContinuity", "ArcRegular", "ArcEstimates", "NormalSlice", "ProfileRec", "PrelimDensity", "FourierInversion", "FoldGamma", "ThreeRaw", "ThreeDerivative", "ArcFourier", "ArcMain", "Restore4Log", "Restore4Exact", "ArcTail", "ArcLaplace", "RatioSub", "FoldRaw", "CommonWeight", "RatioFubini", "CriticalBase", "CriticalBeta", "CriticalQSmall", "CriticalQBound", "CriticalW", "CriticalOverlap", "ThreeFormula", "FourthParameter", "SweepOrder", "WindowBounds", "SumDensity", "CrossIntegral", "TestedSum", "WindowLaw", "TriplePerm", "KDLayer", "KDDelta", "TripleVelocity", "TripleConvex", "Magnitude", "StrictTrapezoid", "CapSlope", "CapIntegral", "RadialLayer", "RadialLift", "RadialConvex", "ProfileStep", "ProfilePair", "PairSpec", "BlockCore", "BundleDensity", "BundleClosure", "BlockKernel", "ActLemma", "PairScale", "BlockProfile", "FullDensity", "SpaceAxis", "SpacePlane", "SpaceConv", "SpaceDensity", "SpaceCombine", "SpaceProjection", "SpaceDifferentiation", "SpaceBlocks", "SpaceRadii", "SpaceRemainder", "SpaceSpherical", "SpaceAverage", "SpaceOrigin", "SpaceRotation", "SpaceProduct", "SpaceDensityLaw", "SpaceScaling", "SpaceSumLaw", "Restore3Geometry", "ExactVariance", "S4SincAll", "LobeFoundation", "FirstZero", "LobeReduction", "LobeEnvelope", "PhiInv", "PhiBarrier", "PhiRefined", "PhiBounds", "PhiInputs", "Restore4Root", "MomentConvexity", "Oscillation", "OverlapV", "OverlapQ", "OverlapGain", "OverlapPrimitive", "OverlapParts", "OverlapU", "OverlapCorrection", "OverlapComplete", "Restore5Weights", "OddFactorSeries", "PhiSeries", "PhiExtension", "PhiStrictBounds", "PhiAnalytic", "Exact5Series", "Restore5Crossings", "Restore5Secant", "Restore5Beta", "Restore5Join", "R93OddInverse", "Restore5Regular", "Restore5Primitive", "Restore5AC", "Restore5Auxiliary", "Exact5Delta", "Restore5Barrier", "Restore5Bounds", "Restore5V", "Exact5Origin", "Restore5Q", "Restore5Smooth", "Restore5Tonelli", "Exact5AC", "R93ACParts", "Restore5Parts", "Restore5Gain", "Restore5K", "Restore5Curvature", "Restore5Expectation", "Exact5Moments", "Restore5Inputs", "OverlapCurvature", "LobeODE", "HazardConvex", "SlopeODE", "SlopeRatio", "ExponentialLaw", "BoundaryLaw", "TailPair", "Restore4Core", "Restore4Taylor", "Restore4Curvature", "ChordMoments", "ChordTilt", "ChordRate", "FamilyConvex", "ChordInverse", "FamilySlope", "FamilyShape", "Restore4Mirror", "MirrorLobe", "MomentWindow", "AppendixUniform", "ScaleEdge", "ExactMeans", "FamilyLaw", "FamilyPower", "ManuscriptLobe", "ChordCurvature", "ChordLens", "ChordLayers", "ChordMinor", "ChordDerivative", "ChordStrict", "S4Ratio", "Restore4Sturm", "S4Products", "Restore4Peak", "ZeroComparison", "ChordSpeed", "ChordOrigin", "Restore4Endpoint", "Restore4Bounds", "ChordEndpoint", "Restore4Support", "ChordFamily", "FamilyZeros", "Restore4Window", "ManuscriptEnvelope", "FullChord", "DiagonalHazard", "DiagonalLayer", "ChordZero", "MainPart", "Restore3Laplace", "Exact3Smooth", "Exact3Layers", "Restore3Strict", "Exact3Tail", "Exact3Split", "Exact3Radius", "Exact3Physical", "Exact3Balance", "ExactDiagonalBlocks", "ExactSign", "ExactPairValue", "ExactPairCutoff", "ArcProjection", "SphereLocal", "TwoChordConclusion", "ThreeArcCritical", "ExactReduction", "ConvolutionDerivative", "MainTheorem", "QuadraticRates", "QuadraticLobe", "QuadraticMain", "RatioStirling", "RatioTelescope", "RatioDifference", "RatioEuler", "LogPolynomial", "RatioIntervals", "LargeEndpoints", "NumericalForm", "LimitExponent", "ThirdNumerics", "FourthNumerics", "FifthNumerics", "SmallEndpoints", "UniformEnvelope", "DiagonalExpansion", "PairExpansion", "RootExpansion", "ThresholdExpansion", "SineComparison", "UniformTail", "Planar", "Introduction", "Sixth", "LowRadii", "LowGrowth", "LowMove", "ExponentialRadii", "ExactHalfLine", "LowConvolution", "LowPoly", "LowExpansion", "IndependentSums", "LowFormulas", "CubicTangent", "CubicTools", "CubicBounds", "LowCompare", "LowBeta", "LowScale", "LowWeight", "LowFinite", "LowJoint", "LowSimplex", "LowJensen", "ExactCubic", "LowCoefficients", "LowTable", "LowTriangle", "LowThree", "LowTetra", "LowTails", "LowTailMono", "ExactDirichlet", "ExactTetra", "LowChecks", "Corollary", "SpaceDirection", "Restore3Endpoints", "Exact3Supplement", "Statements", "IntroConstants", "IntroSharp", "ThreeMinimum", "OverlapSign", "OverlapOrigin", "Restore2Laws", "Restore4Product", "CitedStatements", "PlanarChords", "CitedMixtures", "CitedTransfer", "CitedGaussian", "CitedSlabLimit", "CitedCoordinate", "CitedCube", "CitedConcavity", "Restore4BE", "Original"]
  let entries : List Name := [`Lp.original_complete,
    `Lp.original_main,
    `Lp.original_with_bounds,
    `Lp.Space.fixed_product,
    `Lp.Arc.Fourier.LobeFamily.shape_statement,
    `Lp.Arc.Fourier.iconvex,
    `Lp.Overlap.overlap_curvature,
    `Lp.Arc.Fourier.uniformdiag,
    `Lp.Numerical.lowdiag,
    `Lp.Numerical.limit_exponent]
  let names := env.header.moduleNames
  let mut modules := 0
  let mut decls : Array Name := #[]
  let mut thms : Array Name := #[]
  for md in env.header.moduleData, nm in names do
    if expected.contains nm.toString then
      modules := modules + 1
      for c in md.constNames do
        decls := decls.push c
        if let some (.thmInfo _) := env.checked.get.find? c then
          thms := thms.push c
  unless modules == expected.length do
    throwError "incomplete imports {modules} of {expected.length}"
  let audit := decls.forM Lean.CollectAxioms.collect
  let (_, allState) := (audit.run env).run {}
  for ax in allState.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  logInfo m!"AUDIT modules={modules} declarations={decls.size} theorems={thms.size} axioms={allState.axioms}"
  let targets : List Name := [`Lp.AnalyticInputs.balancing,
    `Lp.AnalyticInputs.comparisonData,
    `Lp.AppendZero.diag_padding,
    `Lp.AppendZero.normalized,
    `Lp.AppendZero.omit_snoc,
    `Lp.AppendZero.pad_unit,
    `Lp.AppendZero.plane_coords,
    `Lp.AppendZero.plane_dim,
    `Lp.Appendix.Bn_uniform,
    `Lp.Appendix.Bn_uniform_eventually,
    `Lp.Appendix.asymptotic_thresholds,
    `Lp.Appendix.beta,
    `Lp.Appendix.crossing_expansion,
    `Lp.Appendix.diagonal_uniform,
    `Lp.Appendix.fourth_gap,
    `Lp.Appendix.leading,
    `Lp.Appendix.leading_eq,
    `Lp.Appendix.leading_pos,
    `Lp.Appendix.lower_error,
    `Lp.Appendix.pair_deriv,
    `Lp.Appendix.pair_remainder,
    `Lp.Appendix.q_expansion,
    `Lp.Appendix.q_limit,
    `Lp.Appendix.q_order,
    `Lp.Appendix.q_remainder,
    `Lp.Appendix.reciprocal_error,
    `Lp.Appendix.theta_differentiable,
    `Lp.Appendix.theta_error,
    `Lp.Appendix.theta_order,
    `Lp.Appendix.threshold_equivalent,
    `Lp.Appendix.threshold_expansion,
    `Lp.Appendix.uniform_bound,
    `Lp.Appendix.upper_error,
    `Lp.Arc.CriticalMinimum,
    `Lp.Arc.Estimates.physical,
    `Lp.Arc.Fourier.BE_proposition_nine,
    `Lp.Arc.Fourier.C,
    `Lp.Arc.Fourier.ClosedLayer.I_deriv,
    `Lp.Arc.Fourier.ClosedLayer.M_inner,
    `Lp.Arc.Fourier.ClosedLayer.M_le,
    `Lp.Arc.Fourier.ClosedLayer.M_right,
    `Lp.Arc.Fourier.ClosedLayer.N_bound,
    `Lp.Arc.Fourier.ClosedLayer.N_deriv,
    `Lp.Arc.Fourier.ClosedLayer.N_differentiation,
    `Lp.Arc.Fourier.ClosedLayer.N_layer,
    `Lp.Arc.Fourier.ClosedLayer.N_norm,
    `Lp.Arc.Fourier.ClosedLayer.N_positive,
    `Lp.Arc.Fourier.ClosedLayer.N_right,
    `Lp.Arc.Fourier.ClosedLayer.N_zero,
    `Lp.Arc.Fourier.ClosedLayer.chart_deriv,
    `Lp.Arc.Fourier.ClosedLayer.chord_deriv,
    `Lp.Arc.Fourier.ClosedLayer.chord_deriv_within,
    `Lp.Arc.Fourier.ClosedLayer.closed_layer,
    `Lp.Arc.Fourier.ClosedLayer.comparison_strict,
    `Lp.Arc.Fourier.ClosedLayer.dCone,
    `Lp.Arc.Fourier.ClosedLayer.dCone_inner,
    `Lp.Arc.Fourier.ClosedLayer.dCone_integrable,
    `Lp.Arc.Fourier.ClosedLayer.dCone_outer,
    `Lp.Arc.Fourier.ClosedLayer.exp_L,
    `Lp.Arc.Fourier.ClosedLayer.inner_rescaled,
    `Lp.Arc.Fourier.ClosedLayer.interchange_derivative,
    `Lp.Arc.Fourier.ClosedLayer.kernelJ_strict,
    `Lp.Arc.Fourier.ClosedLayer.layer_deriv,
    `Lp.Arc.Fourier.ClosedLayer.minor_before_swap,
    `Lp.Arc.Fourier.ClosedLayer.minor_deriv,
    `Lp.Arc.Fourier.ClosedLayer.phi_right,
    `Lp.Arc.Fourier.ClosedLayer.phi_zero,
    `Lp.Arc.Fourier.ClosedLayer.rescale_formula,
    `Lp.Arc.Fourier.ClosedLayer.rescaled_strict_anti,
    `Lp.Arc.Fourier.ClosedLayer.slopeM_bound,
    `Lp.Arc.Fourier.ClosedLayer.supportI_deriv,
    `Lp.Arc.Fourier.ClosedLayer.support_closed,
    `Lp.Arc.Fourier.ClosedLayer.support_deriv_double,
    `Lp.Arc.Fourier.ClosedLayer.support_deriv_right,
    `Lp.Arc.Fourier.ClosedLayer.support_deriv_strict,
    `Lp.Arc.Fourier.ClosedLayer.support_eq,
    `Lp.Arc.Fourier.ClosedLayer.support_exact,
    `Lp.Arc.Fourier.ClosedLayer.support_le,
    `Lp.Arc.Fourier.ClosedLayer.support_rep,
    `Lp.Arc.Fourier.ClosedLayer.support_strict,
    `Lp.Arc.Fourier.ClosedLayer.Λ,
    `Lp.Arc.Fourier.ClosedLayer.ψ_anti,
    `Lp.Arc.Fourier.F,
    `Lp.Arc.Fourier.H_odd_series,
    `Lp.Arc.Fourier.H_through_min,
    `Lp.Arc.Fourier.J,
    `Lp.Arc.Fourier.LobeFamily.D,
    `Lp.Arc.Fourier.LobeFamily.D_alternating,
    `Lp.Arc.Fourier.LobeFamily.D_deriv,
    `Lp.Arc.Fourier.LobeFamily.D_expectation,
    `Lp.Arc.Fourier.LobeFamily.F5,
    `Lp.Arc.Fourier.LobeFamily.F5_first,
    `Lp.Arc.Fourier.LobeFamily.F5_origin,
    `Lp.Arc.Fourier.LobeFamily.F5_second,
    `Lp.Arc.Fourier.LobeFamily.F5_signs,
    `Lp.Arc.Fourier.LobeFamily.F5_zero,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.D_strict,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.F5_log_expectation,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.G_dominated,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.G_second,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.H_strict,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.h_expectation,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.h_expectation_ode,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.h_log,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.h₂_eq,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.h₂_integral,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.h₂_positive,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.logG_first,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.logG_second,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.mass_pos,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.numerator_int,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.on_first_lobe,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.positive_integrand,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.ratioG_deriv,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.scale_loss,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.scaledHazard,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.scaled_origin,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.scaling,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.weightedG,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.weightedG_derivatives,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.weightedG₁,
    `Lp.Arc.Fourier.LobeFamily.FirstContact.weightedG₂,
    `Lp.Arc.Fourier.LobeFamily.H,
    `Lp.Arc.Fourier.LobeFamily.H_deriv,
    `Lp.Arc.Fourier.LobeFamily.H_reflect,
    `Lp.Arc.Fourier.LobeFamily.H_shape,
    `Lp.Arc.Fourier.LobeFamily.H_signs,
    `Lp.Arc.Fourier.LobeFamily.H₀,
    `Lp.Arc.Fourier.LobeFamily.P_product,
    `Lp.Arc.Fourier.LobeFamily.Shape.doubled_bound,
    `Lp.Arc.Fourier.LobeFamily.arc_fourth,
    `Lp.Arc.Fourier.LobeFamily.chi_deriv_D,
    `Lp.Arc.Fourier.LobeFamily.chi_from_H,
    `Lp.Arc.Fourier.LobeFamily.entireH_diff,
    `Lp.Arc.Fourier.LobeFamily.entireH_eq,
    `Lp.Arc.Fourier.LobeFamily.entireH_square,
    `Lp.Arc.Fourier.LobeFamily.eta,
    `Lp.Arc.Fourier.LobeFamily.eta_bounds,
    `Lp.Arc.Fourier.LobeFamily.eta_moments,
    `Lp.Arc.Fourier.LobeFamily.family5_ode,
    `Lp.Arc.Fourier.LobeFamily.first_minimum,
    `Lp.Arc.Fourier.LobeFamily.fourshape,
    `Lp.Arc.Fourier.LobeFamily.hazard_origin,
    `Lp.Arc.Fourier.LobeFamily.infinite_radius,
    `Lp.Arc.Fourier.LobeFamily.jet_deriv,
    `Lp.Arc.Fourier.LobeFamily.jet_iterated,
    `Lp.Arc.Fourier.LobeFamily.jet_strict,
    `Lp.Arc.Fourier.LobeFamily.jet_top_strict,
    `Lp.Arc.Fourier.LobeFamily.law_density,
    `Lp.Arc.Fourier.LobeFamily.law_eta,
    `Lp.Arc.Fourier.LobeFamily.law_mean,
    `Lp.Arc.Fourier.LobeFamily.lobeenvelope,
    `Lp.Arc.Fourier.LobeFamily.manuscriptI_eq,
    `Lp.Arc.Fourier.LobeFamily.manuscript_hazard,
    `Lp.Arc.Fourier.LobeFamily.manuscript_potential,
    `Lp.Arc.Fourier.LobeFamily.mean_origin,
    `Lp.Arc.Fourier.LobeFamily.next_bound,
    `Lp.Arc.Fourier.LobeFamily.origin_moment,
    `Lp.Arc.Fourier.LobeFamily.poly_limit,
    `Lp.Arc.Fourier.LobeFamily.power_lobe,
    `Lp.Arc.Fourier.LobeFamily.probability,
    `Lp.Arc.Fourier.LobeFamily.product_majorant,
    `Lp.Arc.Fourier.LobeFamily.profile_hazard,
    `Lp.Arc.Fourier.LobeFamily.rate_reciprocal,
    `Lp.Arc.Fourier.LobeFamily.shape_statement,
    `Lp.Arc.Fourier.LobeFamily.slope_first,
    `Lp.Arc.Fourier.LobeFamily.slope_hazard,
    `Lp.Arc.Fourier.LobeFamily.slope_zero_exists,
    `Lp.Arc.Fourier.LobeFamily.tail_envelope,
    `Lp.Arc.Fourier.LobeFamily.weighted5,
    `Lp.Arc.Fourier.LobeFamily.weighted5_density,
    `Lp.Arc.Fourier.LobeFamily.weighted5_expectation,
    `Lp.Arc.Fourier.LobeFamily.weighted5_one,
    `Lp.Arc.Fourier.PairWindow,
    `Lp.Arc.Fourier.PairWindow.Q_formula,
    `Lp.Arc.Fourier.PairWindow.ordered,
    `Lp.Arc.Fourier.PairWindow.substitution,
    `Lp.Arc.Fourier.PairWindow.t_density,
    `Lp.Arc.Fourier.PairWindow.t_law,
    `Lp.Arc.Fourier.PairWindow.weight_formula,
    `Lp.Arc.Fourier.Quadratic.A₀,
    `Lp.Arc.Fourier.Quadratic.B,
    `Lp.Arc.Fourier.Quadratic.K_at_zero,
    `Lp.Arc.Fourier.Quadratic.K_diff,
    `Lp.Arc.Fourier.Quadratic.P,
    `Lp.Arc.Fourier.Quadratic.P_deriv,
    `Lp.Arc.Fourier.Quadratic.P_le,
    `Lp.Arc.Fourier.Quadratic.Q,
    `Lp.Arc.Fourier.Quadratic.Q_pos,
    `Lp.Arc.Fourier.Quadratic.Q_strict,
    `Lp.Arc.Fourier.Quadratic.R,
    `Lp.Arc.Fourier.Quadratic.R_pos,
    `Lp.Arc.Fourier.Quadratic.R_strict,
    `Lp.Arc.Fourier.Quadratic.beta_pos,
    `Lp.Arc.Fourier.Quadratic.curvature_exp,
    `Lp.Arc.Fourier.Quadratic.curvature_exp_closed,
    `Lp.Arc.Fourier.Quadratic.curvature_tangent_closed,
    `Lp.Arc.Fourier.Quadratic.factor_ratios,
    `Lp.Arc.Fourier.Quadratic.four_roots,
    `Lp.Arc.Fourier.Quadratic.gradient_monotone,
    `Lp.Arc.Fourier.Quadratic.inverse_lobe_quadratic,
    `Lp.Arc.Fourier.Quadratic.lens_quadratic,
    `Lp.Arc.Fourier.Quadratic.logRatio,
    `Lp.Arc.Fourier.Quadratic.logRatio_convex,
    `Lp.Arc.Fourier.Quadratic.logRatio_right,
    `Lp.Arc.Fourier.Quadratic.poly_strict,
    `Lp.Arc.Fourier.Quadratic.speed_lower,
    `Lp.Arc.Fourier.Quadratic.split_factor,
    `Lp.Arc.Fourier.Quadratic.weighted_exponential,
    `Lp.Arc.Fourier.Root.First.before,
    `Lp.Arc.Fourier.Root.First.lower,
    `Lp.Arc.Fourier.Root.First.minimal,
    `Lp.Arc.Fourier.Root.First.minimum,
    `Lp.Arc.Fourier.Root.First.square,
    `Lp.Arc.Fourier.Root.First.tangent,
    `Lp.Arc.Fourier.Root.exists_first,
    `Lp.Arc.Fourier.Root.sinc_critical_value,
    `Lp.Arc.Fourier.Scale.Equation.differential,
    `Lp.Arc.Fourier.Scale.Equation.parts_identity,
    `Lp.Arc.Fourier.Scale.Equation.parts_value,
    `Lp.Arc.Fourier.Scale.Equation.star_bound,
    `Lp.Arc.Fourier.Scale.Equation.star_bound_closed,
    `Lp.Arc.Fourier.Scale.Equation.star_cont_sq,
    `Lp.Arc.Fourier.Scale.Equation.star_deriv,
    `Lp.Arc.Fourier.Scale.Equation.star_deriv_closed,
    `Lp.Arc.Fourier.Scale.Equation.star_residual,
    `Lp.Arc.Fourier.Scale.Equation.star_second,
    `Lp.Arc.Fourier.Scale.Equation.star_second_closed,
    `Lp.Arc.Fourier.Scale.Equation.tangent_bound,
    `Lp.Arc.Fourier.Scale.Zstar,
    `Lp.Arc.Fourier.Scale.boundary_bigO,
    `Lp.Arc.Fourier.Scale.mix_square_lower,
    `Lp.Arc.Fourier.Scale.omega_log_derivative,
    `Lp.Arc.Fourier.Scale.parts,
    `Lp.Arc.Fourier.Scale.parts_equal,
    `Lp.Arc.Fourier.Scale.scaleGap,
    `Lp.Arc.Fourier.Scale.wLaw,
    `Lp.Arc.Fourier.Scale.wLaw_eq,
    `Lp.Arc.Fourier.Scale.w_first,
    `Lp.Arc.Fourier.Scale.w_mean_compare,
    `Lp.Arc.Fourier.Scale.w_mono,
    `Lp.Arc.Fourier.Scale.w_second,
    `Lp.Arc.Fourier.Scale.w_strict,
    `Lp.Arc.Fourier.Shape.chord,
    `Lp.Arc.Fourier.Sturm.Regular,
    `Lp.Arc.Fourier.Sturm.Regular.equation,
    `Lp.Arc.Fourier.Sturm.Regular.interior,
    `Lp.Arc.Fourier.Sturm.Regular.limit,
    `Lp.Arc.Fourier.Sturm.dz3,
    `Lp.Arc.Fourier.Sturm.dz5,
    `Lp.Arc.Fourier.Sturm.flux3,
    `Lp.Arc.Fourier.Sturm.flux5,
    `Lp.Arc.Fourier.Sturm.homogeneous3,
    `Lp.Arc.Fourier.Sturm.homogeneous5,
    `Lp.Arc.Fourier.Sturm.normalized,
    `Lp.Arc.Fourier.Sturm.normalized_ratio,
    `Lp.Arc.Fourier.Sturm.radialSlope,
    `Lp.Arc.Fourier.Sturm.regular_five,
    `Lp.Arc.Fourier.Sturm.regular_three,
    `Lp.Arc.Fourier.Sturm.small_g,
    `Lp.Arc.Fourier.Sturm.small_sine,
    `Lp.Arc.Fourier.Sturm.z3,
    `Lp.Arc.Fourier.Sturm.z5,
    `Lp.Arc.Fourier.Sturm.z5_at_origin,
    `Lp.Arc.Fourier.Sturm.z5_sinc,
    `Lp.Arc.Fourier.TailFactor.E_decreasing,
    `Lp.Arc.Fourier.TailFactor.F_continuous,
    `Lp.Arc.Fourier.TailFactor.F_formula,
    `Lp.Arc.Fourier.TailFactor.F_half,
    `Lp.Arc.Fourier.TailFactor.F_strict,
    `Lp.Arc.Fourier.TailFactor.F_third,
    `Lp.Arc.Fourier.TailFactor.F_zero,
    `Lp.Arc.Fourier.TailFactor.T,
    `Lp.Arc.Fourier.TailFactor.T_decreasing,
    `Lp.Arc.Fourier.TailFactor.T_eight_ninths,
    `Lp.Arc.Fourier.TailFactor.T_five_sixths,
    `Lp.Arc.Fourier.TailFactor.T_one,
    `Lp.Arc.Fourier.TailFactor.T_repr,
    `Lp.Arc.Fourier.TailFactor.coth_bound,
    `Lp.Arc.Fourier.TailFactor.fourthRoot_convex,
    `Lp.Arc.Fourier.TailFactor.fourthRoot_quarter,
    `Lp.Arc.Fourier.TailFactor.fourthRoot_secant,
    `Lp.Arc.Fourier.TailFactor.log_bound_exact,
    `Lp.Arc.Fourier.TailFactor.manuscriptF,
    `Lp.Arc.Fourier.TailFactor.sinh_exp,
    `Lp.Arc.Fourier.TailFactor.two_geom,
    `Lp.Arc.Fourier.U,
    `Lp.Arc.Fourier.U_normalized,
    `Lp.Arc.Fourier.Window.first_zero_bounds,
    `Lp.Arc.Fourier.Window.gap_bounds,
    `Lp.Arc.Fourier.Window.gap_precise,
    `Lp.Arc.Fourier.Window.paired_window,
    `Lp.Arc.Fourier.Window.r₀_slope,
    `Lp.Arc.Fourier.Window.slope_strict_fraction,
    `Lp.Arc.Fourier.Window.slope_strict_polynomial,
    `Lp.Arc.Fourier.Y,
    `Lp.Arc.Fourier.ZeroBounds.mgf,
    `Lp.Arc.Fourier.ZeroBounds.pair,
    `Lp.Arc.Fourier.angle_interval,
    `Lp.Arc.Fourier.beta_centered,
    `Lp.Arc.Fourier.boundary_of_radius,
    `Lp.Arc.Fourier.bracket_decreasing,
    `Lp.Arc.Fourier.bracket_strict,
    `Lp.Arc.Fourier.centerBound_le,
    `Lp.Arc.Fourier.centered_identity,
    `Lp.Arc.Fourier.centered_second,
    `Lp.Arc.Fourier.chi_beyond,
    `Lp.Arc.Fourier.chi_cap,
    `Lp.Arc.Fourier.chi_lower,
    `Lp.Arc.Fourier.chi_mul_bound,
    `Lp.Arc.Fourier.chi_mul_deriv,
    `Lp.Arc.Fourier.chi_mul_deriv_le,
    `Lp.Arc.Fourier.chi_mul_lipschitz,
    `Lp.Arc.Fourier.chi_oscillation,
    `Lp.Arc.Fourier.chi_sinc,
    `Lp.Arc.Fourier.chordError,
    `Lp.Arc.Fourier.chordError_decreasing,
    `Lp.Arc.Fourier.chordError_step,
    `Lp.Arc.Fourier.comparisonExt_cont,
    `Lp.Arc.Fourier.comparisonExt_deriv,
    `Lp.Arc.Fourier.comparison_lower,
    `Lp.Arc.Fourier.comparison_lower_n,
    `Lp.Arc.Fourier.comparison_quadratic,
    `Lp.Arc.Fourier.comparison_upper,
    `Lp.Arc.Fourier.complexChi_analytic,
    `Lp.Arc.Fourier.complexChi_even,
    `Lp.Arc.Fourier.curvature,
    `Lp.Arc.Fourier.curvature_deriv,
    `Lp.Arc.Fourier.curvature_deriv_closed,
    `Lp.Arc.Fourier.curvature_deriv_full,
    `Lp.Arc.Fourier.curvature_identity,
    `Lp.Arc.Fourier.curvature_identity_closed,
    `Lp.Arc.Fourier.curvature_range_exact,
    `Lp.Arc.Fourier.curve_deriv,
    `Lp.Arc.Fourier.curve_strict,
    `Lp.Arc.Fourier.decay,
    `Lp.Arc.Fourier.density_crossing,
    `Lp.Arc.Fourier.density_tail_order,
    `Lp.Arc.Fourier.diagonalMain,
    `Lp.Arc.Fourier.direction3_uniform,
    `Lp.Arc.Fourier.direction_avg,
    `Lp.Arc.Fourier.ell,
    `Lp.Arc.Fourier.ell_last_strict,
    `Lp.Arc.Fourier.endpoint_bound,
    `Lp.Arc.Fourier.endpoint_nonneg,
    `Lp.Arc.Fourier.energy,
    `Lp.Arc.Fourier.energy_left,
    `Lp.Arc.Fourier.energy_left_strict,
    `Lp.Arc.Fourier.envelope_integral,
    `Lp.Arc.Fourier.envelope_low,
    `Lp.Arc.Fourier.envelope_of_boundary,
    `Lp.Arc.Fourier.even_remainder,
    `Lp.Arc.Fourier.exact_majorant,
    `Lp.Arc.Fourier.exact_shape,
    `Lp.Arc.Fourier.expectation,
    `Lp.Arc.Fourier.expectation_one,
    `Lp.Arc.Fourier.expo_bound,
    `Lp.Arc.Fourier.expo_holder,
    `Lp.Arc.Fourier.exponential_moment,
    `Lp.Arc.Fourier.first_data,
    `Lp.Arc.Fourier.first_lobe_decay,
    `Lp.Arc.Fourier.first_piece_bound,
    `Lp.Arc.Fourier.first_radius_bound,
    `Lp.Arc.Fourier.first_radius_epsilon,
    `Lp.Arc.Fourier.first_radius_gt_one,
    `Lp.Arc.Fourier.first_radius_pi,
    `Lp.Arc.Fourier.first_ratio,
    `Lp.Arc.Fourier.first_zero,
    `Lp.Arc.Fourier.forty_nine_fortieths,
    `Lp.Arc.Fourier.fourzeros,
    `Lp.Arc.Fourier.full_chord,
    `Lp.Arc.Fourier.gammaMean,
    `Lp.Arc.Fourier.gammaMonomial,
    `Lp.Arc.Fourier.gammaMonomial_int,
    `Lp.Arc.Fourier.gammaMonomial_succ,
    `Lp.Arc.Fourier.gammaMonomial_value,
    `Lp.Arc.Fourier.gammaMonomial_zero,
    `Lp.Arc.Fourier.gamma_layer,
    `Lp.Arc.Fourier.gamma_moments,
    `Lp.Arc.Fourier.hazard_deriv,
    `Lp.Arc.Fourier.hazard_first_contact,
    `Lp.Arc.Fourier.hazard_mono,
    `Lp.Arc.Fourier.hazard_power_mean,
    `Lp.Arc.Fourier.hazard_refined,
    `Lp.Arc.Fourier.height_bound,
    `Lp.Arc.Fourier.high_error,
    `Lp.Arc.Fourier.iconvex,
    `Lp.Arc.Fourier.iconvex_interval,
    `Lp.Arc.Fourier.intermediatePower,
    `Lp.Arc.Fourier.interpolate,
    `Lp.Arc.Fourier.interpolate_area,
    `Lp.Arc.Fourier.interpolate_given,
    `Lp.Arc.Fourier.interpolate_section,
    `Lp.Arc.Fourier.invLobe,
    `Lp.Arc.Fourier.invLobe_deriv,
    `Lp.Arc.Fourier.invWeight,
    `Lp.Arc.Fourier.inverse_hazard,
    `Lp.Arc.Fourier.inverse_lobe_cubic,
    `Lp.Arc.Fourier.inversion,
    `Lp.Arc.Fourier.k_range,
    `Lp.Arc.Fourier.lam,
    `Lp.Arc.Fourier.lam_strict,
    `Lp.Arc.Fourier.laplace,
    `Lp.Arc.Fourier.layerDiff_bound,
    `Lp.Arc.Fourier.lensRatio,
    `Lp.Arc.Fourier.lens_cubic,
    `Lp.Arc.Fourier.lens_gamma,
    `Lp.Arc.Fourier.logPhi_bound,
    `Lp.Arc.Fourier.logPhi_deriv,
    `Lp.Arc.Fourier.logPhi_square,
    `Lp.Arc.Fourier.log_tilt_concave,
    `Lp.Arc.Fourier.main_error,
    `Lp.Arc.Fourier.main_identity,
    `Lp.Arc.Fourier.main_quadratic,
    `Lp.Arc.Fourier.mainpart,
    `Lp.Arc.Fourier.mainpart_lower,
    `Lp.Arc.Fourier.major_left,
    `Lp.Arc.Fourier.major_right,
    `Lp.Arc.Fourier.manuscriptPhi,
    `Lp.Arc.Fourier.manuscriptPhi_deriv,
    `Lp.Arc.Fourier.manuscriptPsi_anti,
    `Lp.Arc.Fourier.manuscriptPsi_eq,
    `Lp.Arc.Fourier.manuscriptPsi_pos,
    `Lp.Arc.Fourier.manuscript_chord,
    `Lp.Arc.Fourier.manuscript_estimates,
    `Lp.Arc.Fourier.manuscript_mgf,
    `Lp.Arc.Fourier.mgfBound,
    `Lp.Arc.Fourier.mgf_of_window,
    `Lp.Arc.Fourier.mix_fourth,
    `Lp.Arc.Fourier.mix_order,
    `Lp.Arc.Fourier.mix_ratio,
    `Lp.Arc.Fourier.mixed_chi,
    `Lp.Arc.Fourier.momentRatio_mono,
    `Lp.Arc.Fourier.omegaS,
    `Lp.Arc.Fourier.one_uncancelled,
    `Lp.Arc.Fourier.paired_cosh_average,
    `Lp.Arc.Fourier.paired_sinh_bound,
    `Lp.Arc.Fourier.pairing_conditions,
    `Lp.Arc.Fourier.pointwise_major,
    `Lp.Arc.Fourier.potential_convex,
    `Lp.Arc.Fourier.potential_repr,
    `Lp.Arc.Fourier.power_quadratic,
    `Lp.Arc.Fourier.power_to_three,
    `Lp.Arc.Fourier.precise_pair,
    `Lp.Arc.Fourier.prefactor_decreasing,
    `Lp.Arc.Fourier.prefactor_sq,
    `Lp.Arc.Fourier.prefactor_strict,
    `Lp.Arc.Fourier.profileSlope_pos,
    `Lp.Arc.Fourier.profileSlope_zero,
    `Lp.Arc.Fourier.profile_decreases_to_D,
    `Lp.Arc.Fourier.profile_power_lower,
    `Lp.Arc.Fourier.profile_radius_identity,
    `Lp.Arc.Fourier.profile_reflect,
    `Lp.Arc.Fourier.psiLobe_anti,
    `Lp.Arc.Fourier.radialSinc_spatial,
    `Lp.Arc.Fourier.radial_beta_sinc,
    `Lp.Arc.Fourier.radial_characteristic,
    `Lp.Arc.Fourier.radial_density,
    `Lp.Arc.Fourier.radial_projection_sinc,
    `Lp.Arc.Fourier.radius_beyond,
    `Lp.Arc.Fourier.radius_chain,
    `Lp.Arc.Fourier.radius_width,
    `Lp.Arc.Fourier.ratio,
    `Lp.Arc.Fourier.reverse_chebyshev_integral,
    `Lp.Arc.Fourier.right_expectation,
    `Lp.Arc.Fourier.scaledInv,
    `Lp.Arc.Fourier.scaledInv_lt,
    `Lp.Arc.Fourier.scaled_density,
    `Lp.Arc.Fourier.second_ratio,
    `Lp.Arc.Fourier.section_interior,
    `Lp.Arc.Fourier.sinc_beta_expectation,
    `Lp.Arc.Fourier.sinc₀_lower,
    `Lp.Arc.Fourier.slopeRate_mono,
    `Lp.Arc.Fourier.slopeRate_strict_first,
    `Lp.Arc.Fourier.slope_first_bound,
    `Lp.Arc.Fourier.slope_positive_inverse,
    `Lp.Arc.Fourier.slope_root_bound,
    `Lp.Arc.Fourier.speed_deriv,
    `Lp.Arc.Fourier.split,
    `Lp.Arc.Fourier.standard_zero_C,
    `Lp.Arc.Fourier.standard_zero_bound,
    `Lp.Arc.Fourier.standardized_radius,
    `Lp.Arc.Fourier.tailData,
    `Lp.Arc.Fourier.tailFreq,
    `Lp.Arc.Fourier.tailGap,
    `Lp.Arc.Fourier.tailQ,
    `Lp.Arc.Fourier.tailWeight,
    `Lp.Arc.Fourier.tail_after_first_piece,
    `Lp.Arc.Fourier.tail_at_cut,
    `Lp.Arc.Fourier.tail_integral_bound,
    `Lp.Arc.Fourier.tail_one,
    `Lp.Arc.Fourier.tail_prefactor,
    `Lp.Arc.Fourier.tail_ratio_integral,
    `Lp.Arc.Fourier.tail_small,
    `Lp.Arc.Fourier.tailsmall,
    `Lp.Arc.Fourier.tailuniform,
    `Lp.Arc.Fourier.theta_moment,
    `Lp.Arc.Fourier.theta_range,
    `Lp.Arc.Fourier.tilt_nonneg,
    `Lp.Arc.Fourier.tiltedSinc_radius,
    `Lp.Arc.Fourier.uniform_of_tail,
    `Lp.Arc.Fourier.uniformdiag,
    `Lp.Arc.Fourier.weight_inv,
    `Lp.Arc.Fourier.weight_inv_quotient,
    `Lp.Arc.Fourier.weight_normalized,
    `Lp.Arc.Fourier.weight_unique,
    `Lp.Arc.Fourier.widthD,
    `Lp.Arc.Fourier.widthD_deriv,
    `Lp.Arc.IntegralData,
    `Lp.Arc.OverlapData.critical,
    `Lp.Arc.OverlapData.ratio,
    `Lp.Arc.SignBand,
    `Lp.Arc.arc_continuous,
    `Lp.Arc.arc_coordinates,
    `Lp.Arc.arc_split,
    `Lp.Arc.area_minimum,
    `Lp.Arc.budget,
    `Lp.Arc.cont_by_density,
    `Lp.Arc.coord,
    `Lp.Arc.coord_strictAnti,
    `Lp.Arc.criticalMinimum,
    `Lp.Arc.critical_from_sign,
    `Lp.Arc.critical_iff_sqrt,
    `Lp.Arc.critical_of_interval,
    `Lp.Arc.critical_of_positive_interval,
    `Lp.Arc.critical_with_open_interval,
    `Lp.Arc.density,
    `Lp.Arc.diagonal_stationary,
    `Lp.Arc.differentiate_weighted,
    `Lp.Arc.dim_three_strict,
    `Lp.Arc.endpoint_after_minima,
    `Lp.Arc.endpoint_max,
    `Lp.Arc.fourth,
    `Lp.Arc.fourth_convex,
    `Lp.Arc.fourth_interpolates,
    `Lp.Arc.fourth_open,
    `Lp.Arc.fourth_residual,
    `Lp.Arc.fourth_sign,
    `Lp.Arc.fourth_strictAnti,
    `Lp.Arc.great_circle,
    `Lp.Arc.great_circle_iff,
    `Lp.Arc.high_dim,
    `Lp.Arc.kernel,
    `Lp.Arc.left_interval,
    `Lp.Arc.moment,
    `Lp.Arc.no_min,
    `Lp.Arc.normalized_minimum,
    `Lp.Arc.onset_lt_half,
    `Lp.Arc.original_positive,
    `Lp.Arc.positive_interval,
    `Lp.Arc.positive_interval_exact,
    `Lp.Arc.positive_nonempty_bounded,
    `Lp.Arc.positive_ordConnected,
    `Lp.Arc.positive_squared_diff,
    `Lp.Arc.positive_witness,
    `Lp.Arc.right_interval,
    `Lp.Arc.sign_interval,
    `Lp.Arc.squares_diff,
    `Lp.Arc.stationary,
    `Lp.Arc.strict_minimum_of_second,
    `Lp.Arc.tail_chord,
    `Lp.Arc.tail_chord_iff,
    `Lp.Arc.three_critical,
    `Lp.Arc.three_excludes_endpoint_max,
    `Lp.Arc.three_interior_original,
    `Lp.Arc.three_signcondition,
    `Lp.Arc.transfer_zero,
    `Lp.Arc.two_chords,
    `Lp.Arc.uniform_z_derivative,
    `Lp.Arc.velocity_sum,
    `Lp.Arc.weight,
    `Lp.Arc.weight_spec,
    `Lp.Arc.weighted,
    `Lp.Arc.zero_moment,
    `Lp.Bounds.B,
    `Lp.Bounds.B_strict,
    `Lp.Bounds.S,
    `Lp.Bounds.UniqueMaximum,
    `Lp.Bounds.UniqueMaximum.bound,
    `Lp.Bounds.at_most_one,
    `Lp.Bounds.compare_threshold,
    `Lp.Bounds.cutoff_by_series,
    `Lp.Bounds.derivative_margin,
    `Lp.Bounds.euler_bound_exact,
    `Lp.Bounds.euler_term_lambda,
    `Lp.Bounds.improve_origin,
    `Lp.Bounds.improve_origin_interval,
    `Lp.Bounds.lambdaTerm,
    `Lp.Bounds.lambdaTerm_strict,
    `Lp.Bounds.lambda_by_series,
    `Lp.Bounds.lambda_margin,
    `Lp.Bounds.log_rate_cutoff,
    `Lp.Bounds.log_two_lower,
    `Lp.Bounds.log_two_odd,
    `Lp.Bounds.low_intervals,
    `Lp.Bounds.low_values,
    `Lp.Bounds.neg_log_bound,
    `Lp.Bounds.pair_deriv_negative,
    `Lp.Bounds.seriesBound,
    `Lp.Bounds.series_constants,
    `Lp.Bounds.series_sum,
    `Lp.Bounds.sharp_constants,
    `Lp.Bounds.strictAnti_log_rate,
    `Lp.Bounds.summand,
    `Lp.Bounds.telescope_one,
    `Lp.Bounds.telescope_tail,
    `Lp.C_origin,
    `Lp.Cited.BallCubeMaximal,
    `Lp.Cited.BrazitikosEskenazisConcavity,
    `Lp.Cited.CaetanoBarthe,
    `Lp.Cited.Fractional.H,
    `Lp.Cited.Fractional.H_deriv,
    `Lp.Cited.Fractional.P,
    `Lp.Cited.Fractional.P_bound,
    `Lp.Cited.Fractional.P_deriv,
    `Lp.Cited.Fractional.P_limit,
    `Lp.Cited.Fractional.P_mix,
    `Lp.Cited.Fractional.P_zero,
    `Lp.Cited.Fractional.h,
    `Lp.Cited.Fractional.h_lim,
    `Lp.Cited.Fractional.h_pos,
    `Lp.Cited.Fractional.kernel,
    `Lp.Cited.Fractional.offset,
    `Lp.Cited.Fractional.outer_mix,
    `Lp.Cited.Fractional.quotient,
    `Lp.Cited.MeyerPajor,
    `Lp.Cited.Mix,
    `Lp.Cited.Mix.const,
    `Lp.Cited.Mix.exp_of,
    `Lp.Cited.Mix.mul,
    `Lp.Cited.Mix.mul_base,
    `Lp.Cited.Mix.pow,
    `Lp.Cited.Mix.regular,
    `Lp.Cited.MomentBlocks.approx,
    `Lp.Cited.MomentBlocks.approx_convex,
    `Lp.Cited.MomentBlocks.approx_eq,
    `Lp.Cited.MomentBlocks.approx_limit,
    `Lp.Cited.MomentBlocks.block,
    `Lp.Cited.MomentBlocks.block_convex,
    `Lp.Cited.MomentBlocks.block_deriv,
    `Lp.Cited.MomentBlocks.block_second,
    `Lp.Cited.MomentBlocks.curvature,
    `Lp.Cited.MomentBlocks.grouped,
    `Lp.Cited.MomentBlocks.grouped_convex,
    `Lp.Cited.MomentBlocks.grouped_step,
    `Lp.Cited.MomentBlocks.index,
    `Lp.Cited.MomentBlocks.ratio_convex,
    `Lp.Cited.MomentBlocks.ratio_pos,
    `Lp.Cited.MomentBlocks.segment,
    `Lp.Cited.MomentBlocks.segment_step,
    `Lp.Cited.MomentBlocks.slope,
    `Lp.Cited.MomentBlocks.tangent,
    `Lp.Cited.MomentBlocks.term,
    `Lp.Cited.MomentBlocks.term_eq,
    `Lp.Cited.MomentBlocks.term_limit,
    `Lp.Cited.Slab.Bound,
    `Lp.Cited.Slab.Good,
    `Lp.Cited.Slab.adjust,
    `Lp.Cited.Slab.gaussian_mass,
    `Lp.Cited.Slab.gi,
    `Lp.Cited.Slab.good_limit,
    `Lp.Cited.Slab.integrable,
    `Lp.Cited.Slab.mass,
    `Lp.Cited.Slab.mass_lim,
    `Lp.Cited.Slab.products,
    `Lp.Cited.Slab.section_limit,
    `Lp.Cited.Slab.slabKernel,
    `Lp.Cited.Slab.slabScaled,
    `Lp.Cited.Slab.slab_at_zero,
    `Lp.Cited.Slab.slab_bound,
    `Lp.Cited.Slab.slab_change,
    `Lp.Cited.Slab.slab_cont,
    `Lp.Cited.Slab.slab_fixed,
    `Lp.Cited.Slab.slab_kernel_int,
    `Lp.Cited.Slab.slab_norm_le,
    `Lp.Cited.Slab.slab_radial,
    `Lp.Cited.Slab.weight,
    `Lp.Cited.Slab.weight_bound,
    `Lp.Cited.ball_cube_maximal,
    `Lp.Cited.brazitikos_eskenazis_concavity,
    `Lp.Cited.caetano_barthe,
    `Lp.Cited.coordinate_comparison,
    `Lp.Cited.coordinate_maximal,
    `Lp.Cited.coordinate_plane_iff,
    `Lp.Cited.coordinate_slab,
    `Lp.Cited.euclidean_section_volume_eq,
    `Lp.Cited.euclidean_sections_congruent,
    `Lp.Cited.gauss_compare,
    `Lp.Cited.meyer_pajor,
    `Lp.Cited.theta_decreasing,
    `Lp.CrossingHyp.lt_one,
    `Lp.Curv.wt_int,
    `Lp.Density.W_convolution_deriv,
    `Lp.Density.W_normalized_deriv,
    `Lp.Density.W_sum_deriv,
    `Lp.Density.W_test_deriv,
    `Lp.Density.Z_section,
    `Lp.Density.Z_volume,
    `Lp.Density.convD,
    `Lp.Density.convD_cont,
    `Lp.Density.convD_shift,
    `Lp.Density.diag_inner,
    `Lp.Density.diag_plane,
    `Lp.Density.diag_prefix_plane,
    `Lp.Density.diag_unit,
    `Lp.Density.dotG_test,
    `Lp.Density.local_bounds,
    `Lp.Density.local_conv_bound,
    `Lp.Density.prof_cont,
    `Lp.Density.profile_hasDerivAt,
    `Lp.Density.profile_succ,
    `Lp.Density.profile_zero,
    `Lp.Density.test_positive,
    `Lp.Diagonal.MomentData.positive,
    `Lp.Diagonal.chord,
    `Lp.Diagonal.convex_sign,
    `Lp.Diagonal.dg_formula,
    `Lp.Diagonal.dg_zero_moment,
    `Lp.Diagonal.local_gaussian,
    `Lp.Diagonal.log_density_identity,
    `Lp.Diagonal.score_convex,
    `Lp.Diagonal.score_zeros,
    `Lp.Diagonal.standard_eq,
    `Lp.Eligible.split,
    `Lp.FourierTail.W_convolution,
    `Lp.FourierTail.chi_L1,
    `Lp.FourierTail.chi_expectation,
    `Lp.FourierTail.chi_second_bound,
    `Lp.FourierTail.chi_second_formula,
    `Lp.FourierTail.convolution_inversion,
    `Lp.FourierTail.density_scaled,
    `Lp.FourierTail.dg2,
    `Lp.FourierTail.diagonal_inversion,
    `Lp.FourierTail.diagonal_marginal,
    `Lp.FourierTail.int_g2,
    `Lp.FourierTail.inversion_unit,
    `Lp.FourierTail.marginal_scaled,
    `Lp.FourierTail.normalized_by_density,
    `Lp.FourierTail.origin_density,
    `Lp.FourierTail.productChi_L1,
    `Lp.FourierTail.real_inversion_all,
    `Lp.FourierTail.second_derivative_integrable,
    `Lp.FourierTail.standard_density,
    `Lp.FourierTail.standard_law,
    `Lp.FourierTail.standard_moment,
    `Lp.FourierTail.standard_scale,
    `Lp.FourierTail.variance_formula,
    `Lp.Introduction.A_C1_squared,
    `Lp.Introduction.arc_bound_area,
    `Lp.Introduction.arc_bound_from,
    `Lp.Introduction.arc_local_area,
    `Lp.Introduction.comparison_except_one,
    `Lp.Introduction.comparison_except_one_of,
    `Lp.Introduction.consequences_of,
    `Lp.Introduction.diagonal_asymptotic,
    `Lp.Introduction.diagonal_limit,
    `Lp.Introduction.diagonal_threshold,
    `Lp.Introduction.dimension_free,
    `Lp.Introduction.dimension_free_le,
    `Lp.Introduction.eventual_strict_improvement,
    `Lp.Introduction.eventual_unique,
    `Lp.Introduction.finite_attained_limit,
    `Lp.Introduction.finite_maximum,
    `Lp.Introduction.konig,
    `Lp.Introduction.maximalVolume,
    `Lp.Introduction.normalized_pair_value,
    `Lp.Introduction.padding_exists,
    `Lp.Introduction.pair_all_iff,
    `Lp.Introduction.planar_formula,
    `Lp.Introduction.sharp,
    `Lp.Introduction.undecided,
    `Lp.Introduction.universal_pair_threshold,
    `Lp.Layers.LocalArea.A_joint,
    `Lp.Layers.LocalArea.DF_bound,
    `Lp.Layers.LocalArea.DF_spec,
    `Lp.Layers.LocalArea.J_C1,
    `Lp.Layers.LocalArea.J_deriv,
    `Lp.Layers.LocalArea.J_joint,
    `Lp.Layers.LocalArea.coords_C1,
    `Lp.Layers.LocalArea.gaussian_control,
    `Lp.Layers.LocalArea.has_pivot,
    `Lp.Layers.LocalArea.scale_bound,
    `Lp.Layers.LocalArea.section_C1,
    `Lp.Layers.LocalArea.sphere_continuous,
    `Lp.Layers.LocalArea.weighted_int,
    `Lp.Layers.axis_density,
    `Lp.Layers.axis_volume,
    `Lp.Layers.c,
    `Lp.Layers.c_pos,
    `Lp.Layers.chart_integral,
    `Lp.Layers.d,
    `Lp.Layers.density_continuous,
    `Lp.Layers.density_identity,
    `Lp.Layers.density_positive,
    `Lp.Layers.density_scale,
    `Lp.Layers.dot_meas,
    `Lp.Layers.event_density,
    `Lp.Layers.f,
    `Lp.Layers.f_deriv,
    `Lp.Layers.f_even,
    `Lp.Layers.f_pos,
    `Lp.Layers.firstAxis,
    `Lp.Layers.inserted_smooth,
    `Lp.Layers.offset_remainder,
    `Lp.Layers.pair_kernel,
    `Lp.Layers.plus_abs,
    `Lp.Layers.prelim_density,
    `Lp.Layers.prepared_radial,
    `Lp.Layers.prepared_ramp,
    `Lp.Layers.remainder,
    `Lp.Layers.remainder_cons_density,
    `Lp.Layers.remainder_prob,
    `Lp.Layers.section_density,
    `Lp.Layers.shift_event,
    `Lp.Layers.tensor,
    `Lp.Layers.tensor_meas,
    `Lp.Layers.tensor_pos,
    `Lp.Layers.triple_kernel,
    `Lp.Low.AllDim.Conv,
    `Lp.Low.AllDim.D_normalized,
    `Lp.Low.AllDim.F_binomial,
    `Lp.Low.AllDim.F_step,
    `Lp.Low.AllDim.L_integral,
    `Lp.Low.AllDim.L_jensen,
    `Lp.Low.AllDim.L_one_exact,
    `Lp.Low.AllDim.L_ratio,
    `Lp.Low.AllDim.U,
    `Lp.Low.AllDim.U_eq,
    `Lp.Low.AllDim.U_measurable,
    `Lp.Low.AllDim.U_power,
    `Lp.Low.AllDim.U_raw_moment,
    `Lp.Low.AllDim.U_reflected_integral,
    `Lp.Low.AllDim.U_reflection,
    `Lp.Low.AllDim.U_reversed,
    `Lp.Low.AllDim.binomial_expectation,
    `Lp.Low.AllDim.box_ray_expansion,
    `Lp.Low.AllDim.box_step,
    `Lp.Low.AllDim.collapse,
    `Lp.Low.AllDim.conv_cut,
    `Lp.Low.AllDim.finite_jensen,
    `Lp.Low.AllDim.finite_simplex,
    `Lp.Low.AllDim.first_box,
    `Lp.Low.AllDim.jensen_shifted,
    `Lp.Low.AllDim.joint_integrable,
    `Lp.Low.AllDim.joint_slice,
    `Lp.Low.AllDim.middle,
    `Lp.Low.AllDim.nested_simplex,
    `Lp.Low.AllDim.normalized_cut,
    `Lp.Low.AllDim.normalized_ratio,
    `Lp.Low.AllDim.original_ratio,
    `Lp.Low.AllDim.pair_reflected,
    `Lp.Low.AllDim.power_growth,
    `Lp.Low.AllDim.pref_product,
    `Lp.Low.AllDim.radius_ratio,
    `Lp.Low.AllDim.ratio_det,
    `Lp.Low.AllDim.ratio_differential,
    `Lp.Low.AllDim.ratio_image,
    `Lp.Low.AllDim.ratio_injective,
    `Lp.Low.AllDim.ratio_substitution,
    `Lp.Low.AllDim.ratios_after_time,
    `Lp.Low.AllDim.raw_formula,
    `Lp.Low.AllDim.raw_ray,
    `Lp.Low.AllDim.ray_box,
    `Lp.Low.AllDim.ray_convolution,
    `Lp.Low.AllDim.reversal,
    `Lp.Low.AllDim.reversal_preserves,
    `Lp.Low.AllDim.sample_density,
    `Lp.Low.AllDim.sample_formula,
    `Lp.Low.AllDim.sample_integral,
    `Lp.Low.AllDim.sample_signed,
    `Lp.Low.AllDim.samples,
    `Lp.Low.AllDim.scaledSum,
    `Lp.Low.AllDim.scaledSum_raw,
    `Lp.Low.AllDim.signedSum,
    `Lp.Low.AllDim.signedSum_step,
    `Lp.Low.AllDim.signed_even,
    `Lp.Low.AllDim.signed_expansion,
    `Lp.Low.AllDim.signed_flip,
    `Lp.Low.AllDim.signed_odd,
    `Lp.Low.AllDim.simplex_open,
    `Lp.Low.AllDim.time_moment,
    `Lp.Low.AllDim.translated_closed,
    `Lp.Low.Cubic.L2_triangle,
    `Lp.Low.Cubic.L3_ge_L2,
    `Lp.Low.Cubic.cubic_upper,
    `Lp.Low.Cubic.delta,
    `Lp.Low.Cubic.l2_pair,
    `Lp.Low.Cubic.l2_tail,
    `Lp.Low.Cubic.lower_eval,
    `Lp.Low.Cubic.norm_power,
    `Lp.Low.Cubic.pairs,
    `Lp.Low.Cubic.rms_lower,
    `Lp.Low.Cubic.root_bounds,
    `Lp.Low.Cubic.root_lower,
    `Lp.Low.Cubic.signed_cs,
    `Lp.Low.Cubic.signed_pair,
    `Lp.Low.Cubic.symmetric_shift,
    `Lp.Low.Cubic.truncated_shift,
    `Lp.Low.Cubic.upper_eval,
    `Lp.Low.D,
    `Lp.Low.DY_bounds,
    `Lp.Low.DY_first,
    `Lp.Low.DY_formula,
    `Lp.Low.DY_second,
    `Lp.Low.D_lower_near,
    `Lp.Low.D_raw,
    `Lp.Low.Dmass,
    `Lp.Low.Dmean,
    `Lp.Low.Dmoments,
    `Lp.Low.Dweight,
    `Lp.Low.F3,
    `Lp.Low.F4,
    `Lp.Low.F5,
    `Lp.Low.F_left4,
    `Lp.Low.F_left5,
    `Lp.Low.F_right4,
    `Lp.Low.F_right5,
    `Lp.Low.L,
    `Lp.Low.L3_mono,
    `Lp.Low.L4_dirichlet,
    `Lp.Low.L5_dirichlet,
    `Lp.Low.L_expectation,
    `Lp.Low.L_nonneg,
    `Lp.Low.L_order,
    `Lp.Low.R,
    `Lp.Low.R_centered,
    `Lp.Low.R_moment,
    `Lp.Low.R_poly,
    `Lp.Low.R_power_int,
    `Lp.Low.Sample.L_zero,
    `Lp.Low.Sample.U_abs_moment,
    `Lp.Low.Sample.U_complement,
    `Lp.Low.Sample.U_middle,
    `Lp.Low.Sample.U_middle_four,
    `Lp.Low.Sample.U_paired,
    `Lp.Low.Sample.U_poly,
    `Lp.Low.Sample.V3_expectation,
    `Lp.Low.Sample.Y,
    `Lp.Low.Sample.Y_centered,
    `Lp.Low.Sample.Y_moment,
    `Lp.Low.Sample.coordinate_moment,
    `Lp.Low.Sample.moment2,
    `Lp.Low.Sample.moment3,
    `Lp.Low.Sample.moment4,
    `Lp.Low.Sample.sample_mean,
    `Lp.Low.U_step,
    `Lp.Low.V3_eq,
    `Lp.Low.Y,
    `Lp.Low.box_mixture,
    `Lp.Low.centered_all,
    `Lp.Low.centered_linear,
    `Lp.Low.centered_n,
    `Lp.Low.centered_poly_law,
    `Lp.Low.compare_integrals,
    `Lp.Low.conditional,
    `Lp.Low.conditional_mono,
    `Lp.Low.correction_interval,
    `Lp.Low.corrections_lower,
    `Lp.Low.corrections_upper,
    `Lp.Low.cut,
    `Lp.Low.d,
    `Lp.Low.d_moment,
    `Lp.Low.dpow_bounds,
    `Lp.Low.exp_comp,
    `Lp.Low.exp_integral,
    `Lp.Low.exp_power_map,
    `Lp.Low.exponential,
    `Lp.Low.exponential_pos,
    `Lp.Low.exponential_prob,
    `Lp.Low.exponential_radii,
    `Lp.Low.left,
    `Lp.Low.likelihood_order,
    `Lp.Low.low_table,
    `Lp.Low.low_tests,
    `Lp.Low.lower_D,
    `Lp.Low.m,
    `Lp.Low.m_numerical,
    `Lp.Low.mean,
    `Lp.Low.moment,
    `Lp.Low.mon_val,
    `Lp.Low.move,
    `Lp.Low.move_centered,
    `Lp.Low.negative_cut_int,
    `Lp.Low.pair_eq,
    `Lp.Low.pair_interval,
    `Lp.Low.pair_jensen,
    `Lp.Low.paired_term,
    `Lp.Low.payoff,
    `Lp.Low.payoff_norm,
    `Lp.Low.prob,
    `Lp.Low.product_simplex,
    `Lp.Low.quartic_law,
    `Lp.Low.radii,
    `Lp.Low.radii_eq,
    `Lp.Low.radius_probability,
    `Lp.Low.radius_tail,
    `Lp.Low.ratio_deriv,
    `Lp.Low.ratio_jacobian,
    `Lp.Low.ratio_sub,
    `Lp.Low.raw,
    `Lp.Low.raw_diag,
    `Lp.Low.residual_exponential,
    `Lp.Low.right,
    `Lp.Low.scaled_density,
    `Lp.Low.signed,
    `Lp.Low.signed_mono,
    `Lp.Low.signed_nonneg,
    `Lp.Low.simplexThree_formula,
    `Lp.Low.simplexThree_le,
    `Lp.Low.simplex_dirichlet,
    `Lp.Low.table3,
    `Lp.Low.table4,
    `Lp.Low.table5,
    `Lp.Low.table6,
    `Lp.Low.table7,
    `Lp.Low.table8,
    `Lp.Low.tail_ratio,
    `Lp.Low.tetra_bound,
    `Lp.Low.tetra_factorial,
    `Lp.Low.tetra_factorial_lt,
    `Lp.Low.tetra_moment,
    `Lp.Low.tilt,
    `Lp.Low.tilt_ratio,
    `Lp.Low.tilt_ratio_mono,
    `Lp.Low.tilt_ratio_strict,
    `Lp.Low.tmon_val,
    `Lp.Low.upper_D,
    `Lp.Low.v,
    `Lp.Low.weighted_int,
    `Lp.Low.weighted_mean,
    `Lp.Maximizes,
    `Lp.Mixing.abs_power_gamma,
    `Lp.Mixing.abs_power_gamma_pos,
    `Lp.Mixing.betaAvg,
    `Lp.Mixing.betaAvg_one,
    `Lp.Mixing.betaWeight,
    `Lp.Mixing.beta_gamma,
    `Lp.Mixing.beta_gamma_avg,
    `Lp.Mixing.density_moment,
    `Lp.Mixing.gammaAvg,
    `Lp.Mixing.gammaWeight,
    `Lp.Mixing.gamma_int,
    `Lp.Mixing.joint_beta_gamma,
    `Lp.Mixing.joint_beta_gamma_integrable,
    `Lp.Mixing.radial_beta,
    `Lp.Mixing.raw_moment,
    `Lp.Mixing.rescale,
    `Lp.Moments.C_eq,
    `Lp.Moments.C_strict,
    `Lp.Moments.Euler.first,
    `Lp.Moments.Euler.first_product,
    `Lp.Moments.Euler.gamma_limit,
    `Lp.Moments.Euler.gamma_limit_open,
    `Lp.Moments.Euler.logPiece,
    `Lp.Moments.Euler.log_derivative,
    `Lp.Moments.Euler.log_limit,
    `Lp.Moments.Euler.partialLog,
    `Lp.Moments.Euler.piece,
    `Lp.Moments.Euler.piece_diff,
    `Lp.Moments.Euler.piece_pos,
    `Lp.Moments.Euler.piece_pos_open,
    `Lp.Moments.Euler.ratio_strict,
    `Lp.Moments.Euler.second,
    `Lp.Moments.Euler.second_product,
    `Lp.Moments.Euler.second_strict,
    `Lp.Moments.Euler.seq,
    `Lp.Moments.Euler.series_closed,
    `Lp.Moments.Euler.series_summable,
    `Lp.Moments.Euler.theta_product,
    `Lp.Moments.Euler.uniform_open,
    `Lp.Moments.Euler.uniform_term,
    `Lp.Moments.endpoints,
    `Lp.Moments.log_cont,
    `Lp.Moments.log_rate_strict,
    `Lp.Moments.log_strict,
    `Lp.Moments.rate_strict,
    `Lp.Moments.theta_strict,
    `Lp.Numerical.A,
    `Lp.Numerical.A_bounds,
    `Lp.Numerical.A_diff,
    `Lp.Numerical.Bn,
    `Lp.Numerical.Bn_at_crossing,
    `Lp.Numerical.Bn_sign,
    `Lp.Numerical.BoundsConclusion,
    `Lp.Numerical.Bp,
    `Lp.Numerical.C_p10,
    `Lp.Numerical.C_sq,
    `Lp.Numerical.D_diff,
    `Lp.Numerical.D_step,
    `Lp.Numerical.E,
    `Lp.Numerical.E_diff,
    `Lp.Numerical.H_slope,
    `Lp.Numerical.L,
    `Lp.Numerical.P,
    `Lp.Numerical.R,
    `Lp.Numerical.R_diff,
    `Lp.Numerical.R_eq,
    `Lp.Numerical.R_logGamma_second,
    `Lp.Numerical.R_second_step,
    `Lp.Numerical.S_diff,
    `Lp.Numerical.T,
    `Lp.Numerical.T_U,
    `Lp.Numerical.W_at0,
    `Lp.Numerical.W_at1,
    `Lp.Numerical.W_at2,
    `Lp.Numerical.W_interval,
    `Lp.Numerical.W_sq,
    `Lp.Numerical.actual_crossings,
    `Lp.Numerical.allowance,
    `Lp.Numerical.appendix,
    `Lp.Numerical.artanh,
    `Lp.Numerical.artanh_log,
    `Lp.Numerical.artanh_one_third,
    `Lp.Numerical.at0_0,
    `Lp.Numerical.at0_3,
    `Lp.Numerical.at1_0,
    `Lp.Numerical.at1_3,
    `Lp.Numerical.check_m,
    `Lp.Numerical.check_power,
    `Lp.Numerical.cor_bounds,
    `Lp.Numerical.delta,
    `Lp.Numerical.delta_bounds_convex,
    `Lp.Numerical.delta_nonneg,
    `Lp.Numerical.delta_pos_of_convex,
    `Lp.Numerical.delta_square,
    `Lp.Numerical.delta_upper,
    `Lp.Numerical.derivative_bound,
    `Lp.Numerical.diagonalArea_eq,
    `Lp.Numerical.endpoints3,
    `Lp.Numerical.endpoints4,
    `Lp.Numerical.endpoints5,
    `Lp.Numerical.error,
    `Lp.Numerical.error_bounds_full,
    `Lp.Numerical.eulerLog_limit,
    `Lp.Numerical.euler_psi,
    `Lp.Numerical.euler_second,
    `Lp.Numerical.expFive,
    `Lp.Numerical.expHi,
    `Lp.Numerical.expLo,
    `Lp.Numerical.exp_at,
    `Lp.Numerical.exp_fifth,
    `Lp.Numerical.factors,
    `Lp.Numerical.gapD_pair,
    `Lp.Numerical.highTerm,
    `Lp.Numerical.high_at_crossing,
    `Lp.Numerical.limit_exponent,
    `Lp.Numerical.limit_interval,
    `Lp.Numerical.locate_dimension,
    `Lp.Numerical.locate_dimension_four,
    `Lp.Numerical.log_bounds,
    `Lp.Numerical.log_m_bounds,
    `Lp.Numerical.lowTerm,
    `Lp.Numerical.lowdiag,
    `Lp.Numerical.lower,
    `Lp.Numerical.m,
    `Lp.Numerical.mainTerm,
    `Lp.Numerical.manuscript_log2,
    `Lp.Numerical.manuscript_pi,
    `Lp.Numerical.numerical_log_range,
    `Lp.Numerical.remainder,
    `Lp.Numerical.second_telescope,
    `Lp.Numerical.sharpComparison_of,
    `Lp.Numerical.shift_four,
    `Lp.Numerical.shifted_ratio,
    `Lp.Numerical.sixth,
    `Lp.Numerical.telescopeU,
    `Lp.Numerical.ten,
    `Lp.Numerical.term_bounds,
    `Lp.Numerical.theta_at2,
    `Lp.Numerical.theta_eq,
    `Lp.Numerical.theta_interval,
    `Lp.Numerical.theta_p10_strict,
    `Lp.Numerical.upper,
    `Lp.Orbit,
    `Lp.Orbit.restore,
    `Lp.Orbit.volume_eq,
    `Lp.Overlap.Dplus_identity,
    `Lp.Overlap.J,
    `Lp.Overlap.K,
    `Lp.Overlap.K_pos,
    `Lp.Overlap.L,
    `Lp.Overlap.LStar,
    `Lp.Overlap.L_decr,
    `Lp.Overlap.L_incr,
    `Lp.Overlap.L_strict_left,
    `Lp.Overlap.LocalPhi.factor_origin,
    `Lp.Overlap.M,
    `Lp.Overlap.M_anti,
    `Lp.Overlap.M_left_strict,
    `Lp.Overlap.M_right_strict,
    `Lp.Overlap.M_strict,
    `Lp.Overlap.M_unit_deriv,
    `Lp.Overlap.M_unit_identity,
    `Lp.Overlap.M_unit_log,
    `Lp.Overlap.Manuscript.F_derivative,
    `Lp.Overlap.Manuscript.F_second_integral,
    `Lp.Overlap.Manuscript.F₁_zero,
    `Lp.Overlap.Manuscript.HalfLineAC,
    `Lp.Overlap.Manuscript.HalfLineAC.continuousAt,
    `Lp.Overlap.Manuscript.IntervalAC,
    `Lp.Overlap.Manuscript.IntervalAC.constant_tail,
    `Lp.Overlap.Manuscript.K_deriv,
    `Lp.Overlap.Manuscript.L_AC,
    `Lp.Overlap.Manuscript.L_absolute,
    `Lp.Overlap.Manuscript.L_deriv_cont,
    `Lp.Overlap.Manuscript.L_diff,
    `Lp.Overlap.Manuscript.L_hasDerivAt_one,
    `Lp.Overlap.Manuscript.L_odd_factor,
    `Lp.Overlap.Manuscript.L_odd_inverse,
    `Lp.Overlap.Manuscript.M_extension,
    `Lp.Overlap.Manuscript.N_AC,
    `Lp.Overlap.Manuscript.N_absolute,
    `Lp.Overlap.Manuscript.N_at_one,
    `Lp.Overlap.Manuscript.N_decr,
    `Lp.Overlap.Manuscript.N_deriv,
    `Lp.Overlap.Manuscript.N_deriv_ae,
    `Lp.Overlap.Manuscript.N_deriv_neg,
    `Lp.Overlap.Manuscript.Q_density,
    `Lp.Overlap.Manuscript.Q_density_scaled,
    `Lp.Overlap.Manuscript.Q_diff,
    `Lp.Overlap.Manuscript.Q_log_derivative,
    `Lp.Overlap.Manuscript.Q_lt_W,
    `Lp.Overlap.Manuscript.Q_lt_middle,
    `Lp.Overlap.Manuscript.Q_negative_of_T_le,
    `Lp.Overlap.Manuscript.Q_parts,
    `Lp.Overlap.Manuscript.Q_pos_unit,
    `Lp.Overlap.Manuscript.Q_upper,
    `Lp.Overlap.Manuscript.U_absolute,
    `Lp.Overlap.Manuscript.U_compare,
    `Lp.Overlap.Manuscript.U_cont_pos,
    `Lp.Overlap.Manuscript.U_deriv,
    `Lp.Overlap.Manuscript.U_deriv_ae,
    `Lp.Overlap.Manuscript.U_deriv_ae_Ioc,
    `Lp.Overlap.Manuscript.U_expectations_ae,
    `Lp.Overlap.Manuscript.U_global,
    `Lp.Overlap.Manuscript.U_recovers,
    `Lp.Overlap.Manuscript.U_tonelli,
    `Lp.Overlap.Manuscript.V_calculus,
    `Lp.Overlap.Manuscript.V_compare,
    `Lp.Overlap.Manuscript.V_deriv,
    `Lp.Overlap.Manuscript.WQ_positive,
    `Lp.Overlap.Manuscript.WQ_positive_unit,
    `Lp.Overlap.Manuscript.W_deriv,
    `Lp.Overlap.Manuscript.W_expansion,
    `Lp.Overlap.Manuscript.W_untruncated,
    `Lp.Overlap.Manuscript.X_derivative,
    `Lp.Overlap.Manuscript.Y,
    `Lp.Overlap.Manuscript.Y_analytic,
    `Lp.Overlap.Manuscript.Y_equation,
    `Lp.Overlap.Manuscript.Y_even,
    `Lp.Overlap.Manuscript.Y_lt,
    `Lp.Overlap.Manuscript.Y_pos,
    `Lp.Overlap.Manuscript.Y_series,
    `Lp.Overlap.Manuscript.Y_zero,
    `Lp.Overlap.Manuscript.Yflow,
    `Lp.Overlap.Manuscript.ac_parts_interval,
    `Lp.Overlap.Manuscript.analyticIdentities,
    `Lp.Overlap.Manuscript.arcThree_second,
    `Lp.Overlap.Manuscript.arcThree_second_h,
    `Lp.Overlap.Manuscript.assemble,
    `Lp.Overlap.Manuscript.auxiliary_eq,
    `Lp.Overlap.Manuscript.avg_second_zero,
    `Lp.Overlap.Manuscript.beta_comparison,
    `Lp.Overlap.Manuscript.boundary_zero,
    `Lp.Overlap.Manuscript.branches_C1,
    `Lp.Overlap.Manuscript.branches_absolute,
    `Lp.Overlap.Manuscript.chord,
    `Lp.Overlap.Manuscript.contact,
    `Lp.Overlap.Manuscript.convex_sign,
    `Lp.Overlap.Manuscript.correction_smooth,
    `Lp.Overlap.Manuscript.critical,
    `Lp.Overlap.Manuscript.criticalInputs,
    `Lp.Overlap.Manuscript.critical_difference,
    `Lp.Overlap.Manuscript.crossings,
    `Lp.Overlap.Manuscript.curvature_proved,
    `Lp.Overlap.Manuscript.d,
    `Lp.Overlap.Manuscript.d_pos,
    `Lp.Overlap.Manuscript.delta_between_limits,
    `Lp.Overlap.Manuscript.delta_coefficient,
    `Lp.Overlap.Manuscript.delta_endpoints,
    `Lp.Overlap.Manuscript.delta_even_extension,
    `Lp.Overlap.Manuscript.delta_even_series,
    `Lp.Overlap.Manuscript.delta_limit_exact,
    `Lp.Overlap.Manuscript.delta_local_increment,
    `Lp.Overlap.Manuscript.delta_strictMono,
    `Lp.Overlap.Manuscript.denominator_int_deriv,
    `Lp.Overlap.Manuscript.density_moments,
    `Lp.Overlap.Manuscript.density_psi,
    `Lp.Overlap.Manuscript.density_ratio,
    `Lp.Overlap.Manuscript.dilate_M,
    `Lp.Overlap.Manuscript.dilate_N,
    `Lp.Overlap.Manuscript.dilate_N_before,
    `Lp.Overlap.Manuscript.dot_Y_raw,
    `Lp.Overlap.Manuscript.dot_coordinates,
    `Lp.Overlap.Manuscript.dot_stretch,
    `Lp.Overlap.Manuscript.endpoint_slopes,
    `Lp.Overlap.Manuscript.energy_identity,
    `Lp.Overlap.Manuscript.energy_scale,
    `Lp.Overlap.Manuscript.enhanced,
    `Lp.Overlap.Manuscript.enhanced_at,
    `Lp.Overlap.Manuscript.enhanced_deriv,
    `Lp.Overlap.Manuscript.enhanced_log_chain,
    `Lp.Overlap.Manuscript.enhanced_log_deriv,
    `Lp.Overlap.Manuscript.enhanced_lt,
    `Lp.Overlap.Manuscript.enhanced_zero,
    `Lp.Overlap.Manuscript.e₁_deriv,
    `Lp.Overlap.Manuscript.e₂,
    `Lp.Overlap.Manuscript.e₂_bound,
    `Lp.Overlap.Manuscript.forward_inside,
    `Lp.Overlap.Manuscript.fourth_moment,
    `Lp.Overlap.Manuscript.fullLoss_normalize,
    `Lp.Overlap.Manuscript.gamma_evaluation,
    `Lp.Overlap.Manuscript.h_gamma,
    `Lp.Overlap.Manuscript.h_prime,
    `Lp.Overlap.Manuscript.h_second,
    `Lp.Overlap.Manuscript.h_second_zero,
    `Lp.Overlap.Manuscript.harmonic_mean,
    `Lp.Overlap.Manuscript.inside_pos,
    `Lp.Overlap.Manuscript.integralK_deriv,
    `Lp.Overlap.Manuscript.integralK_smooth,
    `Lp.Overlap.Manuscript.jetK_smooth,
    `Lp.Overlap.Manuscript.k_integrable,
    `Lp.Overlap.Manuscript.kernel,
    `Lp.Overlap.Manuscript.kernel_convex,
    `Lp.Overlap.Manuscript.kernel_integrable,
    `Lp.Overlap.Manuscript.lambda_density,
    `Lp.Overlap.Manuscript.lambda_h,
    `Lp.Overlap.Manuscript.leftExtension_one,
    `Lp.Overlap.Manuscript.logM,
    `Lp.Overlap.Manuscript.log_dilation,
    `Lp.Overlap.Manuscript.log_dilation_incr,
    `Lp.Overlap.Manuscript.log_dilation_sign,
    `Lp.Overlap.Manuscript.log_reciprocal_decr,
    `Lp.Overlap.Manuscript.log_reciprocal_sign,
    `Lp.Overlap.Manuscript.loss_deriv,
    `Lp.Overlap.Manuscript.loss_int_deriv,
    `Lp.Overlap.Manuscript.loss_uniform,
    `Lp.Overlap.Manuscript.mean_gap,
    `Lp.Overlap.Manuscript.minus_series_order,
    `Lp.Overlap.Manuscript.moment_strict,
    `Lp.Overlap.Manuscript.negAverage_parts,
    `Lp.Overlap.Manuscript.negNSlope_integrable,
    `Lp.Overlap.Manuscript.negNSlope_scale,
    `Lp.Overlap.Manuscript.num_mass,
    `Lp.Overlap.Manuscript.num_pos,
    `Lp.Overlap.Manuscript.oddL,
    `Lp.Overlap.Manuscript.overlap_curvature,
    `Lp.Overlap.Manuscript.overlapbounds,
    `Lp.Overlap.Manuscript.phi_Y,
    `Lp.Overlap.Manuscript.phi_deriv_strict,
    `Lp.Overlap.Manuscript.phi_from_delta,
    `Lp.Overlap.Manuscript.phi_full_exact,
    `Lp.Overlap.Manuscript.phi_mono,
    `Lp.Overlap.Manuscript.phi_series_exact,
    `Lp.Overlap.Manuscript.phi_slope_from_Y,
    `Lp.Overlap.Manuscript.phi_sub_anti,
    `Lp.Overlap.Manuscript.phi_tangent,
    `Lp.Overlap.Manuscript.plus_strict,
    `Lp.Overlap.Manuscript.psi,
    `Lp.Overlap.Manuscript.psi_convex,
    `Lp.Overlap.Manuscript.psi_integral,
    `Lp.Overlap.Manuscript.ratio,
    `Lp.Overlap.Manuscript.ratio_ends,
    `Lp.Overlap.Manuscript.ratio_monotone,
    `Lp.Overlap.Manuscript.raw_absolute,
    `Lp.Overlap.Manuscript.raw_bounds,
    `Lp.Overlap.Manuscript.raw_parts,
    `Lp.Overlap.Manuscript.reference_moments,
    `Lp.Overlap.Manuscript.reference_psi,
    `Lp.Overlap.Manuscript.regularSet,
    `Lp.Overlap.Manuscript.regularSlope_cont,
    `Lp.Overlap.Manuscript.regular_open,
    `Lp.Overlap.Manuscript.right_strict,
    `Lp.Overlap.Manuscript.scaleDerivative,
    `Lp.Overlap.Manuscript.scaleMean,
    `Lp.Overlap.Manuscript.scale_recovers,
    `Lp.Overlap.Manuscript.scaled_L_derivative,
    `Lp.Overlap.Manuscript.scaled_bounds,
    `Lp.Overlap.Manuscript.second_moment_direct,
    `Lp.Overlap.Manuscript.signed_moments,
    `Lp.Overlap.Manuscript.signed_psi,
    `Lp.Overlap.Manuscript.star_Y,
    `Lp.Overlap.Manuscript.stretch_series_order,
    `Lp.Overlap.Manuscript.strict_gap,
    `Lp.Overlap.Manuscript.subtract_line,
    `Lp.Overlap.Manuscript.trunc_ratio_deriv,
    `Lp.Overlap.Manuscript.trunc_ratio_uniform,
    `Lp.Overlap.Manuscript.twice_differentiable,
    `Lp.Overlap.Manuscript.u_from_absolute,
    `Lp.Overlap.Manuscript.unconditionalOverlapData,
    `Lp.Overlap.Manuscript.vMean_deriv,
    `Lp.Overlap.Manuscript.wStar_strict_lower,
    `Lp.Overlap.Manuscript.wStar_strict_sharp,
    `Lp.Overlap.Manuscript.w_decreasing,
    `Lp.Overlap.Manuscript.w_one,
    `Lp.Overlap.Manuscript.w_positive,
    `Lp.Overlap.Manuscript.weight_decr_strict,
    `Lp.Overlap.Manuscript.weighted,
    `Lp.Overlap.Manuscript.weighted_cauchy_schwarz,
    `Lp.Overlap.Manuscript.wtwo_curvature,
    `Lp.Overlap.Manuscript.xi_fifth,
    `Lp.Overlap.Manuscript.xi_radial,
    `Lp.Overlap.N,
    `Lp.Overlap.NM_decr,
    `Lp.Overlap.NM_identity,
    `Lp.Overlap.Phi,
    `Lp.Overlap.Q,
    `Lp.Overlap.QIdentities.estimate,
    `Lp.Overlap.QIdentities.log_derivative,
    `Lp.Overlap.QIdentities.parts,
    `Lp.Overlap.Q_estimate,
    `Lp.Overlap.Q_upper,
    `Lp.Overlap.T,
    `Lp.Overlap.U,
    `Lp.Overlap.U_cont,
    `Lp.Overlap.U_pos,
    `Lp.Overlap.U_vanish,
    `Lp.Overlap.V,
    `Lp.Overlap.V_cont,
    `Lp.Overlap.V_continuous,
    `Lp.Overlap.V_pos,
    `Lp.Overlap.V_positive,
    `Lp.Overlap.V_weight_integrable,
    `Lp.Overlap.W,
    `Lp.Overlap.W_bounds,
    `Lp.Overlap.alpha,
    `Lp.Overlap.analytic_inverse_exists,
    `Lp.Overlap.analytic_odd_factor,
    `Lp.Overlap.average_M,
    `Lp.Overlap.average_N,
    `Lp.Overlap.avg_deriv,
    `Lp.Overlap.avg_parts,
    `Lp.Overlap.b,
    `Lp.Overlap.betaMean,
    `Lp.Overlap.beta_averages,
    `Lp.Overlap.beta_drop_bound,
    `Lp.Overlap.beta_first,
    `Lp.Overlap.beta_gap,
    `Lp.Overlap.beta_integrable,
    `Lp.Overlap.beta_mass,
    `Lp.Overlap.beta_rec,
    `Lp.Overlap.cCoef_id,
    `Lp.Overlap.chord_pow,
    `Lp.Overlap.coef_range,
    `Lp.Overlap.combine_terms,
    `Lp.Overlap.common,
    `Lp.Overlap.common_bounded,
    `Lp.Overlap.condition_third,
    `Lp.Overlap.condition_third_inner,
    `Lp.Overlap.delta,
    `Lp.Overlap.delta_deriv,
    `Lp.Overlap.delta_one,
    `Lp.Overlap.delta_range,
    `Lp.Overlap.delta_tendsto,
    `Lp.Overlap.denominator,
    `Lp.Overlap.denominator_int_eq,
    `Lp.Overlap.denominator_subst,
    `Lp.Overlap.diff,
    `Lp.Overlap.diff_convex,
    `Lp.Overlap.diff_identity,
    `Lp.Overlap.diff_slope,
    `Lp.Overlap.difference_maximum,
    `Lp.Overlap.edge_bound,
    `Lp.Overlap.exp_moment,
    `Lp.Overlap.factor,
    `Lp.Overlap.first_moment_coeff,
    `Lp.Overlap.fold_U,
    `Lp.Overlap.fold_V,
    `Lp.Overlap.fold_gamma,
    `Lp.Overlap.fullLoss,
    `Lp.Overlap.gain,
    `Lp.Overlap.gain_lower,
    `Lp.Overlap.gap_gt,
    `Lp.Overlap.h,
    `Lp.Overlap.h_bound,
    `Lp.Overlap.h_deriv_bound,
    `Lp.Overlap.h_pair,
    `Lp.Overlap.h_zero,
    `Lp.Overlap.integralK,
    `Lp.Overlap.integralK_pos,
    `Lp.Overlap.inverse_slope,
    `Lp.Overlap.j,
    `Lp.Overlap.k,
    `Lp.Overlap.kCorrection,
    `Lp.Overlap.kCorrection_integrable,
    `Lp.Overlap.kCorrection_pos,
    `Lp.Overlap.left,
    `Lp.Overlap.left_mono,
    `Lp.Overlap.left_one,
    `Lp.Overlap.left_spec,
    `Lp.Overlap.loss,
    `Lp.Overlap.lower,
    `Lp.Overlap.middle_facts,
    `Lp.Overlap.minus,
    `Lp.Overlap.minus_at_zero,
    `Lp.Overlap.minus_diff,
    `Lp.Overlap.minus_incr,
    `Lp.Overlap.minus_ode,
    `Lp.Overlap.mixedSlope_anti,
    `Lp.Overlap.moment_endpoint,
    `Lp.Overlap.moment_trend,
    `Lp.Overlap.normalized_avg,
    `Lp.Overlap.numerator,
    `Lp.Overlap.numerator_eq,
    `Lp.Overlap.overlap_curvature,
    `Lp.Overlap.overlap_sign_interval,
    `Lp.Overlap.phi0,
    `Lp.Overlap.phi0_lower,
    `Lp.Overlap.phi_delta_identity,
    `Lp.Overlap.phi_deriv,
    `Lp.Overlap.plus,
    `Lp.Overlap.power_drop,
    `Lp.Overlap.prefactor,
    `Lp.Overlap.prefactor_smooth,
    `Lp.Overlap.primitive,
    `Lp.Overlap.primitiveQ_deriv,
    `Lp.Overlap.primitive_bounds,
    `Lp.Overlap.primitive_deriv,
    `Lp.Overlap.qTerm,
    `Lp.Overlap.qTerm_bound,
    `Lp.Overlap.ratio,
    `Lp.Overlap.ratio_common,
    `Lp.Overlap.ratio_sub,
    `Lp.Overlap.rawM,
    `Lp.Overlap.rawN,
    `Lp.Overlap.raw_to_U,
    `Lp.Overlap.raw_to_V,
    `Lp.Overlap.reciprocal,
    `Lp.Overlap.residue,
    `Lp.Overlap.residue_eq,
    `Lp.Overlap.residue_integral,
    `Lp.Overlap.residue_scaled,
    `Lp.Overlap.residue_zero,
    `Lp.Overlap.response_strict,
    `Lp.Overlap.right,
    `Lp.Overlap.right_anti,
    `Lp.Overlap.right_one,
    `Lp.Overlap.right_spec,
    `Lp.Overlap.scale_integral,
    `Lp.Overlap.scaled_delta,
    `Lp.Overlap.slope0,
    `Lp.Overlap.slope0_id,
    `Lp.Overlap.slope_identity,
    `Lp.Overlap.slope_nonpos,
    `Lp.Overlap.slope_pos,
    `Lp.Overlap.star_deriv,
    `Lp.Overlap.star_deriv_pos,
    `Lp.Overlap.star_diff,
    `Lp.Overlap.star_mono,
    `Lp.Overlap.star_pos,
    `Lp.Overlap.stretch_deriv,
    `Lp.Overlap.stretch_transform,
    `Lp.Overlap.tangentLoss,
    `Lp.Overlap.tangent_L,
    `Lp.Overlap.tangent_id,
    `Lp.Overlap.tangent_integrable,
    `Lp.Overlap.tangent_parts,
    `Lp.Overlap.tangent_small,
    `Lp.Overlap.target,
    `Lp.Overlap.three_formula,
    `Lp.Overlap.three_raw,
    `Lp.Overlap.threshold,
    `Lp.Overlap.threshold_range,
    `Lp.Overlap.truncArg,
    `Lp.Overlap.truncRatio,
    `Lp.Overlap.trunc_bounds,
    `Lp.Overlap.trunc_delta,
    `Lp.Overlap.trunc_delta_fraction,
    `Lp.Overlap.trunc_phi_comparison,
    `Lp.Overlap.uTerm,
    `Lp.Overlap.u_bound,
    `Lp.Overlap.u_integrable,
    `Lp.Overlap.unit_subst,
    `Lp.Overlap.upper,
    `Lp.Overlap.vTerm,
    `Lp.Overlap.vTerm_deriv,
    `Lp.Overlap.v_bound,
    `Lp.Overlap.v_integrable,
    `Lp.Overlap.vanish,
    `Lp.Overlap.w,
    `Lp.Overlap.wStar,
    `Lp.Overlap.wStar_formula,
    `Lp.Overlap.wStar_pos,
    `Lp.Overlap.weight,
    `Lp.Overlap.weight_integrable,
    `Lp.Overlap.weight_pos,
    `Lp.Overlap.xi,
    `Lp.PairKernel.Profile.on_segment,
    `Lp.PairKernel.Profile.ordered,
    `Lp.PairKernel.Profile.strict,
    `Lp.PairKernel.StrictProfile.compare,
    `Lp.PairKernel.StrictProfile.integral_pos,
    `Lp.PairKernel.gain,
    `Lp.PairOverlap.D_lt,
    `Lp.PairOverlap.coords,
    `Lp.PairOverlap.endpoint_sums,
    `Lp.PairOverlap.endpoints,
    `Lp.PairOverlap.energy,
    `Lp.PairOverlap.energy_edge,
    `Lp.PairOverlap.energy_incr,
    `Lp.PairOverlap.energy_min,
    `Lp.PairOverlap.energy_scale,
    `Lp.PairOverlap.energy_symm,
    `Lp.PairOverlap.energy_value,
    `Lp.PairOverlap.geometric_integrals,
    `Lp.PairOverlap.hi,
    `Lp.PairOverlap.hi_spec,
    `Lp.PairOverlap.layer,
    `Lp.PairOverlap.layerL,
    `Lp.PairOverlap.layerN,
    `Lp.PairOverlap.layer_branches,
    `Lp.PairOverlap.layer_coords,
    `Lp.PairOverlap.layer_empty,
    `Lp.PairOverlap.layer_eq,
    `Lp.PairOverlap.layer_identification,
    `Lp.PairOverlap.layer_integrals,
    `Lp.PairOverlap.layer_out,
    `Lp.PairOverlap.layer_scale,
    `Lp.PairOverlap.layer_unit,
    `Lp.PairOverlap.lo,
    `Lp.PairOverlap.lo_sign,
    `Lp.PairOverlap.pair,
    `Lp.PairOverlap.pair_deriv,
    `Lp.PairOverlap.pair_deriv_layers,
    `Lp.PairOverlap.pair_deriv_raw,
    `Lp.PairOverlap.pair_layers,
    `Lp.PairOverlap.pair_spec,
    `Lp.PairOverlap.signed_layers,
    `Lp.Planar.balanced,
    `Lp.Planar.diag_length,
    `Lp.Planar.diag_square,
    `Lp.Planar.diagonal_max,
    `Lp.Planar.endpoint_radius_sq,
    `Lp.Planar.gauge,
    `Lp.Planar.gauge_pos,
    `Lp.Planar.gauge_power,
    `Lp.Planar.gauge_strict,
    `Lp.Planar.length,
    `Lp.Planar.length_lt,
    `Lp.Planar.longest_chord,
    `Lp.Planar.longest_chord_attained,
    `Lp.Planar.parallel_iff,
    `Lp.Planar.planar_iff,
    `Lp.Planar.sharp_length,
    `Lp.Planar.square_rpow,
    `Lp.Planar.tangent,
    `Lp.Planar.tangent_unit,
    `Lp.Planar.unit_diag,
    `Lp.Planar.unit_line_volume,
    `Lp.Planar.unit_squares,
    `Lp.RadialData.positive,
    `Lp.Ramps.ball_limit,
    `Lp.SavedComparison.thresholds,
    `Lp.SavedComparison.toCrossing,
    `Lp.Space.Joint.absorb,
    `Lp.Space.Joint.analytic_integral,
    `Lp.Space.Joint.joint_analytic,
    `Lp.Space.Joint.laplace_integrable,
    `Lp.Space.Joint.origin_profile,
    `Lp.Space.Joint.pair_eq_integral,
    `Lp.Space.Joint.pair_int,
    `Lp.Space.Joint.pair_origin_pos,
    `Lp.Space.Joint.pair_ray_analytic,
    `Lp.Space.Joint.pair_transform,
    `Lp.Space.Joint.strict_from_joint,
    `Lp.Space.RadialAnti,
    `Lp.Space.RadialRemainder,
    `Lp.Space.RadialRemainder.rotational,
    `Lp.Space.RotationInvariant,
    `Lp.Space.RotationInvariant.spherical,
    `Lp.Space.Spherical,
    `Lp.Space.Spherical.first,
    `Lp.Space.Spherical.radial,
    `Lp.Space.average,
    `Lp.Space.average_int,
    `Lp.Space.average_list_marginal,
    `Lp.Space.average_list_vector,
    `Lp.Space.average_marginal,
    `Lp.Space.average_of_conv,
    `Lp.Space.average_valid,
    `Lp.Space.balanced_physical,
    `Lp.Space.ball_average_tendsto,
    `Lp.Space.ball_profile,
    `Lp.Space.ball_shrink,
    `Lp.Space.ball_volume_pos,
    `Lp.Space.ball_weak,
    `Lp.Space.bisector,
    `Lp.Space.bisector_preserves,
    `Lp.Space.block_law,
    `Lp.Space.block_perm,
    `Lp.Space.blocks,
    `Lp.Space.blocks_permuted,
    `Lp.Space.bundle_falling,
    `Lp.Space.derivative_by_radius,
    `Lp.Space.diagonal_block,
    `Lp.Space.diagonal_test_convex,
    `Lp.Space.diff_from_radial,
    `Lp.Space.displaced_partial,
    `Lp.Space.displaced_tail,
    `Lp.Space.eq_of_densityLaw,
    `Lp.Space.equal_bundle,
    `Lp.Space.erase_spatial_zeros,
    `Lp.Space.etaDensity,
    `Lp.Space.eta_average,
    `Lp.Space.eta_bound,
    `Lp.Space.eta_deriv,
    `Lp.Space.eta_law,
    `Lp.Space.eta_valid,
    `Lp.Space.exact_diagonal,
    `Lp.Space.exact_radial,
    `Lp.Space.falling_append,
    `Lp.Space.fixed_product,
    `Lp.Space.fixed_profile,
    `Lp.Space.groupLaw,
    `Lp.Space.groupLaw_eq,
    `Lp.Space.integral_average,
    `Lp.Space.law_beta,
    `Lp.Space.listLaw,
    `Lp.Space.listLaw_append,
    `Lp.Space.listLaw_group,
    `Lp.Space.listLaw_perm,
    `Lp.Space.listLaw_probability,
    `Lp.Space.marginalConstant,
    `Lp.Space.marginalConstant_pos,
    `Lp.Space.marginal_second,
    `Lp.Space.normalized_scale,
    `Lp.Space.pair_as_eta,
    `Lp.Space.pair_origin_bound,
    `Lp.Space.pair_origin_decay,
    `Lp.Space.path_density_chain,
    `Lp.Space.path_normalized,
    `Lp.Space.physical_comparison,
    `Lp.Space.physical_partial,
    `Lp.Space.physical_width_derivative,
    `Lp.Space.physical_width_lower,
    `Lp.Space.physical_width_path,
    `Lp.Space.physical_width_value,
    `Lp.Space.plane_mass,
    `Lp.Space.polar_integral,
    `Lp.Space.pos_scales,
    `Lp.Space.prim_diff,
    `Lp.Space.primitive_from_radial,
    `Lp.Space.projection_radius,
    `Lp.Space.radius_average,
    `Lp.Space.radius_beta,
    `Lp.Space.radius_derivative,
    `Lp.Space.radius_gamma,
    `Lp.Space.reflection_conv,
    `Lp.Space.root_marginal_from_radial,
    `Lp.Space.rotation_transitive,
    `Lp.Space.scaledLaw,
    `Lp.Space.scaledLaw_eq,
    `Lp.Space.scaledLaw_probability,
    `Lp.Space.scaledLaw_zero,
    `Lp.Space.secondMoment_integrable,
    `Lp.Space.second_from_radial,
    `Lp.Space.shell,
    `Lp.Space.shell_nn,
    `Lp.Space.single_cap,
    `Lp.Space.small_pair,
    `Lp.Space.smoothDensity3,
    `Lp.Space.smoothProbability,
    `Lp.Space.smooth_density_anti,
    `Lp.Space.smooth_density_profile,
    `Lp.Space.smooth_to_uniform,
    `Lp.Space.spatialKernel,
    `Lp.Space.spatialKernel_bound,
    `Lp.Space.spatialKernel_int,
    `Lp.Space.spatialLaw,
    `Lp.Space.spatialMajor,
    `Lp.Space.spatialMajor_integrable,
    `Lp.Space.spatial_mass_pos,
    `Lp.Space.spatial_probability,
    `Lp.Space.spatial_tendsto,
    `Lp.Space.spatial_weak,
    `Lp.Space.spatial_weak_limit,
    `Lp.Space.split_spatial,
    `Lp.Space.split_tail,
    `Lp.Space.square_test,
    `Lp.Space.strict_marginal_of_radial,
    `Lp.Space.sumDensity,
    `Lp.Space.sumDensity_law,
    `Lp.Space.sumDensity_law_any,
    `Lp.Space.sumDensity_marginal,
    `Lp.Space.sumDensity_origin,
    `Lp.Space.sumDensity_valid,
    `Lp.Space.superlevel_compare,
    `Lp.Space.uniformBall,
    `Lp.Space.uniformBall_test,
    `Lp.Space.vector,
    `Lp.Space.vector_cap,
    `Lp.Space.vector_formula,
    `Lp.Space.vector_rad,
    `Lp.Space.vector_valid,
    `Lp.Space.weightedSumLaw,
    `Lp.Split,
    `Lp.Triangle,
    `Lp.Triangle.of_equal,
    `Lp.Triple.block_minimum,
    `Lp.Triple.box,
    `Lp.Triple.box_curvature,
    `Lp.Triple.box_int,
    `Lp.Triple.box_tail,
    `Lp.Triple.box_to_slice,
    `Lp.Triple.capped_simplex,
    `Lp.Triple.capped_slice,
    `Lp.Triple.closedBox,
    `Lp.Triple.closed_pair,
    `Lp.Triple.closed_width_tail,
    `Lp.Triple.d_positive,
    `Lp.Triple.kd_deriv,
    `Lp.Triple.kd_lip,
    `Lp.Triple.kd_zero,
    `Lp.Triple.knot,
    `Lp.Triple.layer_test,
    `Lp.Triple.length_integral,
    `Lp.Triple.pairDomain,
    `Lp.Triple.pairTerm,
    `Lp.Triple.pair_boxes,
    `Lp.Triple.phase,
    `Lp.Triple.phase_deriv,
    `Lp.Triple.phase_minimum,
    `Lp.Triple.phase_minimum_exact,
    `Lp.Triple.phase_ratio,
    `Lp.Triple.phase_ratio_strict,
    `Lp.Triple.pointTerm,
    `Lp.Triple.point_half_integral,
    `Lp.Triple.point_int,
    `Lp.Triple.point_pos,
    `Lp.Triple.positive_variation,
    `Lp.Triple.primitive,
    `Lp.Triple.ratioCoeff,
    `Lp.Triple.ratio_deriv,
    `Lp.Triple.slice_inclusion_exclusion,
    `Lp.Triple.strict_ratio,
    `Lp.Triple.sumDensity,
    `Lp.Triple.sum_density,
    `Lp.Triple.sum_strict,
    `Lp.Triple.tested_sum,
    `Lp.Triple.three_convex,
    `Lp.Triple.three_curvature,
    `Lp.Triple.tripleBox,
    `Lp.Triple.tripleBox_integral,
    `Lp.Triple.tripleBox_slope,
    `Lp.Triple.triple_formula,
    `Lp.Triple.triple_formula_all,
    `Lp.Triple.triple_increasing,
    `Lp.Triple.velocity_by_layers,
    `Lp.Triple.velocity_strict,
    `Lp.Triple.weighted_phi,
    `Lp.Triple.weighted_phi_chain,
    `Lp.TwoClasses.A,
    `Lp.TwoClasses.arc_inc_normalized,
    `Lp.TwoClasses.arc_inc_onset,
    `Lp.TwoClasses.average_right,
    `Lp.TwoClasses.increasing_many,
    `Lp.TwoClasses.normal_unit,
    `Lp.TwoClasses.positive_many,
    `Lp.TwoClasses.speed,
    `Lp.TwoClasses.speed_positive,
    `Lp.TwoClasses.speed_right,
    `Lp.TwoClasses.symmetric,
    `Lp.TwoClasses.two_arc,
    `Lp.TwoClasses.velocity,
    `Lp.TwoClasses.velocity_sum,
    `Lp.W,
    `Lp.W_two_eq,
    `Lp.Width.BoundedShape.boundW,
    `Lp.Width.BoundedShape.boundZ,
    `Lp.Width.BoundedShape.eval,
    `Lp.Width.BoundedShape.expMotion_bound,
    `Lp.Width.BoundedShape.expWidths_deriv,
    `Lp.Width.BoundedShape.formulaW,
    `Lp.Width.BoundedShape.formulaZ,
    `Lp.Width.BoundedShape.sharpW,
    `Lp.Width.BoundedShape.sharpZ,
    `Lp.Width.BoundedShape.slopeNorm,
    `Lp.Width.BoundedShape.slope_range,
    `Lp.Width.BoundedShape.varies,
    `Lp.Width.BoundedShape.widthPath_deriv,
    `Lp.Width.BoundedShape.widthPath_scaled,
    `Lp.Width.ConditionalCoordinate,
    `Lp.Width.ConditionalCoordinate.density,
    `Lp.Width.ConditionalCoordinate.independent,
    `Lp.Width.ConditionalCoordinate.joint,
    `Lp.Width.ConditionalCoordinate.mean,
    `Lp.Width.Generated.ordered,
    `Lp.Width.H,
    `Lp.Width.OrderedKernel.box_derivative_closed,
    `Lp.Width.OrderedKernel.box_inside,
    `Lp.Width.OrderedKernel.box_outside,
    `Lp.Width.OrderedKernel.initial,
    `Lp.Width.OrderedKernel.positive_to_width,
    `Lp.Width.QOrder,
    `Lp.Width.Smooth2.q_box,
    `Lp.Width.WidthFormula.sign,
    `Lp.Width.area_derivative,
    `Lp.Width.area_preserving,
    `Lp.Width.bar,
    `Lp.Width.barExt,
    `Lp.Width.barExt_anti,
    `Lp.Width.barExt_cont,
    `Lp.Width.barExt_eq,
    `Lp.Width.barExt_left,
    `Lp.Width.barExt_mass,
    `Lp.Width.barExt_right,
    `Lp.Width.barExt_separation,
    `Lp.Width.bar_anti,
    `Lp.Width.bar_left_limit,
    `Lp.Width.bar_plateau,
    `Lp.Width.bar_right_limit,
    `Lp.Width.bar_root,
    `Lp.Width.box_shift,
    `Lp.Width.commonWidths,
    `Lp.Width.conditionalMean,
    `Lp.Width.conditionalMean_eq_widthMean,
    `Lp.Width.conditionalMean_nonnegative,
    `Lp.Width.conditionalMean_ratio,
    `Lp.Width.contribution_bound,
    `Lp.Width.coordDensity,
    `Lp.Width.coordLaw,
    `Lp.Width.coord_density_cont,
    `Lp.Width.coord_density_int,
    `Lp.Width.coord_density_nn,
    `Lp.Width.coord_expectation,
    `Lp.Width.coord_integrable,
    `Lp.Width.coord_joint,
    `Lp.Width.coord_measurable,
    `Lp.Width.coord_probability,
    `Lp.Width.coord_test,
    `Lp.Width.densityFactor,
    `Lp.Width.densityMean,
    `Lp.Width.densityMean_ratio,
    `Lp.Width.densityScale,
    `Lp.Width.density_coordinate_nonneg,
    `Lp.Width.density_probability,
    `Lp.Width.double_integral_barExt,
    `Lp.Width.double_integral_comparison,
    `Lp.Width.erased_positive,
    `Lp.Width.erased_widthMean_nonneg,
    `Lp.Width.exchange,
    `Lp.Width.exchange_apply,
    `Lp.Width.exchange_preserves,
    `Lp.Width.exchanged,
    `Lp.Width.exchanged_bound,
    `Lp.Width.exchanged_eq,
    `Lp.Width.exchanged_joint,
    `Lp.Width.extra_widthMean,
    `Lp.Width.factorMass,
    `Lp.Width.factor_anti,
    `Lp.Width.factor_strict,
    `Lp.Width.folded_halfline,
    `Lp.Width.formula_of_identity,
    `Lp.Width.hasDeriv_box,
    `Lp.Width.hasDeriv_originH,
    `Lp.Width.initial_order,
    `Lp.Width.integrable_loss,
    `Lp.Width.integrable_main,
    `Lp.Width.intervalKernel,
    `Lp.Width.intervalKernel_eq,
    `Lp.Width.intervalKernel_strip,
    `Lp.Width.interval_sum_kernel,
    `Lp.Width.kernel_of_base,
    `Lp.Width.law_change,
    `Lp.Width.law_moment,
    `Lp.Width.law_moments,
    `Lp.Width.law_scale,
    `Lp.Width.loss_exchange,
    `Lp.Width.marginalPsi,
    `Lp.Width.marginalPsi_value,
    `Lp.Width.marginal_eq,
    `Lp.Width.mass_pos,
    `Lp.Width.meanYW,
    `Lp.Width.motion,
    `Lp.Width.normalizer,
    `Lp.Width.normalizer_finite,
    `Lp.Width.numerator,
    `Lp.Width.numerator_eq,
    `Lp.Width.numerator_nonnegative,
    `Lp.Width.originH,
    `Lp.Width.originH_one,
    `Lp.Width.originH_pair,
    `Lp.Width.originH_perm,
    `Lp.Width.originH_rectangle,
    `Lp.Width.other_widths,
    `Lp.Width.pair_motion,
    `Lp.Width.paired_derivative_closed,
    `Lp.Width.paired_integral,
    `Lp.Width.partW,
    `Lp.Width.partW_neg_dominates,
    `Lp.Width.partY,
    `Lp.Width.partZ,
    `Lp.Width.plain_integral,
    `Lp.Width.psi,
    `Lp.Width.psi_compare,
    `Lp.Width.psi_nonneg,
    `Lp.Width.psi_zero,
    `Lp.Width.q_factor,
    `Lp.Width.q_identities,
    `Lp.Width.q_translated,
    `Lp.Width.radialMarginal,
    `Lp.Width.radialMarginal_integrable,
    `Lp.Width.radial_bounded,
    `Lp.Width.radial_largest,
    `Lp.Width.radial_order,
    `Lp.Width.radial_partial_nonneg,
    `Lp.Width.radial_partial_pos,
    `Lp.Width.radial_qorder,
    `Lp.Width.radial_recur,
    `Lp.Width.ratio_anti,
    `Lp.Width.rect_deriv,
    `Lp.Width.regular_coordinate,
    `Lp.Width.remaining,
    `Lp.Width.residual_nonnegative,
    `Lp.Width.separation_choice,
    `Lp.Width.signedMean_eq,
    `Lp.Width.signedWidth,
    `Lp.Width.signedWidth_eq,
    `Lp.Width.signedWidth_mean_difference,
    `Lp.Width.signed_integral,
    `Lp.Width.smooth_generated,
    `Lp.Width.strip_geometry,
    `Lp.Width.sumLaw,
    `Lp.Width.sumTrial,
    `Lp.Width.sum_all_conditionalMeans,
    `Lp.Width.sum_conditionalMean_eq,
    `Lp.Width.sum_conditionalMean_le,
    `Lp.Width.sum_numerator,
    `Lp.Width.sum_probability,
    `Lp.Width.sum_trial_mass,
    `Lp.Width.sum_widthMean_le,
    `Lp.Width.sum_widthMean_mul_le,
    `Lp.Width.tail_ratio,
    `Lp.Width.totalWidth,
    `Lp.Width.totalWidth_box,
    `Lp.Width.totalWidth_pos,
    `Lp.Width.translated_eq,
    `Lp.Width.translated_integrable,
    `Lp.Width.trap,
    `Lp.Width.trap_log_concave,
    `Lp.Width.trap_ratio,
    `Lp.Width.trapezoid_fold,
    `Lp.Width.trapezoid_weighted,
    `Lp.Width.trialKernel,
    `Lp.Width.trial_joint,
    `Lp.Width.trial_sum,
    `Lp.Width.two_width_inequality,
    `Lp.Width.two_width_integral,
    `Lp.Width.two_widths,
    `Lp.Width.two_widths_eq,
    `Lp.Width.two_widths_psi,
    `Lp.Width.two_widths_transfer,
    `Lp.Width.uniformFactor,
    `Lp.Width.uniform_probability,
    `Lp.Width.widthLambda,
    `Lp.Width.widthMean,
    `Lp.Width.widthMoment,
    `Lp.Width.widthPath_explicit,
    `Lp.Width.widthPath_to_ray,
    `Lp.Width.widthScale,
    `Lp.Width.width_density_unit,
    `Lp.Width.width_derivatives,
    `Lp.Width.width_integral_bound,
    `Lp.Width.width_integral_nonneg,
    `Lp.Width.width_transfer,
    `Lp.Width.widthintegral,
    `Lp.Width.widthintegral_equal,
    `Lp.Width.widthintegral_lower,
    `Lp.all_bounded,
    `Lp.all_inputs,
    `Lp.arc,
    `Lp.arcM_inj,
    `Lp.arcParameter_cont,
    `Lp.arcThree,
    `Lp.arc_bound_exact,
    `Lp.arc_by_dimension,
    `Lp.arc_estimates_proved,
    `Lp.arc_height,
    `Lp.arc_interior,
    `Lp.arc_level,
    `Lp.arc_tail_increase,
    `Lp.average,
    `Lp.average_normalized,
    `Lp.balance,
    `Lp.balance_density_cont,
    `Lp.balance_level,
    `Lp.balance_norm,
    `Lp.ballP,
    `Lp.classification,
    `Lp.classification_with_thresholds,
    `Lp.coordinate_balancing,
    `Lp.diag,
    `Lp.diagonal_increase,
    `Lp.diagonal_normalized,
    `Lp.diagonal_sign,
    `Lp.distinctPairs,
    `Lp.endpoint_only,
    `Lp.exists_thresholds,
    `Lp.first_lobe_fourier,
    `Lp.fourier_tail_limit,
    `Lp.lambdaZero,
    `Lp.level,
    `Lp.level_compact,
    `Lp.level_lower,
    `Lp.level_sphere,
    `Lp.level_unique,
    `Lp.level_upper,
    `Lp.levels_from_equal,
    `Lp.local_area_iff,
    `Lp.local_equal,
    `Lp.local_on_arc,
    `Lp.log_deriv_full,
    `Lp.log_deriv_proved,
    `Lp.log_lambdaZero,
    `Lp.main_of_inputs,
    `Lp.manuscript_crossing,
    `Lp.maxPair,
    `Lp.maxPair_cont,
    `Lp.maxPair_level,
    `Lp.maximum_among_local,
    `Lp.maximum_attained,
    `Lp.normalized_diagonal_value,
    `Lp.original_complete,
    `Lp.original_main,
    `Lp.original_with_bounds,
    `Lp.padding,
    `Lp.pairValue,
    `Lp.pair_explicit,
    `Lp.pair_origin_exact,
    `Lp.pair_origin_strict,
    `Lp.pair_volume,
    `Lp.pairs_nonempty,
    `Lp.parameter_unique,
    `Lp.planar_pair,
    `Lp.plane,
    `Lp.projection_cont,
    `Lp.projection_dominates,
    `Lp.projection_equal_iff,
    `Lp.projection_fixes,
    `Lp.projection_level,
    `Lp.rest,
    `Lp.sectionVol,
    `Lp.shape_global,
    `Lp.shape_on_level,
    `Lp.shape_on_level_normalized,
    `Lp.shape_on_level_proved,
    `Lp.signcondition,
    `Lp.sphere_global_iff,
    `Lp.sphere_local_iff,
    `Lp.split_prefix,
    `Lp.thresholds_proved,
    `Lp.wn,
    `Lp.wtwo]
  for root in entries do
    unless (env.checked.get.find? root).isSome do
      throwError "missing entry {root}"
    let (_, s) := ((Lean.CollectAxioms.collect root).run env).run {}
    let path := targets.filter fun x => s.visited.contains x
    logInfo m!"ENTRY {root}"
    for hit in path do
      logInfo m!"USES {hit}"
  logInfo m!"ENTRY CHECKS COMPLETE"

#check Lp.AnalyticInputs.balancing
#check Lp.AnalyticInputs.comparisonData
#check Lp.AppendZero.diag_padding
#check Lp.AppendZero.normalized
#check Lp.AppendZero.omit_snoc
#check Lp.AppendZero.pad_unit
#check Lp.AppendZero.plane_coords
#check Lp.AppendZero.plane_dim
#check Lp.Appendix.Bn_uniform
#check Lp.Appendix.Bn_uniform_eventually
#check Lp.Appendix.asymptotic_thresholds
#check Lp.Appendix.beta
#check Lp.Appendix.crossing_expansion
#check Lp.Appendix.diagonal_uniform
#check Lp.Appendix.fourth_gap
#check Lp.Appendix.leading
#check Lp.Appendix.leading_eq
#check Lp.Appendix.leading_pos
#check Lp.Appendix.lower_error
#check Lp.Appendix.pair_deriv
#check Lp.Appendix.pair_remainder
#check Lp.Appendix.q_expansion
#check Lp.Appendix.q_limit
#check Lp.Appendix.q_order
#check Lp.Appendix.q_remainder
#check Lp.Appendix.reciprocal_error
#check Lp.Appendix.theta_differentiable
#check Lp.Appendix.theta_error
#check Lp.Appendix.theta_order
#check Lp.Appendix.threshold_equivalent
#check Lp.Appendix.threshold_expansion
#check Lp.Appendix.uniform_bound
#check Lp.Appendix.upper_error
#check Lp.Arc.CriticalMinimum
#check Lp.Arc.Estimates.physical
#check Lp.Arc.Fourier.BE_proposition_nine
#check Lp.Arc.Fourier.C
#check Lp.Arc.Fourier.ClosedLayer.I_deriv
#check Lp.Arc.Fourier.ClosedLayer.M_inner
#check Lp.Arc.Fourier.ClosedLayer.M_le
#check Lp.Arc.Fourier.ClosedLayer.M_right
#check Lp.Arc.Fourier.ClosedLayer.N_bound
#check Lp.Arc.Fourier.ClosedLayer.N_deriv
#check Lp.Arc.Fourier.ClosedLayer.N_differentiation
#check Lp.Arc.Fourier.ClosedLayer.N_layer
#check Lp.Arc.Fourier.ClosedLayer.N_norm
#check Lp.Arc.Fourier.ClosedLayer.N_positive
#check Lp.Arc.Fourier.ClosedLayer.N_right
#check Lp.Arc.Fourier.ClosedLayer.N_zero
#check Lp.Arc.Fourier.ClosedLayer.chart_deriv
#check Lp.Arc.Fourier.ClosedLayer.chord_deriv
#check Lp.Arc.Fourier.ClosedLayer.chord_deriv_within
#check Lp.Arc.Fourier.ClosedLayer.closed_layer
#check Lp.Arc.Fourier.ClosedLayer.comparison_strict
#check Lp.Arc.Fourier.ClosedLayer.dCone
#check Lp.Arc.Fourier.ClosedLayer.dCone_inner
#check Lp.Arc.Fourier.ClosedLayer.dCone_integrable
#check Lp.Arc.Fourier.ClosedLayer.dCone_outer
#check Lp.Arc.Fourier.ClosedLayer.exp_L
#check Lp.Arc.Fourier.ClosedLayer.inner_rescaled
#check Lp.Arc.Fourier.ClosedLayer.interchange_derivative
#check Lp.Arc.Fourier.ClosedLayer.kernelJ_strict
#check Lp.Arc.Fourier.ClosedLayer.layer_deriv
#check Lp.Arc.Fourier.ClosedLayer.minor_before_swap
#check Lp.Arc.Fourier.ClosedLayer.minor_deriv
#check Lp.Arc.Fourier.ClosedLayer.phi_right
#check Lp.Arc.Fourier.ClosedLayer.phi_zero
#check Lp.Arc.Fourier.ClosedLayer.rescale_formula
#check Lp.Arc.Fourier.ClosedLayer.rescaled_strict_anti
#check Lp.Arc.Fourier.ClosedLayer.slopeM_bound
#check Lp.Arc.Fourier.ClosedLayer.supportI_deriv
#check Lp.Arc.Fourier.ClosedLayer.support_closed
#check Lp.Arc.Fourier.ClosedLayer.support_deriv_double
#check Lp.Arc.Fourier.ClosedLayer.support_deriv_right
#check Lp.Arc.Fourier.ClosedLayer.support_deriv_strict
#check Lp.Arc.Fourier.ClosedLayer.support_eq
#check Lp.Arc.Fourier.ClosedLayer.support_exact
#check Lp.Arc.Fourier.ClosedLayer.support_le
#check Lp.Arc.Fourier.ClosedLayer.support_rep
#check Lp.Arc.Fourier.ClosedLayer.support_strict
#check Lp.Arc.Fourier.ClosedLayer.Λ
#check Lp.Arc.Fourier.ClosedLayer.ψ_anti
#check Lp.Arc.Fourier.F
#check Lp.Arc.Fourier.H_odd_series
#check Lp.Arc.Fourier.H_through_min
#check Lp.Arc.Fourier.J
#check Lp.Arc.Fourier.LobeFamily.D
#check Lp.Arc.Fourier.LobeFamily.D_alternating
#check Lp.Arc.Fourier.LobeFamily.D_deriv
#check Lp.Arc.Fourier.LobeFamily.D_expectation
#check Lp.Arc.Fourier.LobeFamily.F5
#check Lp.Arc.Fourier.LobeFamily.F5_first
#check Lp.Arc.Fourier.LobeFamily.F5_origin
#check Lp.Arc.Fourier.LobeFamily.F5_second
#check Lp.Arc.Fourier.LobeFamily.F5_signs
#check Lp.Arc.Fourier.LobeFamily.F5_zero
#check Lp.Arc.Fourier.LobeFamily.FirstContact.D_strict
#check Lp.Arc.Fourier.LobeFamily.FirstContact.F5_log_expectation
#check Lp.Arc.Fourier.LobeFamily.FirstContact.G_dominated
#check Lp.Arc.Fourier.LobeFamily.FirstContact.G_second
#check Lp.Arc.Fourier.LobeFamily.FirstContact.H_strict
#check Lp.Arc.Fourier.LobeFamily.FirstContact.h_expectation
#check Lp.Arc.Fourier.LobeFamily.FirstContact.h_expectation_ode
#check Lp.Arc.Fourier.LobeFamily.FirstContact.h_log
#check Lp.Arc.Fourier.LobeFamily.FirstContact.h₂_eq
#check Lp.Arc.Fourier.LobeFamily.FirstContact.h₂_integral
#check Lp.Arc.Fourier.LobeFamily.FirstContact.h₂_positive
#check Lp.Arc.Fourier.LobeFamily.FirstContact.logG_first
#check Lp.Arc.Fourier.LobeFamily.FirstContact.logG_second
#check Lp.Arc.Fourier.LobeFamily.FirstContact.mass_pos
#check Lp.Arc.Fourier.LobeFamily.FirstContact.numerator_int
#check Lp.Arc.Fourier.LobeFamily.FirstContact.on_first_lobe
#check Lp.Arc.Fourier.LobeFamily.FirstContact.positive_integrand
#check Lp.Arc.Fourier.LobeFamily.FirstContact.ratioG_deriv
#check Lp.Arc.Fourier.LobeFamily.FirstContact.scale_loss
#check Lp.Arc.Fourier.LobeFamily.FirstContact.scaledHazard
#check Lp.Arc.Fourier.LobeFamily.FirstContact.scaled_origin
#check Lp.Arc.Fourier.LobeFamily.FirstContact.scaling
#check Lp.Arc.Fourier.LobeFamily.FirstContact.weightedG
#check Lp.Arc.Fourier.LobeFamily.FirstContact.weightedG_derivatives
#check Lp.Arc.Fourier.LobeFamily.FirstContact.weightedG₁
#check Lp.Arc.Fourier.LobeFamily.FirstContact.weightedG₂
#check Lp.Arc.Fourier.LobeFamily.H
#check Lp.Arc.Fourier.LobeFamily.H_deriv
#check Lp.Arc.Fourier.LobeFamily.H_reflect
#check Lp.Arc.Fourier.LobeFamily.H_shape
#check Lp.Arc.Fourier.LobeFamily.H_signs
#check Lp.Arc.Fourier.LobeFamily.H₀
#check Lp.Arc.Fourier.LobeFamily.P_product
#check Lp.Arc.Fourier.LobeFamily.Shape.doubled_bound
#check Lp.Arc.Fourier.LobeFamily.arc_fourth
#check Lp.Arc.Fourier.LobeFamily.chi_deriv_D
#check Lp.Arc.Fourier.LobeFamily.chi_from_H
#check Lp.Arc.Fourier.LobeFamily.entireH_diff
#check Lp.Arc.Fourier.LobeFamily.entireH_eq
#check Lp.Arc.Fourier.LobeFamily.entireH_square
#check Lp.Arc.Fourier.LobeFamily.eta
#check Lp.Arc.Fourier.LobeFamily.eta_bounds
#check Lp.Arc.Fourier.LobeFamily.eta_moments
#check Lp.Arc.Fourier.LobeFamily.family5_ode
#check Lp.Arc.Fourier.LobeFamily.first_minimum
#check Lp.Arc.Fourier.LobeFamily.fourshape
#check Lp.Arc.Fourier.LobeFamily.hazard_origin
#check Lp.Arc.Fourier.LobeFamily.infinite_radius
#check Lp.Arc.Fourier.LobeFamily.jet_deriv
#check Lp.Arc.Fourier.LobeFamily.jet_iterated
#check Lp.Arc.Fourier.LobeFamily.jet_strict
#check Lp.Arc.Fourier.LobeFamily.jet_top_strict
#check Lp.Arc.Fourier.LobeFamily.law_density
#check Lp.Arc.Fourier.LobeFamily.law_eta
#check Lp.Arc.Fourier.LobeFamily.law_mean
#check Lp.Arc.Fourier.LobeFamily.lobeenvelope
#check Lp.Arc.Fourier.LobeFamily.manuscriptI_eq
#check Lp.Arc.Fourier.LobeFamily.manuscript_hazard
#check Lp.Arc.Fourier.LobeFamily.manuscript_potential
#check Lp.Arc.Fourier.LobeFamily.mean_origin
#check Lp.Arc.Fourier.LobeFamily.next_bound
#check Lp.Arc.Fourier.LobeFamily.origin_moment
#check Lp.Arc.Fourier.LobeFamily.poly_limit
#check Lp.Arc.Fourier.LobeFamily.power_lobe
#check Lp.Arc.Fourier.LobeFamily.probability
#check Lp.Arc.Fourier.LobeFamily.product_majorant
#check Lp.Arc.Fourier.LobeFamily.profile_hazard
#check Lp.Arc.Fourier.LobeFamily.rate_reciprocal
#check Lp.Arc.Fourier.LobeFamily.shape_statement
#check Lp.Arc.Fourier.LobeFamily.slope_first
#check Lp.Arc.Fourier.LobeFamily.slope_hazard
#check Lp.Arc.Fourier.LobeFamily.slope_zero_exists
#check Lp.Arc.Fourier.LobeFamily.tail_envelope
#check Lp.Arc.Fourier.LobeFamily.weighted5
#check Lp.Arc.Fourier.LobeFamily.weighted5_density
#check Lp.Arc.Fourier.LobeFamily.weighted5_expectation
#check Lp.Arc.Fourier.LobeFamily.weighted5_one
#check Lp.Arc.Fourier.PairWindow
#check Lp.Arc.Fourier.PairWindow.Q_formula
#check Lp.Arc.Fourier.PairWindow.ordered
#check Lp.Arc.Fourier.PairWindow.substitution
#check Lp.Arc.Fourier.PairWindow.t_density
#check Lp.Arc.Fourier.PairWindow.t_law
#check Lp.Arc.Fourier.PairWindow.weight_formula
#check Lp.Arc.Fourier.Quadratic.A₀
#check Lp.Arc.Fourier.Quadratic.B
#check Lp.Arc.Fourier.Quadratic.K_at_zero
#check Lp.Arc.Fourier.Quadratic.K_diff
#check Lp.Arc.Fourier.Quadratic.P
#check Lp.Arc.Fourier.Quadratic.P_deriv
#check Lp.Arc.Fourier.Quadratic.P_le
#check Lp.Arc.Fourier.Quadratic.Q
#check Lp.Arc.Fourier.Quadratic.Q_pos
#check Lp.Arc.Fourier.Quadratic.Q_strict
#check Lp.Arc.Fourier.Quadratic.R
#check Lp.Arc.Fourier.Quadratic.R_pos
#check Lp.Arc.Fourier.Quadratic.R_strict
#check Lp.Arc.Fourier.Quadratic.beta_pos
#check Lp.Arc.Fourier.Quadratic.curvature_exp
#check Lp.Arc.Fourier.Quadratic.curvature_exp_closed
#check Lp.Arc.Fourier.Quadratic.curvature_tangent_closed
#check Lp.Arc.Fourier.Quadratic.factor_ratios
#check Lp.Arc.Fourier.Quadratic.four_roots
#check Lp.Arc.Fourier.Quadratic.gradient_monotone
#check Lp.Arc.Fourier.Quadratic.inverse_lobe_quadratic
#check Lp.Arc.Fourier.Quadratic.lens_quadratic
#check Lp.Arc.Fourier.Quadratic.logRatio
#check Lp.Arc.Fourier.Quadratic.logRatio_convex
#check Lp.Arc.Fourier.Quadratic.logRatio_right
#check Lp.Arc.Fourier.Quadratic.poly_strict
#check Lp.Arc.Fourier.Quadratic.speed_lower
#check Lp.Arc.Fourier.Quadratic.split_factor
#check Lp.Arc.Fourier.Quadratic.weighted_exponential
#check Lp.Arc.Fourier.Root.First.before
#check Lp.Arc.Fourier.Root.First.lower
#check Lp.Arc.Fourier.Root.First.minimal
#check Lp.Arc.Fourier.Root.First.minimum
#check Lp.Arc.Fourier.Root.First.square
#check Lp.Arc.Fourier.Root.First.tangent
#check Lp.Arc.Fourier.Root.exists_first
#check Lp.Arc.Fourier.Root.sinc_critical_value
#check Lp.Arc.Fourier.Scale.Equation.differential
#check Lp.Arc.Fourier.Scale.Equation.parts_identity
#check Lp.Arc.Fourier.Scale.Equation.parts_value
#check Lp.Arc.Fourier.Scale.Equation.star_bound
#check Lp.Arc.Fourier.Scale.Equation.star_bound_closed
#check Lp.Arc.Fourier.Scale.Equation.star_cont_sq
#check Lp.Arc.Fourier.Scale.Equation.star_deriv
#check Lp.Arc.Fourier.Scale.Equation.star_deriv_closed
#check Lp.Arc.Fourier.Scale.Equation.star_residual
#check Lp.Arc.Fourier.Scale.Equation.star_second
#check Lp.Arc.Fourier.Scale.Equation.star_second_closed
#check Lp.Arc.Fourier.Scale.Equation.tangent_bound
#check Lp.Arc.Fourier.Scale.Zstar
#check Lp.Arc.Fourier.Scale.boundary_bigO
#check Lp.Arc.Fourier.Scale.mix_square_lower
#check Lp.Arc.Fourier.Scale.omega_log_derivative
#check Lp.Arc.Fourier.Scale.parts
#check Lp.Arc.Fourier.Scale.parts_equal
#check Lp.Arc.Fourier.Scale.scaleGap
#check Lp.Arc.Fourier.Scale.wLaw
#check Lp.Arc.Fourier.Scale.wLaw_eq
#check Lp.Arc.Fourier.Scale.w_first
#check Lp.Arc.Fourier.Scale.w_mean_compare
#check Lp.Arc.Fourier.Scale.w_mono
#check Lp.Arc.Fourier.Scale.w_second
#check Lp.Arc.Fourier.Scale.w_strict
#check Lp.Arc.Fourier.Shape.chord
#check Lp.Arc.Fourier.Sturm.Regular
#check Lp.Arc.Fourier.Sturm.Regular.equation
#check Lp.Arc.Fourier.Sturm.Regular.interior
#check Lp.Arc.Fourier.Sturm.Regular.limit
#check Lp.Arc.Fourier.Sturm.dz3
#check Lp.Arc.Fourier.Sturm.dz5
#check Lp.Arc.Fourier.Sturm.flux3
#check Lp.Arc.Fourier.Sturm.flux5
#check Lp.Arc.Fourier.Sturm.homogeneous3
#check Lp.Arc.Fourier.Sturm.homogeneous5
#check Lp.Arc.Fourier.Sturm.normalized
#check Lp.Arc.Fourier.Sturm.normalized_ratio
#check Lp.Arc.Fourier.Sturm.radialSlope
#check Lp.Arc.Fourier.Sturm.regular_five
#check Lp.Arc.Fourier.Sturm.regular_three
#check Lp.Arc.Fourier.Sturm.small_g
#check Lp.Arc.Fourier.Sturm.small_sine
#check Lp.Arc.Fourier.Sturm.z3
#check Lp.Arc.Fourier.Sturm.z5
#check Lp.Arc.Fourier.Sturm.z5_at_origin
#check Lp.Arc.Fourier.Sturm.z5_sinc
#check Lp.Arc.Fourier.TailFactor.E_decreasing
#check Lp.Arc.Fourier.TailFactor.F_continuous
#check Lp.Arc.Fourier.TailFactor.F_formula
#check Lp.Arc.Fourier.TailFactor.F_half
#check Lp.Arc.Fourier.TailFactor.F_strict
#check Lp.Arc.Fourier.TailFactor.F_third
#check Lp.Arc.Fourier.TailFactor.F_zero
#check Lp.Arc.Fourier.TailFactor.T
#check Lp.Arc.Fourier.TailFactor.T_decreasing
#check Lp.Arc.Fourier.TailFactor.T_eight_ninths
#check Lp.Arc.Fourier.TailFactor.T_five_sixths
#check Lp.Arc.Fourier.TailFactor.T_one
#check Lp.Arc.Fourier.TailFactor.T_repr
#check Lp.Arc.Fourier.TailFactor.coth_bound
#check Lp.Arc.Fourier.TailFactor.fourthRoot_convex
#check Lp.Arc.Fourier.TailFactor.fourthRoot_quarter
#check Lp.Arc.Fourier.TailFactor.fourthRoot_secant
#check Lp.Arc.Fourier.TailFactor.log_bound_exact
#check Lp.Arc.Fourier.TailFactor.manuscriptF
#check Lp.Arc.Fourier.TailFactor.sinh_exp
#check Lp.Arc.Fourier.TailFactor.two_geom
#check Lp.Arc.Fourier.U
#check Lp.Arc.Fourier.U_normalized
#check Lp.Arc.Fourier.Window.first_zero_bounds
#check Lp.Arc.Fourier.Window.gap_bounds
#check Lp.Arc.Fourier.Window.gap_precise
#check Lp.Arc.Fourier.Window.paired_window
#check Lp.Arc.Fourier.Window.r₀_slope
#check Lp.Arc.Fourier.Window.slope_strict_fraction
#check Lp.Arc.Fourier.Window.slope_strict_polynomial
#check Lp.Arc.Fourier.Y
#check Lp.Arc.Fourier.ZeroBounds.mgf
#check Lp.Arc.Fourier.ZeroBounds.pair
#check Lp.Arc.Fourier.angle_interval
#check Lp.Arc.Fourier.beta_centered
#check Lp.Arc.Fourier.boundary_of_radius
#check Lp.Arc.Fourier.bracket_decreasing
#check Lp.Arc.Fourier.bracket_strict
#check Lp.Arc.Fourier.centerBound_le
#check Lp.Arc.Fourier.centered_identity
#check Lp.Arc.Fourier.centered_second
#check Lp.Arc.Fourier.chi_beyond
#check Lp.Arc.Fourier.chi_cap
#check Lp.Arc.Fourier.chi_lower
#check Lp.Arc.Fourier.chi_mul_bound
#check Lp.Arc.Fourier.chi_mul_deriv
#check Lp.Arc.Fourier.chi_mul_deriv_le
#check Lp.Arc.Fourier.chi_mul_lipschitz
#check Lp.Arc.Fourier.chi_oscillation
#check Lp.Arc.Fourier.chi_sinc
#check Lp.Arc.Fourier.chordError
#check Lp.Arc.Fourier.chordError_decreasing
#check Lp.Arc.Fourier.chordError_step
#check Lp.Arc.Fourier.comparisonExt_cont
#check Lp.Arc.Fourier.comparisonExt_deriv
#check Lp.Arc.Fourier.comparison_lower
#check Lp.Arc.Fourier.comparison_lower_n
#check Lp.Arc.Fourier.comparison_quadratic
#check Lp.Arc.Fourier.comparison_upper
#check Lp.Arc.Fourier.complexChi_analytic
#check Lp.Arc.Fourier.complexChi_even
#check Lp.Arc.Fourier.curvature
#check Lp.Arc.Fourier.curvature_deriv
#check Lp.Arc.Fourier.curvature_deriv_closed
#check Lp.Arc.Fourier.curvature_deriv_full
#check Lp.Arc.Fourier.curvature_identity
#check Lp.Arc.Fourier.curvature_identity_closed
#check Lp.Arc.Fourier.curvature_range_exact
#check Lp.Arc.Fourier.curve_deriv
#check Lp.Arc.Fourier.curve_strict
#check Lp.Arc.Fourier.decay
#check Lp.Arc.Fourier.density_crossing
#check Lp.Arc.Fourier.density_tail_order
#check Lp.Arc.Fourier.diagonalMain
#check Lp.Arc.Fourier.direction3_uniform
#check Lp.Arc.Fourier.direction_avg
#check Lp.Arc.Fourier.ell
#check Lp.Arc.Fourier.ell_last_strict
#check Lp.Arc.Fourier.endpoint_bound
#check Lp.Arc.Fourier.endpoint_nonneg
#check Lp.Arc.Fourier.energy
#check Lp.Arc.Fourier.energy_left
#check Lp.Arc.Fourier.energy_left_strict
#check Lp.Arc.Fourier.envelope_integral
#check Lp.Arc.Fourier.envelope_low
#check Lp.Arc.Fourier.envelope_of_boundary
#check Lp.Arc.Fourier.even_remainder
#check Lp.Arc.Fourier.exact_majorant
#check Lp.Arc.Fourier.exact_shape
#check Lp.Arc.Fourier.expectation
#check Lp.Arc.Fourier.expectation_one
#check Lp.Arc.Fourier.expo_bound
#check Lp.Arc.Fourier.expo_holder
#check Lp.Arc.Fourier.exponential_moment
#check Lp.Arc.Fourier.first_data
#check Lp.Arc.Fourier.first_lobe_decay
#check Lp.Arc.Fourier.first_piece_bound
#check Lp.Arc.Fourier.first_radius_bound
#check Lp.Arc.Fourier.first_radius_epsilon
#check Lp.Arc.Fourier.first_radius_gt_one
#check Lp.Arc.Fourier.first_radius_pi
#check Lp.Arc.Fourier.first_ratio
#check Lp.Arc.Fourier.first_zero
#check Lp.Arc.Fourier.forty_nine_fortieths
#check Lp.Arc.Fourier.fourzeros
#check Lp.Arc.Fourier.full_chord
#check Lp.Arc.Fourier.gammaMean
#check Lp.Arc.Fourier.gammaMonomial
#check Lp.Arc.Fourier.gammaMonomial_int
#check Lp.Arc.Fourier.gammaMonomial_succ
#check Lp.Arc.Fourier.gammaMonomial_value
#check Lp.Arc.Fourier.gammaMonomial_zero
#check Lp.Arc.Fourier.gamma_layer
#check Lp.Arc.Fourier.gamma_moments
#check Lp.Arc.Fourier.hazard_deriv
#check Lp.Arc.Fourier.hazard_first_contact
#check Lp.Arc.Fourier.hazard_mono
#check Lp.Arc.Fourier.hazard_power_mean
#check Lp.Arc.Fourier.hazard_refined
#check Lp.Arc.Fourier.height_bound
#check Lp.Arc.Fourier.high_error
#check Lp.Arc.Fourier.iconvex
#check Lp.Arc.Fourier.iconvex_interval
#check Lp.Arc.Fourier.intermediatePower
#check Lp.Arc.Fourier.interpolate
#check Lp.Arc.Fourier.interpolate_area
#check Lp.Arc.Fourier.interpolate_given
#check Lp.Arc.Fourier.interpolate_section
#check Lp.Arc.Fourier.invLobe
#check Lp.Arc.Fourier.invLobe_deriv
#check Lp.Arc.Fourier.invWeight
#check Lp.Arc.Fourier.inverse_hazard
#check Lp.Arc.Fourier.inverse_lobe_cubic
#check Lp.Arc.Fourier.inversion
#check Lp.Arc.Fourier.k_range
#check Lp.Arc.Fourier.lam
#check Lp.Arc.Fourier.lam_strict
#check Lp.Arc.Fourier.laplace
#check Lp.Arc.Fourier.layerDiff_bound
#check Lp.Arc.Fourier.lensRatio
#check Lp.Arc.Fourier.lens_cubic
#check Lp.Arc.Fourier.lens_gamma
#check Lp.Arc.Fourier.logPhi_bound
#check Lp.Arc.Fourier.logPhi_deriv
#check Lp.Arc.Fourier.logPhi_square
#check Lp.Arc.Fourier.log_tilt_concave
#check Lp.Arc.Fourier.main_error
#check Lp.Arc.Fourier.main_identity
#check Lp.Arc.Fourier.main_quadratic
#check Lp.Arc.Fourier.mainpart
#check Lp.Arc.Fourier.mainpart_lower
#check Lp.Arc.Fourier.major_left
#check Lp.Arc.Fourier.major_right
#check Lp.Arc.Fourier.manuscriptPhi
#check Lp.Arc.Fourier.manuscriptPhi_deriv
#check Lp.Arc.Fourier.manuscriptPsi_anti
#check Lp.Arc.Fourier.manuscriptPsi_eq
#check Lp.Arc.Fourier.manuscriptPsi_pos
#check Lp.Arc.Fourier.manuscript_chord
#check Lp.Arc.Fourier.manuscript_estimates
#check Lp.Arc.Fourier.manuscript_mgf
#check Lp.Arc.Fourier.mgfBound
#check Lp.Arc.Fourier.mgf_of_window
#check Lp.Arc.Fourier.mix_fourth
#check Lp.Arc.Fourier.mix_order
#check Lp.Arc.Fourier.mix_ratio
#check Lp.Arc.Fourier.mixed_chi
#check Lp.Arc.Fourier.momentRatio_mono
#check Lp.Arc.Fourier.omegaS
#check Lp.Arc.Fourier.one_uncancelled
#check Lp.Arc.Fourier.paired_cosh_average
#check Lp.Arc.Fourier.paired_sinh_bound
#check Lp.Arc.Fourier.pairing_conditions
#check Lp.Arc.Fourier.pointwise_major
#check Lp.Arc.Fourier.potential_convex
#check Lp.Arc.Fourier.potential_repr
#check Lp.Arc.Fourier.power_quadratic
#check Lp.Arc.Fourier.power_to_three
#check Lp.Arc.Fourier.precise_pair
#check Lp.Arc.Fourier.prefactor_decreasing
#check Lp.Arc.Fourier.prefactor_sq
#check Lp.Arc.Fourier.prefactor_strict
#check Lp.Arc.Fourier.profileSlope_pos
#check Lp.Arc.Fourier.profileSlope_zero
#check Lp.Arc.Fourier.profile_decreases_to_D
#check Lp.Arc.Fourier.profile_power_lower
#check Lp.Arc.Fourier.profile_radius_identity
#check Lp.Arc.Fourier.profile_reflect
#check Lp.Arc.Fourier.psiLobe_anti
#check Lp.Arc.Fourier.radialSinc_spatial
#check Lp.Arc.Fourier.radial_beta_sinc
#check Lp.Arc.Fourier.radial_characteristic
#check Lp.Arc.Fourier.radial_density
#check Lp.Arc.Fourier.radial_projection_sinc
#check Lp.Arc.Fourier.radius_beyond
#check Lp.Arc.Fourier.radius_chain
#check Lp.Arc.Fourier.radius_width
#check Lp.Arc.Fourier.ratio
#check Lp.Arc.Fourier.reverse_chebyshev_integral
#check Lp.Arc.Fourier.right_expectation
#check Lp.Arc.Fourier.scaledInv
#check Lp.Arc.Fourier.scaledInv_lt
#check Lp.Arc.Fourier.scaled_density
#check Lp.Arc.Fourier.second_ratio
#check Lp.Arc.Fourier.section_interior
#check Lp.Arc.Fourier.sinc_beta_expectation
#check Lp.Arc.Fourier.sinc₀_lower
#check Lp.Arc.Fourier.slopeRate_mono
#check Lp.Arc.Fourier.slopeRate_strict_first
#check Lp.Arc.Fourier.slope_first_bound
#check Lp.Arc.Fourier.slope_positive_inverse
#check Lp.Arc.Fourier.slope_root_bound
#check Lp.Arc.Fourier.speed_deriv
#check Lp.Arc.Fourier.split
#check Lp.Arc.Fourier.standard_zero_C
#check Lp.Arc.Fourier.standard_zero_bound
#check Lp.Arc.Fourier.standardized_radius
#check Lp.Arc.Fourier.tailData
#check Lp.Arc.Fourier.tailFreq
#check Lp.Arc.Fourier.tailGap
#check Lp.Arc.Fourier.tailQ
#check Lp.Arc.Fourier.tailWeight
#check Lp.Arc.Fourier.tail_after_first_piece
#check Lp.Arc.Fourier.tail_at_cut
#check Lp.Arc.Fourier.tail_integral_bound
#check Lp.Arc.Fourier.tail_one
#check Lp.Arc.Fourier.tail_prefactor
#check Lp.Arc.Fourier.tail_ratio_integral
#check Lp.Arc.Fourier.tail_small
#check Lp.Arc.Fourier.tailsmall
#check Lp.Arc.Fourier.tailuniform
#check Lp.Arc.Fourier.theta_moment
#check Lp.Arc.Fourier.theta_range
#check Lp.Arc.Fourier.tilt_nonneg
#check Lp.Arc.Fourier.tiltedSinc_radius
#check Lp.Arc.Fourier.uniform_of_tail
#check Lp.Arc.Fourier.uniformdiag
#check Lp.Arc.Fourier.weight_inv
#check Lp.Arc.Fourier.weight_inv_quotient
#check Lp.Arc.Fourier.weight_normalized
#check Lp.Arc.Fourier.weight_unique
#check Lp.Arc.Fourier.widthD
#check Lp.Arc.Fourier.widthD_deriv
#check Lp.Arc.IntegralData
#check Lp.Arc.OverlapData.critical
#check Lp.Arc.OverlapData.ratio
#check Lp.Arc.SignBand
#check Lp.Arc.arc_continuous
#check Lp.Arc.arc_coordinates
#check Lp.Arc.arc_split
#check Lp.Arc.area_minimum
#check Lp.Arc.budget
#check Lp.Arc.cont_by_density
#check Lp.Arc.coord
#check Lp.Arc.coord_strictAnti
#check Lp.Arc.criticalMinimum
#check Lp.Arc.critical_from_sign
#check Lp.Arc.critical_iff_sqrt
#check Lp.Arc.critical_of_interval
#check Lp.Arc.critical_of_positive_interval
#check Lp.Arc.critical_with_open_interval
#check Lp.Arc.density
#check Lp.Arc.diagonal_stationary
#check Lp.Arc.differentiate_weighted
#check Lp.Arc.dim_three_strict
#check Lp.Arc.endpoint_after_minima
#check Lp.Arc.endpoint_max
#check Lp.Arc.fourth
#check Lp.Arc.fourth_convex
#check Lp.Arc.fourth_interpolates
#check Lp.Arc.fourth_open
#check Lp.Arc.fourth_residual
#check Lp.Arc.fourth_sign
#check Lp.Arc.fourth_strictAnti
#check Lp.Arc.great_circle
#check Lp.Arc.great_circle_iff
#check Lp.Arc.high_dim
#check Lp.Arc.kernel
#check Lp.Arc.left_interval
#check Lp.Arc.moment
#check Lp.Arc.no_min
#check Lp.Arc.normalized_minimum
#check Lp.Arc.onset_lt_half
#check Lp.Arc.original_positive
#check Lp.Arc.positive_interval
#check Lp.Arc.positive_interval_exact
#check Lp.Arc.positive_nonempty_bounded
#check Lp.Arc.positive_ordConnected
#check Lp.Arc.positive_squared_diff
#check Lp.Arc.positive_witness
#check Lp.Arc.right_interval
#check Lp.Arc.sign_interval
#check Lp.Arc.squares_diff
#check Lp.Arc.stationary
#check Lp.Arc.strict_minimum_of_second
#check Lp.Arc.tail_chord
#check Lp.Arc.tail_chord_iff
#check Lp.Arc.three_critical
#check Lp.Arc.three_excludes_endpoint_max
#check Lp.Arc.three_interior_original
#check Lp.Arc.three_signcondition
#check Lp.Arc.transfer_zero
#check Lp.Arc.two_chords
#check Lp.Arc.uniform_z_derivative
#check Lp.Arc.velocity_sum
#check Lp.Arc.weight
#check Lp.Arc.weight_spec
#check Lp.Arc.weighted
#check Lp.Arc.zero_moment
#check Lp.Bounds.B
#check Lp.Bounds.B_strict
#check Lp.Bounds.S
#check Lp.Bounds.UniqueMaximum
#check Lp.Bounds.UniqueMaximum.bound
#check Lp.Bounds.at_most_one
#check Lp.Bounds.compare_threshold
#check Lp.Bounds.cutoff_by_series
#check Lp.Bounds.derivative_margin
#check Lp.Bounds.euler_bound_exact
#check Lp.Bounds.euler_term_lambda
#check Lp.Bounds.improve_origin
#check Lp.Bounds.improve_origin_interval
#check Lp.Bounds.lambdaTerm
#check Lp.Bounds.lambdaTerm_strict
#check Lp.Bounds.lambda_by_series
#check Lp.Bounds.lambda_margin
#check Lp.Bounds.log_rate_cutoff
#check Lp.Bounds.log_two_lower
#check Lp.Bounds.log_two_odd
#check Lp.Bounds.low_intervals
#check Lp.Bounds.low_values
#check Lp.Bounds.neg_log_bound
#check Lp.Bounds.pair_deriv_negative
#check Lp.Bounds.seriesBound
#check Lp.Bounds.series_constants
#check Lp.Bounds.series_sum
#check Lp.Bounds.sharp_constants
#check Lp.Bounds.strictAnti_log_rate
#check Lp.Bounds.summand
#check Lp.Bounds.telescope_one
#check Lp.Bounds.telescope_tail
#check Lp.C_origin
#check Lp.Cited.BallCubeMaximal
#check Lp.Cited.BrazitikosEskenazisConcavity
#check Lp.Cited.CaetanoBarthe
#check Lp.Cited.Fractional.H
#check Lp.Cited.Fractional.H_deriv
#check Lp.Cited.Fractional.P
#check Lp.Cited.Fractional.P_bound
#check Lp.Cited.Fractional.P_deriv
#check Lp.Cited.Fractional.P_limit
#check Lp.Cited.Fractional.P_mix
#check Lp.Cited.Fractional.P_zero
#check Lp.Cited.Fractional.h
#check Lp.Cited.Fractional.h_lim
#check Lp.Cited.Fractional.h_pos
#check Lp.Cited.Fractional.kernel
#check Lp.Cited.Fractional.offset
#check Lp.Cited.Fractional.outer_mix
#check Lp.Cited.Fractional.quotient
#check Lp.Cited.MeyerPajor
#check Lp.Cited.Mix
#check Lp.Cited.Mix.const
#check Lp.Cited.Mix.exp_of
#check Lp.Cited.Mix.mul
#check Lp.Cited.Mix.mul_base
#check Lp.Cited.Mix.pow
#check Lp.Cited.Mix.regular
#check Lp.Cited.MomentBlocks.approx
#check Lp.Cited.MomentBlocks.approx_convex
#check Lp.Cited.MomentBlocks.approx_eq
#check Lp.Cited.MomentBlocks.approx_limit
#check Lp.Cited.MomentBlocks.block
#check Lp.Cited.MomentBlocks.block_convex
#check Lp.Cited.MomentBlocks.block_deriv
#check Lp.Cited.MomentBlocks.block_second
#check Lp.Cited.MomentBlocks.curvature
#check Lp.Cited.MomentBlocks.grouped
#check Lp.Cited.MomentBlocks.grouped_convex
#check Lp.Cited.MomentBlocks.grouped_step
#check Lp.Cited.MomentBlocks.index
#check Lp.Cited.MomentBlocks.ratio_convex
#check Lp.Cited.MomentBlocks.ratio_pos
#check Lp.Cited.MomentBlocks.segment
#check Lp.Cited.MomentBlocks.segment_step
#check Lp.Cited.MomentBlocks.slope
#check Lp.Cited.MomentBlocks.tangent
#check Lp.Cited.MomentBlocks.term
#check Lp.Cited.MomentBlocks.term_eq
#check Lp.Cited.MomentBlocks.term_limit
#check Lp.Cited.Slab.Bound
#check Lp.Cited.Slab.Good
#check Lp.Cited.Slab.adjust
#check Lp.Cited.Slab.gaussian_mass
#check Lp.Cited.Slab.gi
#check Lp.Cited.Slab.good_limit
#check Lp.Cited.Slab.integrable
#check Lp.Cited.Slab.mass
#check Lp.Cited.Slab.mass_lim
#check Lp.Cited.Slab.products
#check Lp.Cited.Slab.section_limit
#check Lp.Cited.Slab.slabKernel
#check Lp.Cited.Slab.slabScaled
#check Lp.Cited.Slab.slab_at_zero
#check Lp.Cited.Slab.slab_bound
#check Lp.Cited.Slab.slab_change
#check Lp.Cited.Slab.slab_cont
#check Lp.Cited.Slab.slab_fixed
#check Lp.Cited.Slab.slab_kernel_int
#check Lp.Cited.Slab.slab_norm_le
#check Lp.Cited.Slab.slab_radial
#check Lp.Cited.Slab.weight
#check Lp.Cited.Slab.weight_bound
#check Lp.Cited.ball_cube_maximal
#check Lp.Cited.brazitikos_eskenazis_concavity
#check Lp.Cited.caetano_barthe
#check Lp.Cited.coordinate_comparison
#check Lp.Cited.coordinate_maximal
#check Lp.Cited.coordinate_plane_iff
#check Lp.Cited.coordinate_slab
#check Lp.Cited.euclidean_section_volume_eq
#check Lp.Cited.euclidean_sections_congruent
#check Lp.Cited.gauss_compare
#check Lp.Cited.meyer_pajor
#check Lp.Cited.theta_decreasing
#check Lp.CrossingHyp.lt_one
#check Lp.Curv.wt_int
#check Lp.Density.W_convolution_deriv
#check Lp.Density.W_normalized_deriv
#check Lp.Density.W_sum_deriv
#check Lp.Density.W_test_deriv
#check Lp.Density.Z_section
#check Lp.Density.Z_volume
#check Lp.Density.convD
#check Lp.Density.convD_cont
#check Lp.Density.convD_shift
#check Lp.Density.diag_inner
#check Lp.Density.diag_plane
#check Lp.Density.diag_prefix_plane
#check Lp.Density.diag_unit
#check Lp.Density.dotG_test
#check Lp.Density.local_bounds
#check Lp.Density.local_conv_bound
#check Lp.Density.prof_cont
#check Lp.Density.profile_hasDerivAt
#check Lp.Density.profile_succ
#check Lp.Density.profile_zero
#check Lp.Density.test_positive
#check Lp.Diagonal.MomentData.positive
#check Lp.Diagonal.chord
#check Lp.Diagonal.convex_sign
#check Lp.Diagonal.dg_formula
#check Lp.Diagonal.dg_zero_moment
#check Lp.Diagonal.local_gaussian
#check Lp.Diagonal.log_density_identity
#check Lp.Diagonal.score_convex
#check Lp.Diagonal.score_zeros
#check Lp.Diagonal.standard_eq
#check Lp.Eligible.split
#check Lp.FourierTail.W_convolution
#check Lp.FourierTail.chi_L1
#check Lp.FourierTail.chi_expectation
#check Lp.FourierTail.chi_second_bound
#check Lp.FourierTail.chi_second_formula
#check Lp.FourierTail.convolution_inversion
#check Lp.FourierTail.density_scaled
#check Lp.FourierTail.dg2
#check Lp.FourierTail.diagonal_inversion
#check Lp.FourierTail.diagonal_marginal
#check Lp.FourierTail.int_g2
#check Lp.FourierTail.inversion_unit
#check Lp.FourierTail.marginal_scaled
#check Lp.FourierTail.normalized_by_density
#check Lp.FourierTail.origin_density
#check Lp.FourierTail.productChi_L1
#check Lp.FourierTail.real_inversion_all
#check Lp.FourierTail.second_derivative_integrable
#check Lp.FourierTail.standard_density
#check Lp.FourierTail.standard_law
#check Lp.FourierTail.standard_moment
#check Lp.FourierTail.standard_scale
#check Lp.FourierTail.variance_formula
#check Lp.Introduction.A_C1_squared
#check Lp.Introduction.arc_bound_area
#check Lp.Introduction.arc_bound_from
#check Lp.Introduction.arc_local_area
#check Lp.Introduction.comparison_except_one
#check Lp.Introduction.comparison_except_one_of
#check Lp.Introduction.consequences_of
#check Lp.Introduction.diagonal_asymptotic
#check Lp.Introduction.diagonal_limit
#check Lp.Introduction.diagonal_threshold
#check Lp.Introduction.dimension_free
#check Lp.Introduction.dimension_free_le
#check Lp.Introduction.eventual_strict_improvement
#check Lp.Introduction.eventual_unique
#check Lp.Introduction.finite_attained_limit
#check Lp.Introduction.finite_maximum
#check Lp.Introduction.konig
#check Lp.Introduction.maximalVolume
#check Lp.Introduction.normalized_pair_value
#check Lp.Introduction.padding_exists
#check Lp.Introduction.pair_all_iff
#check Lp.Introduction.planar_formula
#check Lp.Introduction.sharp
#check Lp.Introduction.undecided
#check Lp.Introduction.universal_pair_threshold
#check Lp.Layers.LocalArea.A_joint
#check Lp.Layers.LocalArea.DF_bound
#check Lp.Layers.LocalArea.DF_spec
#check Lp.Layers.LocalArea.J_C1
#check Lp.Layers.LocalArea.J_deriv
#check Lp.Layers.LocalArea.J_joint
#check Lp.Layers.LocalArea.coords_C1
#check Lp.Layers.LocalArea.gaussian_control
#check Lp.Layers.LocalArea.has_pivot
#check Lp.Layers.LocalArea.scale_bound
#check Lp.Layers.LocalArea.section_C1
#check Lp.Layers.LocalArea.sphere_continuous
#check Lp.Layers.LocalArea.weighted_int
#check Lp.Layers.axis_density
#check Lp.Layers.axis_volume
#check Lp.Layers.c
#check Lp.Layers.c_pos
#check Lp.Layers.chart_integral
#check Lp.Layers.d
#check Lp.Layers.density_continuous
#check Lp.Layers.density_identity
#check Lp.Layers.density_positive
#check Lp.Layers.density_scale
#check Lp.Layers.dot_meas
#check Lp.Layers.event_density
#check Lp.Layers.f
#check Lp.Layers.f_deriv
#check Lp.Layers.f_even
#check Lp.Layers.f_pos
#check Lp.Layers.firstAxis
#check Lp.Layers.inserted_smooth
#check Lp.Layers.offset_remainder
#check Lp.Layers.pair_kernel
#check Lp.Layers.plus_abs
#check Lp.Layers.prelim_density
#check Lp.Layers.prepared_radial
#check Lp.Layers.prepared_ramp
#check Lp.Layers.remainder
#check Lp.Layers.remainder_cons_density
#check Lp.Layers.remainder_prob
#check Lp.Layers.section_density
#check Lp.Layers.shift_event
#check Lp.Layers.tensor
#check Lp.Layers.tensor_meas
#check Lp.Layers.tensor_pos
#check Lp.Layers.triple_kernel
#check Lp.Low.AllDim.Conv
#check Lp.Low.AllDim.D_normalized
#check Lp.Low.AllDim.F_binomial
#check Lp.Low.AllDim.F_step
#check Lp.Low.AllDim.L_integral
#check Lp.Low.AllDim.L_jensen
#check Lp.Low.AllDim.L_one_exact
#check Lp.Low.AllDim.L_ratio
#check Lp.Low.AllDim.U
#check Lp.Low.AllDim.U_eq
#check Lp.Low.AllDim.U_measurable
#check Lp.Low.AllDim.U_power
#check Lp.Low.AllDim.U_raw_moment
#check Lp.Low.AllDim.U_reflected_integral
#check Lp.Low.AllDim.U_reflection
#check Lp.Low.AllDim.U_reversed
#check Lp.Low.AllDim.binomial_expectation
#check Lp.Low.AllDim.box_ray_expansion
#check Lp.Low.AllDim.box_step
#check Lp.Low.AllDim.collapse
#check Lp.Low.AllDim.conv_cut
#check Lp.Low.AllDim.finite_jensen
#check Lp.Low.AllDim.finite_simplex
#check Lp.Low.AllDim.first_box
#check Lp.Low.AllDim.jensen_shifted
#check Lp.Low.AllDim.joint_integrable
#check Lp.Low.AllDim.joint_slice
#check Lp.Low.AllDim.middle
#check Lp.Low.AllDim.nested_simplex
#check Lp.Low.AllDim.normalized_cut
#check Lp.Low.AllDim.normalized_ratio
#check Lp.Low.AllDim.original_ratio
#check Lp.Low.AllDim.pair_reflected
#check Lp.Low.AllDim.power_growth
#check Lp.Low.AllDim.pref_product
#check Lp.Low.AllDim.radius_ratio
#check Lp.Low.AllDim.ratio_det
#check Lp.Low.AllDim.ratio_differential
#check Lp.Low.AllDim.ratio_image
#check Lp.Low.AllDim.ratio_injective
#check Lp.Low.AllDim.ratio_substitution
#check Lp.Low.AllDim.ratios_after_time
#check Lp.Low.AllDim.raw_formula
#check Lp.Low.AllDim.raw_ray
#check Lp.Low.AllDim.ray_box
#check Lp.Low.AllDim.ray_convolution
#check Lp.Low.AllDim.reversal
#check Lp.Low.AllDim.reversal_preserves
#check Lp.Low.AllDim.sample_density
#check Lp.Low.AllDim.sample_formula
#check Lp.Low.AllDim.sample_integral
#check Lp.Low.AllDim.sample_signed
#check Lp.Low.AllDim.samples
#check Lp.Low.AllDim.scaledSum
#check Lp.Low.AllDim.scaledSum_raw
#check Lp.Low.AllDim.signedSum
#check Lp.Low.AllDim.signedSum_step
#check Lp.Low.AllDim.signed_even
#check Lp.Low.AllDim.signed_expansion
#check Lp.Low.AllDim.signed_flip
#check Lp.Low.AllDim.signed_odd
#check Lp.Low.AllDim.simplex_open
#check Lp.Low.AllDim.time_moment
#check Lp.Low.AllDim.translated_closed
#check Lp.Low.Cubic.L2_triangle
#check Lp.Low.Cubic.L3_ge_L2
#check Lp.Low.Cubic.cubic_upper
#check Lp.Low.Cubic.delta
#check Lp.Low.Cubic.l2_pair
#check Lp.Low.Cubic.l2_tail
#check Lp.Low.Cubic.lower_eval
#check Lp.Low.Cubic.norm_power
#check Lp.Low.Cubic.pairs
#check Lp.Low.Cubic.rms_lower
#check Lp.Low.Cubic.root_bounds
#check Lp.Low.Cubic.root_lower
#check Lp.Low.Cubic.signed_cs
#check Lp.Low.Cubic.signed_pair
#check Lp.Low.Cubic.symmetric_shift
#check Lp.Low.Cubic.truncated_shift
#check Lp.Low.Cubic.upper_eval
#check Lp.Low.D
#check Lp.Low.DY_bounds
#check Lp.Low.DY_first
#check Lp.Low.DY_formula
#check Lp.Low.DY_second
#check Lp.Low.D_lower_near
#check Lp.Low.D_raw
#check Lp.Low.Dmass
#check Lp.Low.Dmean
#check Lp.Low.Dmoments
#check Lp.Low.Dweight
#check Lp.Low.F3
#check Lp.Low.F4
#check Lp.Low.F5
#check Lp.Low.F_left4
#check Lp.Low.F_left5
#check Lp.Low.F_right4
#check Lp.Low.F_right5
#check Lp.Low.L
#check Lp.Low.L3_mono
#check Lp.Low.L4_dirichlet
#check Lp.Low.L5_dirichlet
#check Lp.Low.L_expectation
#check Lp.Low.L_nonneg
#check Lp.Low.L_order
#check Lp.Low.R
#check Lp.Low.R_centered
#check Lp.Low.R_moment
#check Lp.Low.R_poly
#check Lp.Low.R_power_int
#check Lp.Low.Sample.L_zero
#check Lp.Low.Sample.U_abs_moment
#check Lp.Low.Sample.U_complement
#check Lp.Low.Sample.U_middle
#check Lp.Low.Sample.U_middle_four
#check Lp.Low.Sample.U_paired
#check Lp.Low.Sample.U_poly
#check Lp.Low.Sample.V3_expectation
#check Lp.Low.Sample.Y
#check Lp.Low.Sample.Y_centered
#check Lp.Low.Sample.Y_moment
#check Lp.Low.Sample.coordinate_moment
#check Lp.Low.Sample.moment2
#check Lp.Low.Sample.moment3
#check Lp.Low.Sample.moment4
#check Lp.Low.Sample.sample_mean
#check Lp.Low.U_step
#check Lp.Low.V3_eq
#check Lp.Low.Y
#check Lp.Low.box_mixture
#check Lp.Low.centered_all
#check Lp.Low.centered_linear
#check Lp.Low.centered_n
#check Lp.Low.centered_poly_law
#check Lp.Low.compare_integrals
#check Lp.Low.conditional
#check Lp.Low.conditional_mono
#check Lp.Low.correction_interval
#check Lp.Low.corrections_lower
#check Lp.Low.corrections_upper
#check Lp.Low.cut
#check Lp.Low.d
#check Lp.Low.d_moment
#check Lp.Low.dpow_bounds
#check Lp.Low.exp_comp
#check Lp.Low.exp_integral
#check Lp.Low.exp_power_map
#check Lp.Low.exponential
#check Lp.Low.exponential_pos
#check Lp.Low.exponential_prob
#check Lp.Low.exponential_radii
#check Lp.Low.left
#check Lp.Low.likelihood_order
#check Lp.Low.low_table
#check Lp.Low.low_tests
#check Lp.Low.lower_D
#check Lp.Low.m
#check Lp.Low.m_numerical
#check Lp.Low.mean
#check Lp.Low.moment
#check Lp.Low.mon_val
#check Lp.Low.move
#check Lp.Low.move_centered
#check Lp.Low.negative_cut_int
#check Lp.Low.pair_eq
#check Lp.Low.pair_interval
#check Lp.Low.pair_jensen
#check Lp.Low.paired_term
#check Lp.Low.payoff
#check Lp.Low.payoff_norm
#check Lp.Low.prob
#check Lp.Low.product_simplex
#check Lp.Low.quartic_law
#check Lp.Low.radii
#check Lp.Low.radii_eq
#check Lp.Low.radius_probability
#check Lp.Low.radius_tail
#check Lp.Low.ratio_deriv
#check Lp.Low.ratio_jacobian
#check Lp.Low.ratio_sub
#check Lp.Low.raw
#check Lp.Low.raw_diag
#check Lp.Low.residual_exponential
#check Lp.Low.right
#check Lp.Low.scaled_density
#check Lp.Low.signed
#check Lp.Low.signed_mono
#check Lp.Low.signed_nonneg
#check Lp.Low.simplexThree_formula
#check Lp.Low.simplexThree_le
#check Lp.Low.simplex_dirichlet
#check Lp.Low.table3
#check Lp.Low.table4
#check Lp.Low.table5
#check Lp.Low.table6
#check Lp.Low.table7
#check Lp.Low.table8
#check Lp.Low.tail_ratio
#check Lp.Low.tetra_bound
#check Lp.Low.tetra_factorial
#check Lp.Low.tetra_factorial_lt
#check Lp.Low.tetra_moment
#check Lp.Low.tilt
#check Lp.Low.tilt_ratio
#check Lp.Low.tilt_ratio_mono
#check Lp.Low.tilt_ratio_strict
#check Lp.Low.tmon_val
#check Lp.Low.upper_D
#check Lp.Low.v
#check Lp.Low.weighted_int
#check Lp.Low.weighted_mean
#check Lp.Maximizes
#check Lp.Mixing.abs_power_gamma
#check Lp.Mixing.abs_power_gamma_pos
#check Lp.Mixing.betaAvg
#check Lp.Mixing.betaAvg_one
#check Lp.Mixing.betaWeight
#check Lp.Mixing.beta_gamma
#check Lp.Mixing.beta_gamma_avg
#check Lp.Mixing.density_moment
#check Lp.Mixing.gammaAvg
#check Lp.Mixing.gammaWeight
#check Lp.Mixing.gamma_int
#check Lp.Mixing.joint_beta_gamma
#check Lp.Mixing.joint_beta_gamma_integrable
#check Lp.Mixing.radial_beta
#check Lp.Mixing.raw_moment
#check Lp.Mixing.rescale
#check Lp.Moments.C_eq
#check Lp.Moments.C_strict
#check Lp.Moments.Euler.first
#check Lp.Moments.Euler.first_product
#check Lp.Moments.Euler.gamma_limit
#check Lp.Moments.Euler.gamma_limit_open
#check Lp.Moments.Euler.logPiece
#check Lp.Moments.Euler.log_derivative
#check Lp.Moments.Euler.log_limit
#check Lp.Moments.Euler.partialLog
#check Lp.Moments.Euler.piece
#check Lp.Moments.Euler.piece_diff
#check Lp.Moments.Euler.piece_pos
#check Lp.Moments.Euler.piece_pos_open
#check Lp.Moments.Euler.ratio_strict
#check Lp.Moments.Euler.second
#check Lp.Moments.Euler.second_product
#check Lp.Moments.Euler.second_strict
#check Lp.Moments.Euler.seq
#check Lp.Moments.Euler.series_closed
#check Lp.Moments.Euler.series_summable
#check Lp.Moments.Euler.theta_product
#check Lp.Moments.Euler.uniform_open
#check Lp.Moments.Euler.uniform_term
#check Lp.Moments.endpoints
#check Lp.Moments.log_cont
#check Lp.Moments.log_rate_strict
#check Lp.Moments.log_strict
#check Lp.Moments.rate_strict
#check Lp.Moments.theta_strict
#check Lp.Numerical.A
#check Lp.Numerical.A_bounds
#check Lp.Numerical.A_diff
#check Lp.Numerical.Bn
#check Lp.Numerical.Bn_at_crossing
#check Lp.Numerical.Bn_sign
#check Lp.Numerical.BoundsConclusion
#check Lp.Numerical.Bp
#check Lp.Numerical.C_p10
#check Lp.Numerical.C_sq
#check Lp.Numerical.D_diff
#check Lp.Numerical.D_step
#check Lp.Numerical.E
#check Lp.Numerical.E_diff
#check Lp.Numerical.H_slope
#check Lp.Numerical.L
#check Lp.Numerical.P
#check Lp.Numerical.R
#check Lp.Numerical.R_diff
#check Lp.Numerical.R_eq
#check Lp.Numerical.R_logGamma_second
#check Lp.Numerical.R_second_step
#check Lp.Numerical.S_diff
#check Lp.Numerical.T
#check Lp.Numerical.T_U
#check Lp.Numerical.W_at0
#check Lp.Numerical.W_at1
#check Lp.Numerical.W_at2
#check Lp.Numerical.W_interval
#check Lp.Numerical.W_sq
#check Lp.Numerical.actual_crossings
#check Lp.Numerical.allowance
#check Lp.Numerical.appendix
#check Lp.Numerical.artanh
#check Lp.Numerical.artanh_log
#check Lp.Numerical.artanh_one_third
#check Lp.Numerical.at0_0
#check Lp.Numerical.at0_3
#check Lp.Numerical.at1_0
#check Lp.Numerical.at1_3
#check Lp.Numerical.check_m
#check Lp.Numerical.check_power
#check Lp.Numerical.cor_bounds
#check Lp.Numerical.delta
#check Lp.Numerical.delta_bounds_convex
#check Lp.Numerical.delta_nonneg
#check Lp.Numerical.delta_pos_of_convex
#check Lp.Numerical.delta_square
#check Lp.Numerical.delta_upper
#check Lp.Numerical.derivative_bound
#check Lp.Numerical.diagonalArea_eq
#check Lp.Numerical.endpoints3
#check Lp.Numerical.endpoints4
#check Lp.Numerical.endpoints5
#check Lp.Numerical.error
#check Lp.Numerical.error_bounds_full
#check Lp.Numerical.eulerLog_limit
#check Lp.Numerical.euler_psi
#check Lp.Numerical.euler_second
#check Lp.Numerical.expFive
#check Lp.Numerical.expHi
#check Lp.Numerical.expLo
#check Lp.Numerical.exp_at
#check Lp.Numerical.exp_fifth
#check Lp.Numerical.factors
#check Lp.Numerical.gapD_pair
#check Lp.Numerical.highTerm
#check Lp.Numerical.high_at_crossing
#check Lp.Numerical.limit_exponent
#check Lp.Numerical.limit_interval
#check Lp.Numerical.locate_dimension
#check Lp.Numerical.locate_dimension_four
#check Lp.Numerical.log_bounds
#check Lp.Numerical.log_m_bounds
#check Lp.Numerical.lowTerm
#check Lp.Numerical.lowdiag
#check Lp.Numerical.lower
#check Lp.Numerical.m
#check Lp.Numerical.mainTerm
#check Lp.Numerical.manuscript_log2
#check Lp.Numerical.manuscript_pi
#check Lp.Numerical.numerical_log_range
#check Lp.Numerical.remainder
#check Lp.Numerical.second_telescope
#check Lp.Numerical.sharpComparison_of
#check Lp.Numerical.shift_four
#check Lp.Numerical.shifted_ratio
#check Lp.Numerical.sixth
#check Lp.Numerical.telescopeU
#check Lp.Numerical.ten
#check Lp.Numerical.term_bounds
#check Lp.Numerical.theta_at2
#check Lp.Numerical.theta_eq
#check Lp.Numerical.theta_interval
#check Lp.Numerical.theta_p10_strict
#check Lp.Numerical.upper
#check Lp.Orbit
#check Lp.Orbit.restore
#check Lp.Orbit.volume_eq
#check Lp.Overlap.Dplus_identity
#check Lp.Overlap.J
#check Lp.Overlap.K
#check Lp.Overlap.K_pos
#check Lp.Overlap.L
#check Lp.Overlap.LStar
#check Lp.Overlap.L_decr
#check Lp.Overlap.L_incr
#check Lp.Overlap.L_strict_left
#check Lp.Overlap.LocalPhi.factor_origin
#check Lp.Overlap.M
#check Lp.Overlap.M_anti
#check Lp.Overlap.M_left_strict
#check Lp.Overlap.M_right_strict
#check Lp.Overlap.M_strict
#check Lp.Overlap.M_unit_deriv
#check Lp.Overlap.M_unit_identity
#check Lp.Overlap.M_unit_log
#check Lp.Overlap.Manuscript.F_derivative
#check Lp.Overlap.Manuscript.F_second_integral
#check Lp.Overlap.Manuscript.F₁_zero
#check Lp.Overlap.Manuscript.HalfLineAC
#check Lp.Overlap.Manuscript.HalfLineAC.continuousAt
#check Lp.Overlap.Manuscript.IntervalAC
#check Lp.Overlap.Manuscript.IntervalAC.constant_tail
#check Lp.Overlap.Manuscript.K_deriv
#check Lp.Overlap.Manuscript.L_AC
#check Lp.Overlap.Manuscript.L_absolute
#check Lp.Overlap.Manuscript.L_deriv_cont
#check Lp.Overlap.Manuscript.L_diff
#check Lp.Overlap.Manuscript.L_hasDerivAt_one
#check Lp.Overlap.Manuscript.L_odd_factor
#check Lp.Overlap.Manuscript.L_odd_inverse
#check Lp.Overlap.Manuscript.M_extension
#check Lp.Overlap.Manuscript.N_AC
#check Lp.Overlap.Manuscript.N_absolute
#check Lp.Overlap.Manuscript.N_at_one
#check Lp.Overlap.Manuscript.N_decr
#check Lp.Overlap.Manuscript.N_deriv
#check Lp.Overlap.Manuscript.N_deriv_ae
#check Lp.Overlap.Manuscript.N_deriv_neg
#check Lp.Overlap.Manuscript.Q_density
#check Lp.Overlap.Manuscript.Q_density_scaled
#check Lp.Overlap.Manuscript.Q_diff
#check Lp.Overlap.Manuscript.Q_log_derivative
#check Lp.Overlap.Manuscript.Q_lt_W
#check Lp.Overlap.Manuscript.Q_lt_middle
#check Lp.Overlap.Manuscript.Q_negative_of_T_le
#check Lp.Overlap.Manuscript.Q_parts
#check Lp.Overlap.Manuscript.Q_pos_unit
#check Lp.Overlap.Manuscript.Q_upper
#check Lp.Overlap.Manuscript.U_absolute
#check Lp.Overlap.Manuscript.U_compare
#check Lp.Overlap.Manuscript.U_cont_pos
#check Lp.Overlap.Manuscript.U_deriv
#check Lp.Overlap.Manuscript.U_deriv_ae
#check Lp.Overlap.Manuscript.U_deriv_ae_Ioc
#check Lp.Overlap.Manuscript.U_expectations_ae
#check Lp.Overlap.Manuscript.U_global
#check Lp.Overlap.Manuscript.U_recovers
#check Lp.Overlap.Manuscript.U_tonelli
#check Lp.Overlap.Manuscript.V_calculus
#check Lp.Overlap.Manuscript.V_compare
#check Lp.Overlap.Manuscript.V_deriv
#check Lp.Overlap.Manuscript.WQ_positive
#check Lp.Overlap.Manuscript.WQ_positive_unit
#check Lp.Overlap.Manuscript.W_deriv
#check Lp.Overlap.Manuscript.W_expansion
#check Lp.Overlap.Manuscript.W_untruncated
#check Lp.Overlap.Manuscript.X_derivative
#check Lp.Overlap.Manuscript.Y
#check Lp.Overlap.Manuscript.Y_analytic
#check Lp.Overlap.Manuscript.Y_equation
#check Lp.Overlap.Manuscript.Y_even
#check Lp.Overlap.Manuscript.Y_lt
#check Lp.Overlap.Manuscript.Y_pos
#check Lp.Overlap.Manuscript.Y_series
#check Lp.Overlap.Manuscript.Y_zero
#check Lp.Overlap.Manuscript.Yflow
#check Lp.Overlap.Manuscript.ac_parts_interval
#check Lp.Overlap.Manuscript.analyticIdentities
#check Lp.Overlap.Manuscript.arcThree_second
#check Lp.Overlap.Manuscript.arcThree_second_h
#check Lp.Overlap.Manuscript.assemble
#check Lp.Overlap.Manuscript.auxiliary_eq
#check Lp.Overlap.Manuscript.avg_second_zero
#check Lp.Overlap.Manuscript.beta_comparison
#check Lp.Overlap.Manuscript.boundary_zero
#check Lp.Overlap.Manuscript.branches_C1
#check Lp.Overlap.Manuscript.branches_absolute
#check Lp.Overlap.Manuscript.chord
#check Lp.Overlap.Manuscript.contact
#check Lp.Overlap.Manuscript.convex_sign
#check Lp.Overlap.Manuscript.correction_smooth
#check Lp.Overlap.Manuscript.critical
#check Lp.Overlap.Manuscript.criticalInputs
#check Lp.Overlap.Manuscript.critical_difference
#check Lp.Overlap.Manuscript.crossings
#check Lp.Overlap.Manuscript.curvature_proved
#check Lp.Overlap.Manuscript.d
#check Lp.Overlap.Manuscript.d_pos
#check Lp.Overlap.Manuscript.delta_between_limits
#check Lp.Overlap.Manuscript.delta_coefficient
#check Lp.Overlap.Manuscript.delta_endpoints
#check Lp.Overlap.Manuscript.delta_even_extension
#check Lp.Overlap.Manuscript.delta_even_series
#check Lp.Overlap.Manuscript.delta_limit_exact
#check Lp.Overlap.Manuscript.delta_local_increment
#check Lp.Overlap.Manuscript.delta_strictMono
#check Lp.Overlap.Manuscript.denominator_int_deriv
#check Lp.Overlap.Manuscript.density_moments
#check Lp.Overlap.Manuscript.density_psi
#check Lp.Overlap.Manuscript.density_ratio
#check Lp.Overlap.Manuscript.dilate_M
#check Lp.Overlap.Manuscript.dilate_N
#check Lp.Overlap.Manuscript.dilate_N_before
#check Lp.Overlap.Manuscript.dot_Y_raw
#check Lp.Overlap.Manuscript.dot_coordinates
#check Lp.Overlap.Manuscript.dot_stretch
#check Lp.Overlap.Manuscript.endpoint_slopes
#check Lp.Overlap.Manuscript.energy_identity
#check Lp.Overlap.Manuscript.energy_scale
#check Lp.Overlap.Manuscript.enhanced
#check Lp.Overlap.Manuscript.enhanced_at
#check Lp.Overlap.Manuscript.enhanced_deriv
#check Lp.Overlap.Manuscript.enhanced_log_chain
#check Lp.Overlap.Manuscript.enhanced_log_deriv
#check Lp.Overlap.Manuscript.enhanced_lt
#check Lp.Overlap.Manuscript.enhanced_zero
#check Lp.Overlap.Manuscript.e₁_deriv
#check Lp.Overlap.Manuscript.e₂
#check Lp.Overlap.Manuscript.e₂_bound
#check Lp.Overlap.Manuscript.forward_inside
#check Lp.Overlap.Manuscript.fourth_moment
#check Lp.Overlap.Manuscript.fullLoss_normalize
#check Lp.Overlap.Manuscript.gamma_evaluation
#check Lp.Overlap.Manuscript.h_gamma
#check Lp.Overlap.Manuscript.h_prime
#check Lp.Overlap.Manuscript.h_second
#check Lp.Overlap.Manuscript.h_second_zero
#check Lp.Overlap.Manuscript.harmonic_mean
#check Lp.Overlap.Manuscript.inside_pos
#check Lp.Overlap.Manuscript.integralK_deriv
#check Lp.Overlap.Manuscript.integralK_smooth
#check Lp.Overlap.Manuscript.jetK_smooth
#check Lp.Overlap.Manuscript.k_integrable
#check Lp.Overlap.Manuscript.kernel
#check Lp.Overlap.Manuscript.kernel_convex
#check Lp.Overlap.Manuscript.kernel_integrable
#check Lp.Overlap.Manuscript.lambda_density
#check Lp.Overlap.Manuscript.lambda_h
#check Lp.Overlap.Manuscript.leftExtension_one
#check Lp.Overlap.Manuscript.logM
#check Lp.Overlap.Manuscript.log_dilation
#check Lp.Overlap.Manuscript.log_dilation_incr
#check Lp.Overlap.Manuscript.log_dilation_sign
#check Lp.Overlap.Manuscript.log_reciprocal_decr
#check Lp.Overlap.Manuscript.log_reciprocal_sign
#check Lp.Overlap.Manuscript.loss_deriv
#check Lp.Overlap.Manuscript.loss_int_deriv
#check Lp.Overlap.Manuscript.loss_uniform
#check Lp.Overlap.Manuscript.mean_gap
#check Lp.Overlap.Manuscript.minus_series_order
#check Lp.Overlap.Manuscript.moment_strict
#check Lp.Overlap.Manuscript.negAverage_parts
#check Lp.Overlap.Manuscript.negNSlope_integrable
#check Lp.Overlap.Manuscript.negNSlope_scale
#check Lp.Overlap.Manuscript.num_mass
#check Lp.Overlap.Manuscript.num_pos
#check Lp.Overlap.Manuscript.oddL
#check Lp.Overlap.Manuscript.overlap_curvature
#check Lp.Overlap.Manuscript.overlapbounds
#check Lp.Overlap.Manuscript.phi_Y
#check Lp.Overlap.Manuscript.phi_deriv_strict
#check Lp.Overlap.Manuscript.phi_from_delta
#check Lp.Overlap.Manuscript.phi_full_exact
#check Lp.Overlap.Manuscript.phi_mono
#check Lp.Overlap.Manuscript.phi_series_exact
#check Lp.Overlap.Manuscript.phi_slope_from_Y
#check Lp.Overlap.Manuscript.phi_sub_anti
#check Lp.Overlap.Manuscript.phi_tangent
#check Lp.Overlap.Manuscript.plus_strict
#check Lp.Overlap.Manuscript.psi
#check Lp.Overlap.Manuscript.psi_convex
#check Lp.Overlap.Manuscript.psi_integral
#check Lp.Overlap.Manuscript.ratio
#check Lp.Overlap.Manuscript.ratio_ends
#check Lp.Overlap.Manuscript.ratio_monotone
#check Lp.Overlap.Manuscript.raw_absolute
#check Lp.Overlap.Manuscript.raw_bounds
#check Lp.Overlap.Manuscript.raw_parts
#check Lp.Overlap.Manuscript.reference_moments
#check Lp.Overlap.Manuscript.reference_psi
#check Lp.Overlap.Manuscript.regularSet
#check Lp.Overlap.Manuscript.regularSlope_cont
#check Lp.Overlap.Manuscript.regular_open
#check Lp.Overlap.Manuscript.right_strict
#check Lp.Overlap.Manuscript.scaleDerivative
#check Lp.Overlap.Manuscript.scaleMean
#check Lp.Overlap.Manuscript.scale_recovers
#check Lp.Overlap.Manuscript.scaled_L_derivative
#check Lp.Overlap.Manuscript.scaled_bounds
#check Lp.Overlap.Manuscript.second_moment_direct
#check Lp.Overlap.Manuscript.signed_moments
#check Lp.Overlap.Manuscript.signed_psi
#check Lp.Overlap.Manuscript.star_Y
#check Lp.Overlap.Manuscript.stretch_series_order
#check Lp.Overlap.Manuscript.strict_gap
#check Lp.Overlap.Manuscript.subtract_line
#check Lp.Overlap.Manuscript.trunc_ratio_deriv
#check Lp.Overlap.Manuscript.trunc_ratio_uniform
#check Lp.Overlap.Manuscript.twice_differentiable
#check Lp.Overlap.Manuscript.u_from_absolute
#check Lp.Overlap.Manuscript.unconditionalOverlapData
#check Lp.Overlap.Manuscript.vMean_deriv
#check Lp.Overlap.Manuscript.wStar_strict_lower
#check Lp.Overlap.Manuscript.wStar_strict_sharp
#check Lp.Overlap.Manuscript.w_decreasing
#check Lp.Overlap.Manuscript.w_one
#check Lp.Overlap.Manuscript.w_positive
#check Lp.Overlap.Manuscript.weight_decr_strict
#check Lp.Overlap.Manuscript.weighted
#check Lp.Overlap.Manuscript.weighted_cauchy_schwarz
#check Lp.Overlap.Manuscript.wtwo_curvature
#check Lp.Overlap.Manuscript.xi_fifth
#check Lp.Overlap.Manuscript.xi_radial
#check Lp.Overlap.N
#check Lp.Overlap.NM_decr
#check Lp.Overlap.NM_identity
#check Lp.Overlap.Phi
#check Lp.Overlap.Q
#check Lp.Overlap.QIdentities.estimate
#check Lp.Overlap.QIdentities.log_derivative
#check Lp.Overlap.QIdentities.parts
#check Lp.Overlap.Q_estimate
#check Lp.Overlap.Q_upper
#check Lp.Overlap.T
#check Lp.Overlap.U
#check Lp.Overlap.U_cont
#check Lp.Overlap.U_pos
#check Lp.Overlap.U_vanish
#check Lp.Overlap.V
#check Lp.Overlap.V_cont
#check Lp.Overlap.V_continuous
#check Lp.Overlap.V_pos
#check Lp.Overlap.V_positive
#check Lp.Overlap.V_weight_integrable
#check Lp.Overlap.W
#check Lp.Overlap.W_bounds
#check Lp.Overlap.alpha
#check Lp.Overlap.analytic_inverse_exists
#check Lp.Overlap.analytic_odd_factor
#check Lp.Overlap.average_M
#check Lp.Overlap.average_N
#check Lp.Overlap.avg_deriv
#check Lp.Overlap.avg_parts
#check Lp.Overlap.b
#check Lp.Overlap.betaMean
#check Lp.Overlap.beta_averages
#check Lp.Overlap.beta_drop_bound
#check Lp.Overlap.beta_first
#check Lp.Overlap.beta_gap
#check Lp.Overlap.beta_integrable
#check Lp.Overlap.beta_mass
#check Lp.Overlap.beta_rec
#check Lp.Overlap.cCoef_id
#check Lp.Overlap.chord_pow
#check Lp.Overlap.coef_range
#check Lp.Overlap.combine_terms
#check Lp.Overlap.common
#check Lp.Overlap.common_bounded
#check Lp.Overlap.condition_third
#check Lp.Overlap.condition_third_inner
#check Lp.Overlap.delta
#check Lp.Overlap.delta_deriv
#check Lp.Overlap.delta_one
#check Lp.Overlap.delta_range
#check Lp.Overlap.delta_tendsto
#check Lp.Overlap.denominator
#check Lp.Overlap.denominator_int_eq
#check Lp.Overlap.denominator_subst
#check Lp.Overlap.diff
#check Lp.Overlap.diff_convex
#check Lp.Overlap.diff_identity
#check Lp.Overlap.diff_slope
#check Lp.Overlap.difference_maximum
#check Lp.Overlap.edge_bound
#check Lp.Overlap.exp_moment
#check Lp.Overlap.factor
#check Lp.Overlap.first_moment_coeff
#check Lp.Overlap.fold_U
#check Lp.Overlap.fold_V
#check Lp.Overlap.fold_gamma
#check Lp.Overlap.fullLoss
#check Lp.Overlap.gain
#check Lp.Overlap.gain_lower
#check Lp.Overlap.gap_gt
#check Lp.Overlap.h
#check Lp.Overlap.h_bound
#check Lp.Overlap.h_deriv_bound
#check Lp.Overlap.h_pair
#check Lp.Overlap.h_zero
#check Lp.Overlap.integralK
#check Lp.Overlap.integralK_pos
#check Lp.Overlap.inverse_slope
#check Lp.Overlap.j
#check Lp.Overlap.k
#check Lp.Overlap.kCorrection
#check Lp.Overlap.kCorrection_integrable
#check Lp.Overlap.kCorrection_pos
#check Lp.Overlap.left
#check Lp.Overlap.left_mono
#check Lp.Overlap.left_one
#check Lp.Overlap.left_spec
#check Lp.Overlap.loss
#check Lp.Overlap.lower
#check Lp.Overlap.middle_facts
#check Lp.Overlap.minus
#check Lp.Overlap.minus_at_zero
#check Lp.Overlap.minus_diff
#check Lp.Overlap.minus_incr
#check Lp.Overlap.minus_ode
#check Lp.Overlap.mixedSlope_anti
#check Lp.Overlap.moment_endpoint
#check Lp.Overlap.moment_trend
#check Lp.Overlap.normalized_avg
#check Lp.Overlap.numerator
#check Lp.Overlap.numerator_eq
#check Lp.Overlap.overlap_curvature
#check Lp.Overlap.overlap_sign_interval
#check Lp.Overlap.phi0
#check Lp.Overlap.phi0_lower
#check Lp.Overlap.phi_delta_identity
#check Lp.Overlap.phi_deriv
#check Lp.Overlap.plus
#check Lp.Overlap.power_drop
#check Lp.Overlap.prefactor
#check Lp.Overlap.prefactor_smooth
#check Lp.Overlap.primitive
#check Lp.Overlap.primitiveQ_deriv
#check Lp.Overlap.primitive_bounds
#check Lp.Overlap.primitive_deriv
#check Lp.Overlap.qTerm
#check Lp.Overlap.qTerm_bound
#check Lp.Overlap.ratio
#check Lp.Overlap.ratio_common
#check Lp.Overlap.ratio_sub
#check Lp.Overlap.rawM
#check Lp.Overlap.rawN
#check Lp.Overlap.raw_to_U
#check Lp.Overlap.raw_to_V
#check Lp.Overlap.reciprocal
#check Lp.Overlap.residue
#check Lp.Overlap.residue_eq
#check Lp.Overlap.residue_integral
#check Lp.Overlap.residue_scaled
#check Lp.Overlap.residue_zero
#check Lp.Overlap.response_strict
#check Lp.Overlap.right
#check Lp.Overlap.right_anti
#check Lp.Overlap.right_one
#check Lp.Overlap.right_spec
#check Lp.Overlap.scale_integral
#check Lp.Overlap.scaled_delta
#check Lp.Overlap.slope0
#check Lp.Overlap.slope0_id
#check Lp.Overlap.slope_identity
#check Lp.Overlap.slope_nonpos
#check Lp.Overlap.slope_pos
#check Lp.Overlap.star_deriv
#check Lp.Overlap.star_deriv_pos
#check Lp.Overlap.star_diff
#check Lp.Overlap.star_mono
#check Lp.Overlap.star_pos
#check Lp.Overlap.stretch_deriv
#check Lp.Overlap.stretch_transform
#check Lp.Overlap.tangentLoss
#check Lp.Overlap.tangent_L
#check Lp.Overlap.tangent_id
#check Lp.Overlap.tangent_integrable
#check Lp.Overlap.tangent_parts
#check Lp.Overlap.tangent_small
#check Lp.Overlap.target
#check Lp.Overlap.three_formula
#check Lp.Overlap.three_raw
#check Lp.Overlap.threshold
#check Lp.Overlap.threshold_range
#check Lp.Overlap.truncArg
#check Lp.Overlap.truncRatio
#check Lp.Overlap.trunc_bounds
#check Lp.Overlap.trunc_delta
#check Lp.Overlap.trunc_delta_fraction
#check Lp.Overlap.trunc_phi_comparison
#check Lp.Overlap.uTerm
#check Lp.Overlap.u_bound
#check Lp.Overlap.u_integrable
#check Lp.Overlap.unit_subst
#check Lp.Overlap.upper
#check Lp.Overlap.vTerm
#check Lp.Overlap.vTerm_deriv
#check Lp.Overlap.v_bound
#check Lp.Overlap.v_integrable
#check Lp.Overlap.vanish
#check Lp.Overlap.w
#check Lp.Overlap.wStar
#check Lp.Overlap.wStar_formula
#check Lp.Overlap.wStar_pos
#check Lp.Overlap.weight
#check Lp.Overlap.weight_integrable
#check Lp.Overlap.weight_pos
#check Lp.Overlap.xi
#check Lp.PairKernel.Profile.on_segment
#check Lp.PairKernel.Profile.ordered
#check Lp.PairKernel.Profile.strict
#check Lp.PairKernel.StrictProfile.compare
#check Lp.PairKernel.StrictProfile.integral_pos
#check Lp.PairKernel.gain
#check Lp.PairOverlap.D_lt
#check Lp.PairOverlap.coords
#check Lp.PairOverlap.endpoint_sums
#check Lp.PairOverlap.endpoints
#check Lp.PairOverlap.energy
#check Lp.PairOverlap.energy_edge
#check Lp.PairOverlap.energy_incr
#check Lp.PairOverlap.energy_min
#check Lp.PairOverlap.energy_scale
#check Lp.PairOverlap.energy_symm
#check Lp.PairOverlap.energy_value
#check Lp.PairOverlap.geometric_integrals
#check Lp.PairOverlap.hi
#check Lp.PairOverlap.hi_spec
#check Lp.PairOverlap.layer
#check Lp.PairOverlap.layerL
#check Lp.PairOverlap.layerN
#check Lp.PairOverlap.layer_branches
#check Lp.PairOverlap.layer_coords
#check Lp.PairOverlap.layer_empty
#check Lp.PairOverlap.layer_eq
#check Lp.PairOverlap.layer_identification
#check Lp.PairOverlap.layer_integrals
#check Lp.PairOverlap.layer_out
#check Lp.PairOverlap.layer_scale
#check Lp.PairOverlap.layer_unit
#check Lp.PairOverlap.lo
#check Lp.PairOverlap.lo_sign
#check Lp.PairOverlap.pair
#check Lp.PairOverlap.pair_deriv
#check Lp.PairOverlap.pair_deriv_layers
#check Lp.PairOverlap.pair_deriv_raw
#check Lp.PairOverlap.pair_layers
#check Lp.PairOverlap.pair_spec
#check Lp.PairOverlap.signed_layers
#check Lp.Planar.balanced
#check Lp.Planar.diag_length
#check Lp.Planar.diag_square
#check Lp.Planar.diagonal_max
#check Lp.Planar.endpoint_radius_sq
#check Lp.Planar.gauge
#check Lp.Planar.gauge_pos
#check Lp.Planar.gauge_power
#check Lp.Planar.gauge_strict
#check Lp.Planar.length
#check Lp.Planar.length_lt
#check Lp.Planar.longest_chord
#check Lp.Planar.longest_chord_attained
#check Lp.Planar.parallel_iff
#check Lp.Planar.planar_iff
#check Lp.Planar.sharp_length
#check Lp.Planar.square_rpow
#check Lp.Planar.tangent
#check Lp.Planar.tangent_unit
#check Lp.Planar.unit_diag
#check Lp.Planar.unit_line_volume
#check Lp.Planar.unit_squares
#check Lp.RadialData.positive
#check Lp.Ramps.ball_limit
#check Lp.SavedComparison.thresholds
#check Lp.SavedComparison.toCrossing
#check Lp.Space.Joint.absorb
#check Lp.Space.Joint.analytic_integral
#check Lp.Space.Joint.joint_analytic
#check Lp.Space.Joint.laplace_integrable
#check Lp.Space.Joint.origin_profile
#check Lp.Space.Joint.pair_eq_integral
#check Lp.Space.Joint.pair_int
#check Lp.Space.Joint.pair_origin_pos
#check Lp.Space.Joint.pair_ray_analytic
#check Lp.Space.Joint.pair_transform
#check Lp.Space.Joint.strict_from_joint
#check Lp.Space.RadialAnti
#check Lp.Space.RadialRemainder
#check Lp.Space.RadialRemainder.rotational
#check Lp.Space.RotationInvariant
#check Lp.Space.RotationInvariant.spherical
#check Lp.Space.Spherical
#check Lp.Space.Spherical.first
#check Lp.Space.Spherical.radial
#check Lp.Space.average
#check Lp.Space.average_int
#check Lp.Space.average_list_marginal
#check Lp.Space.average_list_vector
#check Lp.Space.average_marginal
#check Lp.Space.average_of_conv
#check Lp.Space.average_valid
#check Lp.Space.balanced_physical
#check Lp.Space.ball_average_tendsto
#check Lp.Space.ball_profile
#check Lp.Space.ball_shrink
#check Lp.Space.ball_volume_pos
#check Lp.Space.ball_weak
#check Lp.Space.bisector
#check Lp.Space.bisector_preserves
#check Lp.Space.block_law
#check Lp.Space.block_perm
#check Lp.Space.blocks
#check Lp.Space.blocks_permuted
#check Lp.Space.bundle_falling
#check Lp.Space.derivative_by_radius
#check Lp.Space.diagonal_block
#check Lp.Space.diagonal_test_convex
#check Lp.Space.diff_from_radial
#check Lp.Space.displaced_partial
#check Lp.Space.displaced_tail
#check Lp.Space.eq_of_densityLaw
#check Lp.Space.equal_bundle
#check Lp.Space.erase_spatial_zeros
#check Lp.Space.etaDensity
#check Lp.Space.eta_average
#check Lp.Space.eta_bound
#check Lp.Space.eta_deriv
#check Lp.Space.eta_law
#check Lp.Space.eta_valid
#check Lp.Space.exact_diagonal
#check Lp.Space.exact_radial
#check Lp.Space.falling_append
#check Lp.Space.fixed_product
#check Lp.Space.fixed_profile
#check Lp.Space.groupLaw
#check Lp.Space.groupLaw_eq
#check Lp.Space.integral_average
#check Lp.Space.law_beta
#check Lp.Space.listLaw
#check Lp.Space.listLaw_append
#check Lp.Space.listLaw_group
#check Lp.Space.listLaw_perm
#check Lp.Space.listLaw_probability
#check Lp.Space.marginalConstant
#check Lp.Space.marginalConstant_pos
#check Lp.Space.marginal_second
#check Lp.Space.normalized_scale
#check Lp.Space.pair_as_eta
#check Lp.Space.pair_origin_bound
#check Lp.Space.pair_origin_decay
#check Lp.Space.path_density_chain
#check Lp.Space.path_normalized
#check Lp.Space.physical_comparison
#check Lp.Space.physical_partial
#check Lp.Space.physical_width_derivative
#check Lp.Space.physical_width_lower
#check Lp.Space.physical_width_path
#check Lp.Space.physical_width_value
#check Lp.Space.plane_mass
#check Lp.Space.polar_integral
#check Lp.Space.pos_scales
#check Lp.Space.prim_diff
#check Lp.Space.primitive_from_radial
#check Lp.Space.projection_radius
#check Lp.Space.radius_average
#check Lp.Space.radius_beta
#check Lp.Space.radius_derivative
#check Lp.Space.radius_gamma
#check Lp.Space.reflection_conv
#check Lp.Space.root_marginal_from_radial
#check Lp.Space.rotation_transitive
#check Lp.Space.scaledLaw
#check Lp.Space.scaledLaw_eq
#check Lp.Space.scaledLaw_probability
#check Lp.Space.scaledLaw_zero
#check Lp.Space.secondMoment_integrable
#check Lp.Space.second_from_radial
#check Lp.Space.shell
#check Lp.Space.shell_nn
#check Lp.Space.single_cap
#check Lp.Space.small_pair
#check Lp.Space.smoothDensity3
#check Lp.Space.smoothProbability
#check Lp.Space.smooth_density_anti
#check Lp.Space.smooth_density_profile
#check Lp.Space.smooth_to_uniform
#check Lp.Space.spatialKernel
#check Lp.Space.spatialKernel_bound
#check Lp.Space.spatialKernel_int
#check Lp.Space.spatialLaw
#check Lp.Space.spatialMajor
#check Lp.Space.spatialMajor_integrable
#check Lp.Space.spatial_mass_pos
#check Lp.Space.spatial_probability
#check Lp.Space.spatial_tendsto
#check Lp.Space.spatial_weak
#check Lp.Space.spatial_weak_limit
#check Lp.Space.split_spatial
#check Lp.Space.split_tail
#check Lp.Space.square_test
#check Lp.Space.strict_marginal_of_radial
#check Lp.Space.sumDensity
#check Lp.Space.sumDensity_law
#check Lp.Space.sumDensity_law_any
#check Lp.Space.sumDensity_marginal
#check Lp.Space.sumDensity_origin
#check Lp.Space.sumDensity_valid
#check Lp.Space.superlevel_compare
#check Lp.Space.uniformBall
#check Lp.Space.uniformBall_test
#check Lp.Space.vector
#check Lp.Space.vector_cap
#check Lp.Space.vector_formula
#check Lp.Space.vector_rad
#check Lp.Space.vector_valid
#check Lp.Space.weightedSumLaw
#check Lp.Split
#check Lp.Triangle
#check Lp.Triangle.of_equal
#check Lp.Triple.block_minimum
#check Lp.Triple.box
#check Lp.Triple.box_curvature
#check Lp.Triple.box_int
#check Lp.Triple.box_tail
#check Lp.Triple.box_to_slice
#check Lp.Triple.capped_simplex
#check Lp.Triple.capped_slice
#check Lp.Triple.closedBox
#check Lp.Triple.closed_pair
#check Lp.Triple.closed_width_tail
#check Lp.Triple.d_positive
#check Lp.Triple.kd_deriv
#check Lp.Triple.kd_lip
#check Lp.Triple.kd_zero
#check Lp.Triple.knot
#check Lp.Triple.layer_test
#check Lp.Triple.length_integral
#check Lp.Triple.pairDomain
#check Lp.Triple.pairTerm
#check Lp.Triple.pair_boxes
#check Lp.Triple.phase
#check Lp.Triple.phase_deriv
#check Lp.Triple.phase_minimum
#check Lp.Triple.phase_minimum_exact
#check Lp.Triple.phase_ratio
#check Lp.Triple.phase_ratio_strict
#check Lp.Triple.pointTerm
#check Lp.Triple.point_half_integral
#check Lp.Triple.point_int
#check Lp.Triple.point_pos
#check Lp.Triple.positive_variation
#check Lp.Triple.primitive
#check Lp.Triple.ratioCoeff
#check Lp.Triple.ratio_deriv
#check Lp.Triple.slice_inclusion_exclusion
#check Lp.Triple.strict_ratio
#check Lp.Triple.sumDensity
#check Lp.Triple.sum_density
#check Lp.Triple.sum_strict
#check Lp.Triple.tested_sum
#check Lp.Triple.three_convex
#check Lp.Triple.three_curvature
#check Lp.Triple.tripleBox
#check Lp.Triple.tripleBox_integral
#check Lp.Triple.tripleBox_slope
#check Lp.Triple.triple_formula
#check Lp.Triple.triple_formula_all
#check Lp.Triple.triple_increasing
#check Lp.Triple.velocity_by_layers
#check Lp.Triple.velocity_strict
#check Lp.Triple.weighted_phi
#check Lp.Triple.weighted_phi_chain
#check Lp.TwoClasses.A
#check Lp.TwoClasses.arc_inc_normalized
#check Lp.TwoClasses.arc_inc_onset
#check Lp.TwoClasses.average_right
#check Lp.TwoClasses.increasing_many
#check Lp.TwoClasses.normal_unit
#check Lp.TwoClasses.positive_many
#check Lp.TwoClasses.speed
#check Lp.TwoClasses.speed_positive
#check Lp.TwoClasses.speed_right
#check Lp.TwoClasses.symmetric
#check Lp.TwoClasses.two_arc
#check Lp.TwoClasses.velocity
#check Lp.TwoClasses.velocity_sum
#check Lp.W
#check Lp.W_two_eq
#check Lp.Width.BoundedShape.boundW
#check Lp.Width.BoundedShape.boundZ
#check Lp.Width.BoundedShape.eval
#check Lp.Width.BoundedShape.expMotion_bound
#check Lp.Width.BoundedShape.expWidths_deriv
#check Lp.Width.BoundedShape.formulaW
#check Lp.Width.BoundedShape.formulaZ
#check Lp.Width.BoundedShape.sharpW
#check Lp.Width.BoundedShape.sharpZ
#check Lp.Width.BoundedShape.slopeNorm
#check Lp.Width.BoundedShape.slope_range
#check Lp.Width.BoundedShape.varies
#check Lp.Width.BoundedShape.widthPath_deriv
#check Lp.Width.BoundedShape.widthPath_scaled
#check Lp.Width.ConditionalCoordinate
#check Lp.Width.ConditionalCoordinate.density
#check Lp.Width.ConditionalCoordinate.independent
#check Lp.Width.ConditionalCoordinate.joint
#check Lp.Width.ConditionalCoordinate.mean
#check Lp.Width.Generated.ordered
#check Lp.Width.H
#check Lp.Width.OrderedKernel.box_derivative_closed
#check Lp.Width.OrderedKernel.box_inside
#check Lp.Width.OrderedKernel.box_outside
#check Lp.Width.OrderedKernel.initial
#check Lp.Width.OrderedKernel.positive_to_width
#check Lp.Width.QOrder
#check Lp.Width.Smooth2.q_box
#check Lp.Width.WidthFormula.sign
#check Lp.Width.area_derivative
#check Lp.Width.area_preserving
#check Lp.Width.bar
#check Lp.Width.barExt
#check Lp.Width.barExt_anti
#check Lp.Width.barExt_cont
#check Lp.Width.barExt_eq
#check Lp.Width.barExt_left
#check Lp.Width.barExt_mass
#check Lp.Width.barExt_right
#check Lp.Width.barExt_separation
#check Lp.Width.bar_anti
#check Lp.Width.bar_left_limit
#check Lp.Width.bar_plateau
#check Lp.Width.bar_right_limit
#check Lp.Width.bar_root
#check Lp.Width.box_shift
#check Lp.Width.commonWidths
#check Lp.Width.conditionalMean
#check Lp.Width.conditionalMean_eq_widthMean
#check Lp.Width.conditionalMean_nonnegative
#check Lp.Width.conditionalMean_ratio
#check Lp.Width.contribution_bound
#check Lp.Width.coordDensity
#check Lp.Width.coordLaw
#check Lp.Width.coord_density_cont
#check Lp.Width.coord_density_int
#check Lp.Width.coord_density_nn
#check Lp.Width.coord_expectation
#check Lp.Width.coord_integrable
#check Lp.Width.coord_joint
#check Lp.Width.coord_measurable
#check Lp.Width.coord_probability
#check Lp.Width.coord_test
#check Lp.Width.densityFactor
#check Lp.Width.densityMean
#check Lp.Width.densityMean_ratio
#check Lp.Width.densityScale
#check Lp.Width.density_coordinate_nonneg
#check Lp.Width.density_probability
#check Lp.Width.double_integral_barExt
#check Lp.Width.double_integral_comparison
#check Lp.Width.erased_positive
#check Lp.Width.erased_widthMean_nonneg
#check Lp.Width.exchange
#check Lp.Width.exchange_apply
#check Lp.Width.exchange_preserves
#check Lp.Width.exchanged
#check Lp.Width.exchanged_bound
#check Lp.Width.exchanged_eq
#check Lp.Width.exchanged_joint
#check Lp.Width.extra_widthMean
#check Lp.Width.factorMass
#check Lp.Width.factor_anti
#check Lp.Width.factor_strict
#check Lp.Width.folded_halfline
#check Lp.Width.formula_of_identity
#check Lp.Width.hasDeriv_box
#check Lp.Width.hasDeriv_originH
#check Lp.Width.initial_order
#check Lp.Width.integrable_loss
#check Lp.Width.integrable_main
#check Lp.Width.intervalKernel
#check Lp.Width.intervalKernel_eq
#check Lp.Width.intervalKernel_strip
#check Lp.Width.interval_sum_kernel
#check Lp.Width.kernel_of_base
#check Lp.Width.law_change
#check Lp.Width.law_moment
#check Lp.Width.law_moments
#check Lp.Width.law_scale
#check Lp.Width.loss_exchange
#check Lp.Width.marginalPsi
#check Lp.Width.marginalPsi_value
#check Lp.Width.marginal_eq
#check Lp.Width.mass_pos
#check Lp.Width.meanYW
#check Lp.Width.motion
#check Lp.Width.normalizer
#check Lp.Width.normalizer_finite
#check Lp.Width.numerator
#check Lp.Width.numerator_eq
#check Lp.Width.numerator_nonnegative
#check Lp.Width.originH
#check Lp.Width.originH_one
#check Lp.Width.originH_pair
#check Lp.Width.originH_perm
#check Lp.Width.originH_rectangle
#check Lp.Width.other_widths
#check Lp.Width.pair_motion
#check Lp.Width.paired_derivative_closed
#check Lp.Width.paired_integral
#check Lp.Width.partW
#check Lp.Width.partW_neg_dominates
#check Lp.Width.partY
#check Lp.Width.partZ
#check Lp.Width.plain_integral
#check Lp.Width.psi
#check Lp.Width.psi_compare
#check Lp.Width.psi_nonneg
#check Lp.Width.psi_zero
#check Lp.Width.q_factor
#check Lp.Width.q_identities
#check Lp.Width.q_translated
#check Lp.Width.radialMarginal
#check Lp.Width.radialMarginal_integrable
#check Lp.Width.radial_bounded
#check Lp.Width.radial_largest
#check Lp.Width.radial_order
#check Lp.Width.radial_partial_nonneg
#check Lp.Width.radial_partial_pos
#check Lp.Width.radial_qorder
#check Lp.Width.radial_recur
#check Lp.Width.ratio_anti
#check Lp.Width.rect_deriv
#check Lp.Width.regular_coordinate
#check Lp.Width.remaining
#check Lp.Width.residual_nonnegative
#check Lp.Width.separation_choice
#check Lp.Width.signedMean_eq
#check Lp.Width.signedWidth
#check Lp.Width.signedWidth_eq
#check Lp.Width.signedWidth_mean_difference
#check Lp.Width.signed_integral
#check Lp.Width.smooth_generated
#check Lp.Width.strip_geometry
#check Lp.Width.sumLaw
#check Lp.Width.sumTrial
#check Lp.Width.sum_all_conditionalMeans
#check Lp.Width.sum_conditionalMean_eq
#check Lp.Width.sum_conditionalMean_le
#check Lp.Width.sum_numerator
#check Lp.Width.sum_probability
#check Lp.Width.sum_trial_mass
#check Lp.Width.sum_widthMean_le
#check Lp.Width.sum_widthMean_mul_le
#check Lp.Width.tail_ratio
#check Lp.Width.totalWidth
#check Lp.Width.totalWidth_box
#check Lp.Width.totalWidth_pos
#check Lp.Width.translated_eq
#check Lp.Width.translated_integrable
#check Lp.Width.trap
#check Lp.Width.trap_log_concave
#check Lp.Width.trap_ratio
#check Lp.Width.trapezoid_fold
#check Lp.Width.trapezoid_weighted
#check Lp.Width.trialKernel
#check Lp.Width.trial_joint
#check Lp.Width.trial_sum
#check Lp.Width.two_width_inequality
#check Lp.Width.two_width_integral
#check Lp.Width.two_widths
#check Lp.Width.two_widths_eq
#check Lp.Width.two_widths_psi
#check Lp.Width.two_widths_transfer
#check Lp.Width.uniformFactor
#check Lp.Width.uniform_probability
#check Lp.Width.widthLambda
#check Lp.Width.widthMean
#check Lp.Width.widthMoment
#check Lp.Width.widthPath_explicit
#check Lp.Width.widthPath_to_ray
#check Lp.Width.widthScale
#check Lp.Width.width_density_unit
#check Lp.Width.width_derivatives
#check Lp.Width.width_integral_bound
#check Lp.Width.width_integral_nonneg
#check Lp.Width.width_transfer
#check Lp.Width.widthintegral
#check Lp.Width.widthintegral_equal
#check Lp.Width.widthintegral_lower
#check Lp.all_bounded
#check Lp.all_inputs
#check Lp.arc
#check Lp.arcM_inj
#check Lp.arcParameter_cont
#check Lp.arcThree
#check Lp.arc_bound_exact
#check Lp.arc_by_dimension
#check Lp.arc_estimates_proved
#check Lp.arc_height
#check Lp.arc_interior
#check Lp.arc_level
#check Lp.arc_tail_increase
#check Lp.average
#check Lp.average_normalized
#check Lp.balance
#check Lp.balance_density_cont
#check Lp.balance_level
#check Lp.balance_norm
#check Lp.ballP
#check Lp.classification
#check Lp.classification_with_thresholds
#check Lp.coordinate_balancing
#check Lp.diag
#check Lp.diagonal_increase
#check Lp.diagonal_normalized
#check Lp.diagonal_sign
#check Lp.distinctPairs
#check Lp.endpoint_only
#check Lp.exists_thresholds
#check Lp.first_lobe_fourier
#check Lp.fourier_tail_limit
#check Lp.lambdaZero
#check Lp.level
#check Lp.level_compact
#check Lp.level_lower
#check Lp.level_sphere
#check Lp.level_unique
#check Lp.level_upper
#check Lp.levels_from_equal
#check Lp.local_area_iff
#check Lp.local_equal
#check Lp.local_on_arc
#check Lp.log_deriv_full
#check Lp.log_deriv_proved
#check Lp.log_lambdaZero
#check Lp.main_of_inputs
#check Lp.manuscript_crossing
#check Lp.maxPair
#check Lp.maxPair_cont
#check Lp.maxPair_level
#check Lp.maximum_among_local
#check Lp.maximum_attained
#check Lp.normalized_diagonal_value
#check Lp.original_complete
#check Lp.original_main
#check Lp.original_with_bounds
#check Lp.padding
#check Lp.pairValue
#check Lp.pair_explicit
#check Lp.pair_origin_exact
#check Lp.pair_origin_strict
#check Lp.pair_volume
#check Lp.pairs_nonempty
#check Lp.parameter_unique
#check Lp.planar_pair
#check Lp.plane
#check Lp.projection_cont
#check Lp.projection_dominates
#check Lp.projection_equal_iff
#check Lp.projection_fixes
#check Lp.projection_level
#check Lp.rest
#check Lp.sectionVol
#check Lp.shape_global
#check Lp.shape_on_level
#check Lp.shape_on_level_normalized
#check Lp.shape_on_level_proved
#check Lp.signcondition
#check Lp.sphere_global_iff
#check Lp.sphere_local_iff
#check Lp.split_prefix
#check Lp.thresholds_proved
#check Lp.wn
#check Lp.wtwo

-- Each pair below is an edge of a compiled proof term or a definition.
-- Looking only at values excludes type-only references and file imports.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let source : String := "Lp.AnalyticInputs.comparison\tLp.AnalyticInputs.comparisonData\nLp.AnalyticInputs.comparisonData\tLp.W_two_eq\nLp.AnalyticInputs.comparisonData\tLp.pair_origin_strict\nLp.AppendZero.diag_padding\tLp.AppendZero.normalized\nLp.AppendZero.normalized\tLp.AppendZero.pad_unit\nLp.AppendZero.pad_unit\tLp.Layers.density_identity\nLp.Appendix.Bn_uniform\tLp.Appendix.diagonal_uniform\nLp.Appendix.Bn_uniform\tLp.Arc.Fourier.theta_range\nLp.Appendix.Bn_uniform_eventually\tLp.Appendix.Bn_uniform\nLp.Appendix.asymptotic_thresholds\tLp.Appendix.leading_pos\nLp.Appendix.asymptotic_thresholds\tLp.Appendix.threshold_equivalent\nLp.Appendix.asymptotic_thresholds\tLp.Appendix.threshold_expansion\nLp.Appendix.asymptotic_thresholds\tLp.thresholds_proved\nLp.Appendix.crossing_expansion\t_private.RootExpansion.0.Lp.Appendix.crossing_error\nLp.Appendix.decay_pos\tLp.Bounds.log_rate_cutoff\nLp.Appendix.diagonal_uniform\t_private.DiagonalExpansion.0.Lp.Appendix.first_error\nLp.Appendix.diagonal_uniform\t_private.DiagonalExpansion.0.Lp.Appendix.tail_error\nLp.Appendix.fourth_gap\tLp.Arc.Fourier.even_remainder\nLp.Appendix.leading_pos\tLp.Appendix.decay_pos\nLp.Appendix.leading_pos\tLp.Arc.Fourier.theta_range\nLp.Appendix.q_expansion\tLp.Appendix.crossing_expansion\nLp.Appendix.q_expansion\tLp.Appendix.q_remainder\nLp.Appendix.q_expansion\tLp.Appendix.theta_error\nLp.Appendix.q_order\tLp.Appendix.q_limit\nLp.Appendix.reciprocal_error\tLp.Appendix.q_order\nLp.Appendix.theta_error\tLp.Appendix.theta_order\nLp.Appendix.threshold_expansion\tLp.Appendix.leading_eq\nLp.Appendix.threshold_expansion\tLp.Appendix.q_expansion\nLp.Appendix.threshold_expansion\tLp.Appendix.reciprocal_error\nLp.Appendix.uniform_bound\tLp.Appendix.lower_error\nLp.Appendix.uniform_bound\tLp.Appendix.upper_error\nLp.Arc.Estimates.physical\tLp.Arc.cont\nLp.Arc.Estimates.physical\tLp.Arc.onset_lt_half\nLp.Arc.Estimates.physical\tLp.Arc.stationary\nLp.Arc.Estimates.physical\tLp.TwoClasses.arc_inc_onset\nLp.Arc.Fourier.ClosedLayer.I_deriv\tLp.Arc.Fourier.ClosedLayer.N_bound\nLp.Arc.Fourier.ClosedLayer.I_deriv\tLp.Arc.Fourier.ClosedLayer.N_layer\nLp.Arc.Fourier.ClosedLayer.I_deriv\tLp.Arc.Fourier.ClosedLayer.layer_deriv\nLp.Arc.Fourier.ClosedLayer.N_bound\tLp.Arc.Fourier.ClosedLayer.N_deriv\nLp.Arc.Fourier.ClosedLayer.N_bound\tLp.Arc.Fourier.ClosedLayer.slopeM_bound\nLp.Arc.Fourier.ClosedLayer.N_differentiation\tLp.Arc.Fourier.ClosedLayer.phi_deriv\nLp.Arc.Fourier.ClosedLayer.N_differentiation\tLp.Arc.Fourier.ClosedLayer.phi_right\nLp.Arc.Fourier.ClosedLayer.N_differentiation\t_private.Restore4Bounds.0.Lp.Arc.Fourier.ClosedLayer.rate_abs\nLp.Arc.Fourier.ClosedLayer.N_right\tLp.Arc.Fourier.ClosedLayer.N_differentiation\nLp.Arc.Fourier.ClosedLayer.N_right\tLp.Arc.Fourier.ClosedLayer.N_zero\nLp.Arc.Fourier.ClosedLayer.N_right\tLp.Arc.Fourier.ClosedLayer.phi_zero\nLp.Arc.Fourier.ClosedLayer.chord_deriv\tLp.Arc.Fourier.ClosedLayer.chord_deriv_within\nLp.Arc.Fourier.ClosedLayer.chord_deriv_within\tLp.Arc.Fourier.ClosedLayer.chart_deriv\nLp.Arc.Fourier.ClosedLayer.chord_deriv_within\tLp.Arc.Fourier.ClosedLayer.interchange_derivative\nLp.Arc.Fourier.ClosedLayer.chord_deriv_within\tLp.Arc.Fourier.ClosedLayer.minor_before_swap\nLp.Arc.Fourier.ClosedLayer.chord_deriv_within\tLp.Arc.Fourier.ClosedLayer.rescale_formula\nLp.Arc.Fourier.ClosedLayer.closed_norm\tLp.Arc.Fourier.lens_norm\nLp.Arc.Fourier.ClosedLayer.comparison_strict\tLp.Arc.Fourier.ClosedLayer.support_closed\nLp.Arc.Fourier.ClosedLayer.comparison_strict\tLp.Arc.Fourier.ClosedLayer.support_exact\nLp.Arc.Fourier.ClosedLayer.comparison_strict\tLp.Arc.Fourier.ClosedLayer.support_le\nLp.Arc.Fourier.ClosedLayer.interchange_derivative\tLp.Arc.Fourier.ClosedLayer.dCone_inner\nLp.Arc.Fourier.ClosedLayer.interchange_derivative\tLp.Arc.Fourier.ClosedLayer.dCone_integrable\nLp.Arc.Fourier.ClosedLayer.interchange_derivative\tLp.Arc.Fourier.ClosedLayer.dCone_outer\nLp.Arc.Fourier.ClosedLayer.minor_before_swap\tLp.Arc.Fourier.ClosedLayer.supportI_deriv\nLp.Arc.Fourier.ClosedLayer.phi_deriv\tLp.Arc.Fourier.phiLobe_deriv\nLp.Arc.Fourier.ClosedLayer.rescaled_strict_anti\tLp.Arc.Fourier.ClosedLayer.tailJ_anti\nLp.Arc.Fourier.ClosedLayer.rescaled_strict_anti\tLp.Arc.Fourier.ClosedLayer.ψ_anti\nLp.Arc.Fourier.ClosedLayer.slopePhi_abs\tLp.Arc.Fourier.curvature_range\nLp.Arc.Fourier.ClosedLayer.supportI_deriv\tLp.Arc.Fourier.ClosedLayer.M_inner\nLp.Arc.Fourier.ClosedLayer.supportI_deriv\tLp.Arc.Fourier.ClosedLayer.M_right\nLp.Arc.Fourier.ClosedLayer.support_closed\tLp.Arc.Fourier.ClosedLayer.support_deriv_right\nLp.Arc.Fourier.ClosedLayer.support_closed\tLp.Arc.Fourier.ClosedLayer.support_strict\nLp.Arc.Fourier.ClosedLayer.support_deriv_double\tLp.Arc.Fourier.ClosedLayer.chord_deriv_within\nLp.Arc.Fourier.ClosedLayer.support_deriv_right\tLp.Arc.Fourier.ClosedLayer.support_deriv_double\nLp.Arc.Fourier.ClosedLayer.support_deriv_strict\tLp.Arc.Fourier.ClosedLayer.inner_rescaled\nLp.Arc.Fourier.ClosedLayer.support_deriv_strict\tLp.Arc.Fourier.ClosedLayer.rescaled_strict_anti\nLp.Arc.Fourier.ClosedLayer.support_exact\tLp.Arc.Fourier.ClosedLayer.closed_layer\nLp.Arc.Fourier.ClosedLayer.support_exact\tLp.Arc.Fourier.ClosedLayer.closed_norm\nLp.Arc.Fourier.ClosedLayer.support_strict\tLp.Arc.Fourier.ClosedLayer.chord_deriv\nLp.Arc.Fourier.ClosedLayer.support_strict\tLp.Arc.Fourier.ClosedLayer.support_deriv_strict\nLp.Arc.Fourier.ClosedLayer.support_strict\tLp.Arc.Fourier.ClosedLayer.support_rep\nLp.Arc.Fourier.ClosedLayer.tailJ_anti\tLp.Arc.Fourier.ClosedLayer.kernelJ_strict\nLp.Arc.Fourier.ClosedLayer.ψ_anti\tLp.Arc.Fourier.psiLobe_anti\nLp.Arc.Fourier.H_odd_series\tLp.Arc.Fourier.LobeFamily.poly_limit\nLp.Arc.Fourier.H_through_min\tLp.Arc.Fourier.LobeFamily.chi_from_H\nLp.Arc.Fourier.H_through_min\tLp.Arc.Fourier.LobeFamily.first_minimum\nLp.Arc.Fourier.H_through_min\t_private.Restore4Peak.0.Lp.Arc.Fourier.H_strict_anti\nLp.Arc.Fourier.H_through_min\t_private.Restore4Peak.0.Lp.Arc.Fourier.after_min\nLp.Arc.Fourier.J\tLp.Arc.Fourier.U\nLp.Arc.Fourier.J\tLp.Arc.Fourier.invWeight\nLp.Arc.Fourier.J\tLp.Arc.Fourier.laplace\nLp.Arc.Fourier.LobeFamily.D_alternating\tLp.Arc.Fourier.LobeFamily.F5_second\nLp.Arc.Fourier.LobeFamily.D_alternating\tLp.Arc.Fourier.LobeFamily.F5_signs\nLp.Arc.Fourier.LobeFamily.D_alternating\tLp.Arc.Fourier.LobeFamily.jet_iterated\nLp.Arc.Fourier.LobeFamily.D_alternating\tLp.Arc.Fourier.LobeFamily.jet_top_strict\nLp.Arc.Fourier.LobeFamily.D_shape\tLp.Arc.Fourier.LobeFamily.hazard_origin\nLp.Arc.Fourier.LobeFamily.FirstContact.F5_log_expectation\tLp.Arc.Fourier.LobeFamily.family5_ode\nLp.Arc.Fourier.LobeFamily.FirstContact.first\tLp.Arc.Fourier.LobeFamily.jet_deriv\nLp.Arc.Fourier.LobeFamily.FirstContact.h_expectation_ode\tLp.Arc.Fourier.LobeFamily.F5\nLp.Arc.Fourier.LobeFamily.FirstContact.h_expectation_ode\tLp.Arc.Fourier.LobeFamily.F5_first\nLp.Arc.Fourier.LobeFamily.FirstContact.h_expectation_ode\tLp.Arc.Fourier.LobeFamily.FirstContact.F5_log_expectation\nLp.Arc.Fourier.LobeFamily.FirstContact.h_expectation_ode\tLp.Arc.Fourier.LobeFamily.FirstContact.h_expectation\nLp.Arc.Fourier.LobeFamily.FirstContact.h₂_integral\tLp.Arc.Fourier.LobeFamily.FirstContact.G_dominated\nLp.Arc.Fourier.LobeFamily.FirstContact.h₂_integral\tLp.Arc.Fourier.LobeFamily.FirstContact.h_expectation_ode\nLp.Arc.Fourier.LobeFamily.FirstContact.h₂_integral\tLp.Arc.Fourier.LobeFamily.FirstContact.weightedG_derivatives\nLp.Arc.Fourier.LobeFamily.FirstContact.h₂_integral\tLp.Arc.Fourier.right_expectation\nLp.Arc.Fourier.LobeFamily.FirstContact.h₂_positive\tLp.Arc.Fourier.LobeFamily.FirstContact.h₂_integral\nLp.Arc.Fourier.LobeFamily.FirstContact.h₂_positive\tLp.Arc.Fourier.LobeFamily.FirstContact.numerator_int\nLp.Arc.Fourier.LobeFamily.FirstContact.h₂_positive\tLp.Arc.Fourier.LobeFamily.FirstContact.positive_integrand\nLp.Arc.Fourier.LobeFamily.FirstContact.on_first_lobe\tLp.Arc.Fourier.LobeFamily.FirstContact.h₂_positive\nLp.Arc.Fourier.LobeFamily.FirstContact.on_first_lobe\t_private.LobeFoundation.0.Lp.Arc.Fourier.LobeFamily.FirstContact.first_positive\nLp.Arc.Fourier.LobeFamily.FirstContact.positive_integrand\tLp.Arc.Fourier.LobeFamily.FirstContact.logG_first\nLp.Arc.Fourier.LobeFamily.FirstContact.positive_integrand\tLp.Arc.Fourier.LobeFamily.FirstContact.logG_second\nLp.Arc.Fourier.LobeFamily.H_deriv\tLp.Arc.Fourier.profile_deriv\nLp.Arc.Fourier.LobeFamily.H_shape\tLp.Arc.Fourier.hazard_deriv\nLp.Arc.Fourier.LobeFamily.entireH_diff\tLp.Arc.Fourier.LobeFamily.entireH_square\nLp.Arc.Fourier.LobeFamily.entireH_diff\tLp.Arc.Fourier.complexChi_analytic\nLp.Arc.Fourier.LobeFamily.eta_bounds\tLp.Arc.Fourier.LobeFamily.eta_moments\nLp.Arc.Fourier.LobeFamily.eta_bounds\tLp.Arc.Fourier.mix_fourth\nLp.Arc.Fourier.LobeFamily.eta_moments\tLp.Arc.Fourier.LobeFamily.law_eta\nLp.Arc.Fourier.LobeFamily.first_minimum\tLp.Arc.Fourier.LobeFamily.D_alternating\nLp.Arc.Fourier.LobeFamily.first_minimum\tLp.Arc.Fourier.LobeFamily.D_deriv\nLp.Arc.Fourier.LobeFamily.first_minimum\tLp.Arc.Fourier.LobeFamily.chi_deriv_D\nLp.Arc.Fourier.LobeFamily.fourshape\tLp.Arc.Fourier.LobeFamily.power_lobe\nLp.Arc.Fourier.LobeFamily.fourshape\tLp.Arc.Fourier.LobeFamily.profile_hazard\nLp.Arc.Fourier.LobeFamily.fourshape\tLp.Arc.Fourier.LobeFamily.slope_hazard\nLp.Arc.Fourier.LobeFamily.hazard_origin\tLp.Arc.Fourier.LobeFamily.mean_origin\nLp.Arc.Fourier.LobeFamily.jet_top_strict\tLp.Arc.Fourier.LobeFamily.jet_strict\nLp.Arc.Fourier.LobeFamily.lobeenvelope\t_private.ManuscriptEnvelope.0.Lp.Arc.Fourier.chi_envelope\nLp.Arc.Fourier.LobeFamily.manuscriptI_eq\tLp.Arc.Fourier.LobeFamily.H₀\nLp.Arc.Fourier.LobeFamily.manuscriptI_eq\tLp.Arc.Fourier.first_zero\nLp.Arc.Fourier.LobeFamily.manuscriptI_eq\t_private.S4Products.0.Lp.Arc.Fourier.LobeFamily.H₀_dilate\nLp.Arc.Fourier.LobeFamily.manuscript_hazard\tLp.Arc.Fourier.LobeFamily.eta\nLp.Arc.Fourier.LobeFamily.manuscript_hazard\tLp.Arc.Fourier.LobeFamily.shape_statement\nLp.Arc.Fourier.LobeFamily.manuscript_potential\tLp.Arc.Fourier.LobeFamily.manuscript_hazard\nLp.Arc.Fourier.LobeFamily.manuscript_potential\tLp.Arc.Fourier.potential_of_convex\nLp.Arc.Fourier.LobeFamily.mean_origin\tLp.Arc.Fourier.LobeFamily.weighted5_one\nLp.Arc.Fourier.LobeFamily.next_bound\tLp.Arc.Fourier.slopeRate_strict_first\nLp.Arc.Fourier.LobeFamily.origin_moment\tLp.Arc.Fourier.LobeFamily.law_mean\nLp.Arc.Fourier.LobeFamily.origin_moment\tLp.Arc.Fourier.theta_moment\nLp.Arc.Fourier.LobeFamily.poly_limit\tLp.Arc.Fourier.LobeFamily.entireH_diff\nLp.Arc.Fourier.LobeFamily.probability\tLp.Arc.Fourier.profileSlope_zero\nLp.Arc.Fourier.LobeFamily.product_majorant\tLp.Arc.Fourier.LobeFamily.manuscript_potential\nLp.Arc.Fourier.LobeFamily.profile_hazard\tLp.Arc.Fourier.mix_ratio\nLp.Arc.Fourier.LobeFamily.rate_reciprocal\tLp.Arc.Fourier.LobeFamily.slopeRate_deriv\nLp.Arc.Fourier.LobeFamily.shape_statement\tLp.Arc.Fourier.LobeFamily.D_shape\nLp.Arc.Fourier.LobeFamily.shape_statement\tLp.Arc.Fourier.LobeFamily.H_shape\nLp.Arc.Fourier.LobeFamily.shape_statement\tLp.Arc.Fourier.LobeFamily.fourshape\nLp.Arc.Fourier.LobeFamily.slopeRate_deriv\tLp.Arc.Fourier.LobeFamily.next_bound\nLp.Arc.Fourier.LobeFamily.slope_first\tLp.Arc.Fourier.LobeFamily.slope_zero_exists\nLp.Arc.Fourier.LobeFamily.slope_zero_exists\tLp.Arc.Fourier.LobeFamily.eta_bounds\nLp.Arc.Fourier.LobeFamily.slope_zero_exists\tLp.Arc.Fourier.LobeFamily.rate_reciprocal\nLp.Arc.Fourier.LobeFamily.tail_envelope\tLp.Arc.Fourier.LobeFamily.lobeenvelope\nLp.Arc.Fourier.LobeFamily.weighted5_expectation\tLp.Arc.Fourier.LobeFamily.law_density\nLp.Arc.Fourier.LobeFamily.weighted5_expectation\tLp.Arc.Fourier.LobeFamily.weighted5_density\nLp.Arc.Fourier.LobeFamily.weighted5_one\tLp.Arc.Fourier.LobeFamily.origin_moment\nLp.Arc.Fourier.LobeFamily.weighted5_one\tLp.Arc.Fourier.LobeFamily.weighted5_expectation\nLp.Arc.Fourier.PairWindow.t_law\tLp.Arc.Fourier.PairWindow.t_density\nLp.Arc.Fourier.PairWindow.weight_formula\tLp.Arc.Fourier.PairWindow.Q_formula\nLp.Arc.Fourier.PairWindow.weight_formula\tLp.Arc.Fourier.tailQ\nLp.Arc.Fourier.Quadratic.K_at_zero\tLp.Arc.Fourier.Quadratic.four_roots\nLp.Arc.Fourier.Quadratic.K_diff\tLp.Arc.Fourier.Quadratic.four_roots\nLp.Arc.Fourier.Quadratic.K_diff\tLp.Arc.Fourier.Quadratic.weighted_exponential\nLp.Arc.Fourier.Quadratic.P_deriv\t_private.QuadraticLobe.0.Lp.Arc.Fourier.Quadratic.sqplus_deriv\nLp.Arc.Fourier.Quadratic.P_le\tLp.Arc.Fourier.Quadratic.speed_lower\nLp.Arc.Fourier.Quadratic.Q_pos\tLp.Arc.Fourier.Quadratic.Q_strict\nLp.Arc.Fourier.Quadratic.R_pos\tLp.Arc.Fourier.Quadratic.R_strict\nLp.Arc.Fourier.Quadratic.curvature_exp\tLp.Arc.Fourier.Quadratic.curvature_exp_closed\nLp.Arc.Fourier.Quadratic.curvature_exp_closed\tLp.Arc.Fourier.Quadratic.curvature_tangent_closed\nLp.Arc.Fourier.Quadratic.curvature_exp_closed\t_private.QuadraticRates.0.Lp.Arc.Fourier.Quadratic.curvature_tangent\nLp.Arc.Fourier.Quadratic.four_roots\tLp.Arc.Fourier.Quadratic.beta_pos\nLp.Arc.Fourier.Quadratic.four_roots\tLp.Arc.Fourier.Quadratic.factor_ratios\nLp.Arc.Fourier.Quadratic.gradient_monotone\tLp.Arc.Fourier.Quadratic.K_diff\nLp.Arc.Fourier.Quadratic.gradient_monotone\tLp.Arc.Fourier.Quadratic.curvature_exp\nLp.Arc.Fourier.Quadratic.gradient_monotone\tLp.Arc.Fourier.curvature_deriv\nLp.Arc.Fourier.Quadratic.inverse_lobe_quadratic\tLp.Arc.Fourier.Quadratic.P_deriv\nLp.Arc.Fourier.Quadratic.inverse_lobe_quadratic\tLp.Arc.Fourier.Quadratic.P_le\nLp.Arc.Fourier.Quadratic.inverse_lobe_quadratic\tLp.Arc.Fourier.invLobe_deriv\nLp.Arc.Fourier.Quadratic.logRatio_convex\tLp.Arc.Fourier.Quadratic.K_at_zero\nLp.Arc.Fourier.Quadratic.logRatio_convex\tLp.Arc.Fourier.Quadratic.Q_pos\nLp.Arc.Fourier.Quadratic.logRatio_convex\tLp.Arc.Fourier.Quadratic.R_pos\nLp.Arc.Fourier.Quadratic.logRatio_convex\tLp.Arc.Fourier.Quadratic.gradient_monotone\nLp.Arc.Fourier.Quadratic.speed_lower\tLp.Arc.Fourier.Quadratic.logRatio_convex\nLp.Arc.Fourier.R\tLp.Arc.Fourier.F\nLp.Arc.Fourier.Root.First.minimum\tLp.Arc.Fourier.Root.First.before\nLp.Arc.Fourier.Root.First.minimum\tLp.Arc.Fourier.Root.sinc_critical_value\nLp.Arc.Fourier.Root.First.square\tLp.Arc.Fourier.Root.First.lower\nLp.Arc.Fourier.Scale.Equation.differential\tLp.Arc.Fourier.Scale.Equation.tangent_bound\nLp.Arc.Fourier.Scale.Equation.star_bound_closed\tLp.Arc.Fourier.Scale.Equation.differential\nLp.Arc.Fourier.Scale.Equation.star_bound_closed\tLp.Arc.Fourier.Scale.Equation.star_bound\nLp.Arc.Fourier.Scale.Equation.star_bound_closed\tLp.Arc.Fourier.Scale.Equation.star_second_closed\nLp.Arc.Fourier.Scale.Equation.star_cont_sq\tLp.Arc.Fourier.Scale.Equation.star_deriv_closed\nLp.Arc.Fourier.Scale.Equation.star_cont_sq\tLp.Arc.Fourier.Scale.Equation.star_second_closed\nLp.Arc.Fourier.Scale.Equation.star_cont_sq\tLp.Arc.Fourier.Scale.Zstar\nLp.Arc.Fourier.Scale.Equation.star_residual\tLp.Arc.Fourier.Scale.Equation.star_bound_closed\nLp.Arc.Fourier.Scale.Equation.star_second_closed\tLp.Arc.Fourier.Scale.Equation.star_deriv\nLp.Arc.Fourier.Scale.Equation.star_second_closed\tLp.Arc.Fourier.Scale.Equation.star_second\nLp.Arc.Fourier.Scale.Equation.tangent_bound\tLp.Arc.Fourier.Scale.Equation.parts_identity\nLp.Arc.Fourier.Scale.Equation.tangent_bound\tLp.Arc.Fourier.Scale.scaleGap\nLp.Arc.Fourier.Scale.Equation.tangent_bound\t_private.Restore4Sturm.0.Lp.Arc.Fourier.Scale.Equation.tangent\nLp.Arc.Fourier.Scale.mix_square_lower\tLp.Arc.Fourier.Scale.w_mean_compare\nLp.Arc.Fourier.Scale.parts\t_private.ScaleEdge.0.Lp.Arc.Fourier.Scale.edge_zero\nLp.Arc.Fourier.Scale.parts_equal\tLp.Arc.Fourier.Scale.parts\nLp.Arc.Fourier.Scale.wLaw_eq\tLp.Arc.Fourier.Scale.omega_log_derivative\nLp.Arc.Fourier.Scale.w_int\tLp.Arc.Fourier.Scale.wLaw_eq\nLp.Arc.Fourier.Scale.w_mean_compare\tLp.Arc.Fourier.Scale.wLaw\nLp.Arc.Fourier.Scale.w_mean_compare\tLp.Arc.Fourier.Scale.w_first\nLp.Arc.Fourier.Scale.w_mean_compare\tLp.Arc.Fourier.Scale.w_int\nLp.Arc.Fourier.Scale.w_mean_compare\tLp.Arc.Fourier.Scale.w_mono\nLp.Arc.Fourier.Scale.w_mean_compare\tLp.Arc.Fourier.Scale.w_second\nLp.Arc.Fourier.Scale.w_mono\tLp.Arc.Fourier.Scale.w_strict\nLp.Arc.Fourier.Scale.w_second\tLp.Arc.Fourier.Scale.parts_equal\nLp.Arc.Fourier.Scale.w_strict\t_private.ExactMeans.0.Lp.Arc.Fourier.Scale.convex_power_neg\nLp.Arc.Fourier.Shape.chord\tLp.Arc.Fourier.major_left\nLp.Arc.Fourier.Shape.chord\tLp.Arc.Fourier.major_right\nLp.Arc.Fourier.Shape.chord\tLp.Arc.Fourier.majorant\nLp.Arc.Fourier.Shape.chord\tLp.Arc.Fourier.split\nLp.Arc.Fourier.Shape.chord\tLp.Arc.Fourier.tailData\nLp.Arc.Fourier.Shape.chord\tLp.Arc.Fourier.tail_pos\nLp.Arc.Fourier.Sturm.regular_five\tLp.Arc.Fourier.Sturm.homogeneous5\nLp.Arc.Fourier.Sturm.regular_three\tLp.Arc.Fourier.Sturm.homogeneous3\nLp.Arc.Fourier.Sturm.regular_three\tLp.Arc.Fourier.Sturm.z5_at_origin\nLp.Arc.Fourier.Sturm.regular_three\tLp.Arc.Fourier.Sturm.z5_sinc\nLp.Arc.Fourier.Sturm.z5_at_origin\tLp.Arc.Fourier.Sturm.small_g\nLp.Arc.Fourier.TailFactor.F_strict\tLp.Arc.Fourier.TailFactor.F_continuous\nLp.Arc.Fourier.TailFactor.F_strict\tLp.Arc.Fourier.TailFactor.T_decreasing\nLp.Arc.Fourier.TailFactor.F_third\t_private.Restore4Log.0.Lp.Arc.Fourier.TailFactor.T_cap\nLp.Arc.Fourier.TailFactor.F_third\t_private.Restore4Log.0.Lp.Arc.Fourier.TailFactor.fourth_lt_exp\nLp.Arc.Fourier.TailFactor.T_decreasing\tLp.Arc.Fourier.TailFactor.T_repr\nLp.Arc.Fourier.TailFactor.T_decreasing\tLp.Arc.Fourier.TailFactor.coth_bound\nLp.Arc.Fourier.TailFactor.T_decreasing\tLp.Arc.Fourier.TailFactor.log_bound_exact\nLp.Arc.Fourier.TailFactor.T_eight_ninths\tLp.Arc.Fourier.TailFactor.F_third\nLp.Arc.Fourier.TailFactor.T_five_sixths\tLp.Arc.Fourier.TailFactor.F_half\nLp.Arc.Fourier.TailFactor.T_one\tLp.Arc.Fourier.TailFactor.F_formula\nLp.Arc.Fourier.TailFactor.T_one\tLp.Arc.Fourier.TailFactor.F_strict\nLp.Arc.Fourier.TailFactor.T_one\tLp.Arc.Fourier.TailFactor.F_zero\nLp.Arc.Fourier.TailFactor.fourthRoot_chord\tLp.Arc.Fourier.TailFactor.fourthRoot_convex\nLp.Arc.Fourier.TailFactor.fourthRoot_chord\tLp.Arc.Fourier.TailFactor.fourthRoot_quarter\nLp.Arc.Fourier.TailFactor.fourthRoot_secant\tLp.Arc.Fourier.TailFactor.fourthRoot_chord\nLp.Arc.Fourier.TailFactor.sinh_exp\t_private.Restore4Log.0.Lp.Arc.Fourier.TailFactor.factorial_sinh\nLp.Arc.Fourier.TailFactor.two_geom\tLp.Arc.Fourier.TailFactor.fourthRoot_secant\nLp.Arc.Fourier.Window.gap_bounds\tLp.Arc.Fourier.Window.r₀_slope\nLp.Arc.Fourier.Window.gap_precise\tLp.Arc.Fourier.Window.gap_bounds\nLp.Arc.Fourier.Window.paired_window\tLp.Arc.Fourier.LobeFamily.first_minimum\nLp.Arc.Fourier.Window.paired_window\tLp.Arc.Fourier.Window.first_zero_bounds\nLp.Arc.Fourier.Window.paired_window\tLp.Arc.Fourier.Window.gap_precise\nLp.Arc.Fourier.Window.paired_window\tLp.Arc.Fourier.Window.slope_strict_fraction\nLp.Arc.Fourier.Window.slope_strict_fraction\tLp.Arc.Fourier.Window.slope_strict_polynomial\nLp.Arc.Fourier.angle_interval\tLp.Arc.Fourier.direction3_uniform\nLp.Arc.Fourier.angle_interval\tLp.Arc.Fourier.direction_avg\nLp.Arc.Fourier.boundary\tLp.Arc.Fourier.boundary_of_radius\nLp.Arc.Fourier.boundary_of_radius\tLp.Arc.Fourier.decay\nLp.Arc.Fourier.boundary_of_radius\tLp.Arc.Fourier.expo_bound\nLp.Arc.Fourier.boundary_of_radius\t_private.BoundaryLaw.0.Lp.Arc.Fourier.compare_exp\nLp.Arc.Fourier.bracket_decreasing\tLp.Arc.Fourier.bracket_strict\nLp.Arc.Fourier.centered_second\tLp.Arc.Fourier.Scale.mix_square_lower\nLp.Arc.Fourier.chi_analytic\t_private.ArcFourier.0.Lp.Arc.Fourier.wave_int\nLp.Arc.Fourier.chi_beyond\tLp.Arc.Fourier.chi_mul_bound\nLp.Arc.Fourier.chi_beyond\tLp.Arc.Fourier.chi_mul_lipschitz\nLp.Arc.Fourier.chi_cap\tLp.Arc.Fourier.H_through_min\nLp.Arc.Fourier.chi_cap\tLp.Arc.Fourier.standard_zero_bound\nLp.Arc.Fourier.chi_cap\t_private.Restore4Peak.0.Lp.Arc.Fourier.cap\nLp.Arc.Fourier.chi_lower\tLp.Arc.Fourier.chi_sinc\nLp.Arc.Fourier.chi_lower\tLp.Arc.Fourier.sinc₀_lower\nLp.Arc.Fourier.chi_mul_bound\t_private.Oscillation.0.Lp.Arc.Fourier.widthD_tail\nLp.Arc.Fourier.chi_mul_differentiable\tLp.Arc.Fourier.chi_mul_deriv\nLp.Arc.Fourier.chi_oscillation\tLp.Arc.Fourier.chi_lower\nLp.Arc.Fourier.chi_oscillation\tLp.Arc.Fourier.chi_upper\nLp.Arc.Fourier.chi_sinc\tLp.Arc.Fourier.radius_width\nLp.Arc.Fourier.chi_upper\tLp.Arc.Fourier.chi_cap\nLp.Arc.Fourier.chordError_decreasing\tLp.Arc.Fourier.chordError_step\nLp.Arc.Fourier.chordError_step\tLp.Arc.Fourier.U_normalized\nLp.Arc.Fourier.chordError_step\tLp.Arc.Fourier.weight_normalized\nLp.Arc.Fourier.chordError_step\t_private.ArcTail.0.Lp.Arc.Fourier.decay_step\nLp.Arc.Fourier.comparisonExt_cont\tLp.Arc.Fourier.invLobe_cont\nLp.Arc.Fourier.comparisonExt_deriv\tLp.Arc.Fourier.ClosedLayer.I_deriv\nLp.Arc.Fourier.comparisonExt_deriv\tLp.Arc.Fourier.ClosedLayer.N_right\nLp.Arc.Fourier.comparisonExt_deriv\tLp.Mixing.gammaWeight\nLp.Arc.Fourier.comparison_quadratic\tLp.Arc.Fourier.Quadratic.inverse_lobe_quadratic\nLp.Arc.Fourier.comparison_quadratic\tLp.Arc.Fourier.gammaMean\nLp.Arc.Fourier.comparison_quadratic\tLp.Arc.Fourier.gamma_layer\nLp.Arc.Fourier.comparison_quadratic\tLp.Arc.Fourier.gamma_moments\nLp.Arc.Fourier.comparison_upper\tLp.Arc.Fourier.gammaMean\nLp.Arc.Fourier.comparison_upper\tLp.Arc.Fourier.gamma_layer\nLp.Arc.Fourier.comparison_upper\tLp.Arc.Fourier.gamma_moments\nLp.Arc.Fourier.comparison_upper\tLp.Arc.Fourier.inverse_lobe_cubic\nLp.Arc.Fourier.curvature_deriv\tLp.Arc.Fourier.curvature_deriv_full\nLp.Arc.Fourier.curvature_deriv_closed\tLp.Arc.Fourier.curvature_identity_closed\nLp.Arc.Fourier.curvature_deriv_closed\t_private.ChordCurvature.0.Lp.Arc.Fourier.slopeRate_bound_closed\nLp.Arc.Fourier.curvature_deriv_full\tLp.Arc.Fourier.curvature_deriv_closed\nLp.Arc.Fourier.curvature_deriv_full\tLp.Arc.Fourier.curvature_identity\nLp.Arc.Fourier.curvature_range\tLp.Arc.Fourier.curvature_range_exact\nLp.Arc.Fourier.curvature_range_exact\tLp.Arc.Fourier.LobeFamily.Shape.doubled_bound\nLp.Arc.Fourier.curvature_range_exact\tLp.Arc.Fourier.slope_positive_inverse\nLp.Arc.Fourier.curve_strict\tLp.Arc.Fourier.ClosedLayer.comparison_strict\nLp.Arc.Fourier.density_tail_order\tLp.Arc.Fourier.density_crossing\nLp.Arc.Fourier.energy_left\tLp.Arc.Fourier.energy_left_strict\nLp.Arc.Fourier.envelope_integral\t_private.UniformEnvelope.0.Lp.Arc.Fourier.split_integral\nLp.Arc.Fourier.envelope_low\tLp.Arc.Fourier.lam_strict\nLp.Arc.Fourier.envelope_of_boundary\tLp.Arc.Fourier.first_lobe_decay\nLp.Arc.Fourier.exact_majorant\tLp.Arc.Fourier.tail_integral_bound\nLp.Arc.Fourier.exact_shape\tLp.Arc.Fourier.LobeFamily.tail_envelope\nLp.Arc.Fourier.exact_shape\tLp.Arc.Fourier.first_radius_gt_one\nLp.Arc.Fourier.exact_shape\tLp.Arc.Fourier.fourzeros\nLp.Arc.Fourier.exact_shape\tLp.Arc.Fourier.manuscript_chord\nLp.Arc.Fourier.exact_shape\tLp.Arc.Fourier.tailsmall\nLp.Arc.Fourier.expo_bound\tLp.Arc.Fourier.ell\nLp.Arc.Fourier.expo_bound\tLp.Arc.Fourier.ell_last_strict\nLp.Arc.Fourier.expo_bound\tLp.Arc.Fourier.expo_holder\nLp.Arc.Fourier.first_data\tLp.Arc.Fourier.chi_oscillation\nLp.Arc.Fourier.first_data\tLp.Arc.Fourier.lam\nLp.Arc.Fourier.first_data\tLp.FourierTail.diagonal_inversion\nLp.Arc.Fourier.first_radius_epsilon\t_private.Restore4Sturm.0.Lp.Arc.Fourier.first_angle\nLp.Arc.Fourier.first_radius_gt_one\tLp.Arc.Fourier.first_radius_bound\nLp.Arc.Fourier.first_radius_pi\tLp.Arc.Fourier.first_radius_epsilon\nLp.Arc.Fourier.first_ratio\tLp.Arc.Fourier.Scale.Equation.star_cont_sq\nLp.Arc.Fourier.first_ratio\tLp.Arc.Fourier.Sturm.normalized_ratio\nLp.Arc.Fourier.first_ratio\t_private.Restore4Sturm.0.Lp.Arc.Fourier.Wronskian_deriv\nLp.Arc.Fourier.first_ratio\t_private.Restore4Sturm.0.Lp.Arc.Fourier.first_eq\nLp.Arc.Fourier.first_ratio\t_private.Restore4Sturm.0.Lp.Arc.Fourier.residual_nonneg\nLp.Arc.Fourier.first_ratio\t_private.Restore4Sturm.0.Lp.Arc.Fourier.wronskian_mono\nLp.Arc.Fourier.first_zero\t_private.FirstZero.0.Lp.Arc.Fourier.LobeFamily.FirstContact.nonpositive\nLp.Arc.Fourier.fourzeros\tLp.Arc.Fourier.LobeFamily.slope_first\nLp.Arc.Fourier.fourzeros\tLp.Arc.Fourier.chi_beyond\nLp.Arc.Fourier.fourzeros\tLp.Arc.Fourier.chi_mul_deriv_le\nLp.Arc.Fourier.fourzeros\tLp.Arc.Fourier.chi_mul_differentiable\nLp.Arc.Fourier.fourzeros\tLp.Arc.Fourier.chi_oscillation\nLp.Arc.Fourier.fourzeros\tLp.Arc.Fourier.first_radius_pi\nLp.Arc.Fourier.fourzeros\tLp.Arc.Fourier.forty_nine_fortieths\nLp.Arc.Fourier.fourzeros\tLp.Arc.Fourier.slope_radius_bound\nLp.Arc.Fourier.fourzeros\tLp.Arc.Fourier.standard_zero_C\nLp.Arc.Fourier.full_chord\tLp.Arc.Fourier.C\nLp.Arc.Fourier.full_chord\tLp.Arc.Fourier.J\nLp.Arc.Fourier.full_chord\tLp.Arc.Fourier.R\nLp.Arc.Fourier.full_chord\tLp.Arc.Fourier.manuscript_estimates\nLp.Arc.Fourier.gamma_moments\tLp.Arc.Fourier.gammaMonomial_succ\nLp.Arc.Fourier.hazard_mono\tLp.Arc.Fourier.hazard_first_contact\nLp.Arc.Fourier.hazard_power_mean\tLp.Arc.Fourier.profile_power_lower\nLp.Arc.Fourier.hazard_refined\tLp.Arc.Fourier.hazard_power_mean\nLp.Arc.Fourier.hazard_refined\tLp.Arc.Fourier.intermediatePower\nLp.Arc.Fourier.hazard_refined\t_private.DiagonalHazard.0.Lp.Arc.Fourier.mix_centered\nLp.Arc.Fourier.hazard_refined\t_private.DiagonalHazard.0.Lp.Arc.Fourier.poly_compare\nLp.Arc.Fourier.height_bound\t_private.ExponentialLaw.0.Lp.Arc.Fourier.decay_gap\nLp.Arc.Fourier.high_error\tLp.Arc.Fourier.chordError\nLp.Arc.Fourier.high_error\tLp.Arc.Fourier.chordError_decreasing\nLp.Arc.Fourier.high_error\t_private.ArcTail.0.Lp.Arc.Fourier.invWeight_bound\nLp.Arc.Fourier.iconvex\tLp.Arc.Fourier.comparisonExt_cont\nLp.Arc.Fourier.iconvex\tLp.Arc.Fourier.comparisonExt_deriv\nLp.Arc.Fourier.iconvex\tLp.Arc.Fourier.curve_strict\nLp.Arc.Fourier.interpolate\tLp.Arc.Fourier.interpolate_given\nLp.Arc.Fourier.interpolate_area\tLp.Arc.Fourier.interpolate_section\nLp.Arc.Fourier.interpolate_given\tLp.Arc.Fourier.weight_unique\nLp.Arc.Fourier.interpolate_section\tLp.Arc.Fourier.interpolate\nLp.Arc.Fourier.interpolate_section\tLp.Arc.Fourier.manuscript_estimates\nLp.Arc.Fourier.invLobe_cont\tLp.Arc.Fourier.profile_strictAnti\nLp.Arc.Fourier.inverse_lobe_cubic\tLp.Arc.Fourier.scaledInv_lt\nLp.Arc.Fourier.inverse_lobe_cubic\t_private.DiagonalLayer.0.Lp.Arc.Fourier.cubic_algebra\nLp.Arc.Fourier.inverse_lobe_cubic\t_private.DiagonalLayer.0.Lp.Arc.Fourier.rat_estimate\nLp.Arc.Fourier.inversion\tLp.FourierTail.inversion_unit\nLp.Arc.Fourier.laplace\tLp.Arc.Fourier.Y\nLp.Arc.Fourier.laplace\tLp.Arc.Fourier.expectation\nLp.Arc.Fourier.lens_norm\tLp.Arc.Fourier.invLobe_deriv\nLp.Arc.Fourier.logPhi_bound\tLp.Arc.Fourier.logPhi_square\nLp.Arc.Fourier.main_error\tLp.Arc.Fourier.first_data\nLp.Arc.Fourier.main_error\tLp.Arc.Fourier.main_identity\nLp.Arc.Fourier.main_quadratic\tLp.Arc.Fourier.comparison_quadratic\nLp.Arc.Fourier.mainpart\tLp.Arc.Fourier.comparison_lower_n\nLp.Arc.Fourier.mainpart\tLp.Arc.Fourier.mainpart_lower\nLp.Arc.Fourier.mainpart_lower\tLp.Arc.Fourier.comparison_upper\nLp.Arc.Fourier.majorant\tLp.Arc.Fourier.pointwise_major\nLp.Arc.Fourier.manuscriptPsi_anti\tLp.Arc.Fourier.curvature_deriv\nLp.Arc.Fourier.manuscriptPsi_anti\tLp.Arc.Fourier.logPhi_bound\nLp.Arc.Fourier.manuscriptPsi_anti\tLp.Arc.Fourier.logPhi_deriv\nLp.Arc.Fourier.manuscript_chord\tLp.Arc.Fourier.iconvex\nLp.Arc.Fourier.manuscript_chord\tLp.Arc.Fourier.iconvex_interval\nLp.Arc.Fourier.manuscript_estimates\tLp.Arc.Fourier.LobeFamily.P_product\nLp.Arc.Fourier.manuscript_estimates\tLp.Arc.Fourier.LobeFamily.arc_fourth\nLp.Arc.Fourier.manuscript_estimates\tLp.Arc.Fourier.LobeFamily.manuscriptI_eq\nLp.Arc.Fourier.manuscript_estimates\tLp.Arc.Fourier.LobeFamily.product_majorant\nLp.Arc.Fourier.manuscript_estimates\tLp.Arc.Fourier.Shape.chord\nLp.Arc.Fourier.manuscript_estimates\tLp.Arc.Fourier.exact_shape\nLp.Arc.Fourier.manuscript_estimates\tLp.Arc.Fourier.theta_range\nLp.Arc.Fourier.manuscript_estimates\tLp.Arc.coord\nLp.Arc.Fourier.manuscript_estimates\tLp.Arc.fourth\nLp.Arc.Fourier.manuscript_mgf\tLp.Arc.Fourier.PairWindow\nLp.Arc.Fourier.manuscript_mgf\tLp.Arc.Fourier.mgf_of_window\nLp.Arc.Fourier.manuscript_mgf\tLp.Arc.Fourier.pairing_conditions\nLp.Arc.Fourier.manuscript_mgf\tLp.Arc.Fourier.precise_pair\nLp.Arc.Fourier.manuscript_mgf\tLp.Arc.Fourier.tailGap\nLp.Arc.Fourier.mgf_of_window\tLp.Arc.Fourier.PairWindow.t_law\nLp.Arc.Fourier.mgf_of_window\tLp.Arc.Fourier.PairWindow.weight_formula\nLp.Arc.Fourier.mgf_of_window\tLp.Arc.Fourier.centerBound_le\nLp.Arc.Fourier.mgf_of_window\tLp.Arc.Fourier.energy\nLp.Arc.Fourier.mgf_of_window\tLp.Arc.Fourier.tailFreq\nLp.Arc.Fourier.mgf_of_window\tLp.Arc.Fourier.tailWeight\nLp.Arc.Fourier.mgf_of_window\t_private.TailPair.0.Lp.Arc.Fourier.PairWindow.integral\nLp.Arc.Fourier.mix_fourth\tLp.Arc.Fourier.tilt_nonneg\nLp.Arc.Fourier.mix_ratio\tLp.Arc.Fourier.hazard_mono\nLp.Arc.Fourier.mix_ratio\tLp.Arc.Fourier.mix_order\nLp.Arc.Fourier.momentRatio_mono\tLp.Moments.Euler.ratio_strict\nLp.Arc.Fourier.paired_sinh_bound\tLp.Arc.Fourier.paired_cosh_average\nLp.Arc.Fourier.pairing_conditions\tLp.Arc.Fourier.Window.paired_window\nLp.Arc.Fourier.phiLobe_deriv\tLp.Arc.Fourier.speed_deriv\nLp.Arc.Fourier.pointwise_major\t_private.ArcMain.0.Lp.Arc.Fourier.pot_le\nLp.Arc.Fourier.potential_of_convex\tLp.Arc.Fourier.potential_repr\nLp.Arc.Fourier.precise_pair\tLp.Arc.Fourier.energy_left\nLp.Arc.Fourier.precise_pair\t_private.MomentWindow.0.Lp.Arc.Fourier.energy_order\nLp.Arc.Fourier.prefactor_decreasing\tLp.Arc.Fourier.prefactor_strict\nLp.Arc.Fourier.profileSlope_zero\tLp.Arc.Fourier.profile_radius_identity\nLp.Arc.Fourier.profileSlope_zero\tLp.Arc.Fourier.radial_beta_sinc\nLp.Arc.Fourier.profileSlope_zero\tLp.FourierTail.standard_density\nLp.Arc.Fourier.profile_deriv\tLp.Arc.Fourier.mixed_chi\nLp.Arc.Fourier.profile_power_lower\tLp.Arc.Fourier.inverse_hazard\nLp.Arc.Fourier.profile_radius_identity\tLp.Arc.Fourier.radialSinc_spatial\nLp.Arc.Fourier.profile_radius_identity\tLp.Arc.Fourier.radial_characteristic\nLp.Arc.Fourier.profile_radius_identity\tLp.FourierTail.chi_expectation\nLp.Arc.Fourier.profile_reflect\t_private.Restore4Mirror.0.Lp.Arc.Fourier.mid_taylor\nLp.Arc.Fourier.profile_strictAnti\tLp.Arc.Fourier.profileSlope_pos\nLp.Arc.Fourier.psiLobe_anti\tLp.Arc.Fourier.manuscriptPsi_anti\nLp.Arc.Fourier.radialSinc_spatial\tLp.Space.vector_scale\nLp.Arc.Fourier.radial_beta_sinc\tLp.Space.radius_beta\nLp.Arc.Fourier.radial_beta_sinc\t_private.S4SincAll.0.Lp.Arc.Fourier.sinc_mix_finite\nLp.Arc.Fourier.radial_characteristic\tLp.Arc.Fourier.angle_interval\nLp.Arc.Fourier.radial_characteristic\tLp.Space.projection_radius\nLp.Arc.Fourier.radius_beyond\tLp.Arc.Fourier.radius_chain\nLp.Arc.Fourier.radius_width\tLp.Arc.Fourier.standardized_radius\nLp.Arc.Fourier.radius_width\tLp.Arc.Fourier.widthD_deriv\nLp.Arc.Fourier.scaledInv_lt\tLp.Arc.Fourier.LobeFamily.fourshape\nLp.Arc.Fourier.second_ratio\tLp.Arc.Fourier.Scale.Equation.star_cont_sq\nLp.Arc.Fourier.second_ratio\t_private.Restore4Sturm.0.Lp.Arc.Fourier.second_eq\nLp.Arc.Fourier.second_ratio\t_private.Restore4Sturm.0.Lp.Arc.Fourier.slopeResidual_nonneg\nLp.Arc.Fourier.second_ratio\t_private.Restore4Sturm.0.Lp.Arc.Fourier.slopeW_deriv\nLp.Arc.Fourier.second_ratio\t_private.Restore4Sturm.0.Lp.Arc.Fourier.wronskian_mono\nLp.Arc.Fourier.section_interior\tLp.Arc.Fourier.interpolate_area\nLp.Arc.Fourier.section_interior\tLp.Arc.weight\nLp.Arc.Fourier.sinc₀_lower\tLp.Arc.Fourier.Root.First.minimum\nLp.Arc.Fourier.slope_first_bound\tLp.Arc.Fourier.Root.First.square\nLp.Arc.Fourier.slope_first_bound\tLp.Arc.Fourier.slope_root_bound\nLp.Arc.Fourier.slope_radius_bound\tLp.Arc.Fourier.slope_first_bound\nLp.Arc.Fourier.slope_root_bound\t_private.Restore4Sturm.0.Lp.Arc.Fourier.second_angle\nLp.Arc.Fourier.split\tLp.Arc.Fourier.inversion\nLp.Arc.Fourier.standard_zero_C\tLp.FourierTail.origin_density\nLp.Arc.Fourier.standard_zero_C\tLp.Moments.C_eq\nLp.Arc.Fourier.standard_zero_bound\tLp.Moments.C_strict\nLp.Arc.Fourier.standard_zero_bound\tLp.Moments.endpoints\nLp.Arc.Fourier.tailData\tLp.Arc.Fourier.endpoint_bound\nLp.Arc.Fourier.tailData\tLp.Arc.Fourier.high_error\nLp.Arc.Fourier.tailData\tLp.Arc.Fourier.weight_inv\nLp.Arc.Fourier.tailData\tLp.Arc.budget\nLp.Arc.Fourier.tailData\t_private.ArcTail.0.Lp.Arc.Fourier.first_error\nLp.Arc.Fourier.tailData\t_private.ArcTail.0.Lp.Arc.Fourier.second_error\nLp.Arc.Fourier.tailData\t_private.ArcTail.0.Lp.Arc.Fourier.two_estimate\nLp.Arc.Fourier.tail_after_first_piece\tLp.Arc.Fourier.first_piece_bound\nLp.Arc.Fourier.tail_at_cut\tLp.Arc.Fourier.bracket_decreasing\nLp.Arc.Fourier.tail_at_cut\tLp.Arc.Fourier.exact_majorant\nLp.Arc.Fourier.tail_at_cut\tLp.Arc.Fourier.prefactor_decreasing\nLp.Arc.Fourier.tail_integral_bound\tLp.Arc.Fourier.envelope_integral\nLp.Arc.Fourier.tail_integral_bound\tLp.Arc.Fourier.radius_beyond\nLp.Arc.Fourier.tail_integral_bound\tLp.Arc.Fourier.tail_one\nLp.Arc.Fourier.tail_pos\tLp.Arc.Fourier.chi_analytic\nLp.Arc.Fourier.tail_ratio_integral\tLp.Arc.Fourier.ratio\nLp.Arc.Fourier.tail_small\tLp.Arc.Fourier.TailFactor.T\nLp.Arc.Fourier.tail_small\tLp.Arc.Fourier.TailFactor.T_eight_ninths\nLp.Arc.Fourier.tail_small\tLp.Arc.Fourier.TailFactor.T_five_sixths\nLp.Arc.Fourier.tail_small\tLp.Arc.Fourier.TailFactor.T_one\nLp.Arc.Fourier.tail_small\t_private.ArcLaplace.0.Lp.Arc.Fourier.J_estimate\nLp.Arc.Fourier.tailsmall\tLp.Arc.Fourier.mgfBound\nLp.Arc.Fourier.tailsmall\tLp.Arc.Fourier.tail_small\nLp.Arc.Fourier.tailsmall\tLp.Arc.Fourier.tailuniform\nLp.Arc.Fourier.tailuniform\tLp.Arc.Fourier.expectation_one\nLp.Arc.Fourier.tailuniform\tLp.Arc.Fourier.manuscript_mgf\nLp.Arc.Fourier.theta_range\tLp.Arc.Fourier.momentRatio_mono\nLp.Arc.Fourier.tilt_nonneg\tLp.Arc.Fourier.beta_centered\nLp.Arc.Fourier.tilt_nonneg\tLp.Arc.Fourier.omegaS\nLp.Arc.Fourier.uniform_of_tail\tLp.Appendix.uniform_bound\nLp.Arc.Fourier.uniform_of_tail\tLp.Arc.Fourier.even_remainder\nLp.Arc.Fourier.uniform_of_tail\tLp.Arc.Fourier.main_quadratic\nLp.Arc.Fourier.uniform_of_tail\tLp.Arc.Fourier.mainpart\nLp.Arc.Fourier.uniformdiag\tLp.Arc.Fourier.tail_at_cut\nLp.Arc.Fourier.uniformdiag\tLp.Arc.Fourier.uniform_of_tail\nLp.Arc.Fourier.uniformdiag\tLp.Numerical.C_p10\nLp.Arc.Fourier.uniformdiag\tLp.Numerical.theta_p10\nLp.Arc.Fourier.weight_inv\tLp.Arc.Fourier.weight_inv_quotient\nLp.Arc.Fourier.weight_inv\tLp.Arc.fourth_strictAnti\nLp.Arc.arc_continuous\tLp.Arc.arc_coordinates\nLp.Arc.cont\tLp.Arc.cont_by_density\nLp.Arc.cont_by_density\tLp.Arc.arc_continuous\nLp.Arc.coord_strictAnti\tLp.Arc.fourth_strictAnti\nLp.Arc.criticalMinimum\tLp.Arc.strict_minimum_of_second\nLp.Arc.criticalMinimum\t_private.ExactSign.0.Lp.Arc.least_of_critical\nLp.Arc.critical_from_sign\tLp.Arc.critical_of_positive_interval\nLp.Arc.critical_of_positive_interval\tLp.Arc.critical_with_open_interval\nLp.Arc.critical_of_positive_interval\tLp.Arc.positive_interval_exact\nLp.Arc.critical_of_positive_interval\tLp.Arc.zero_moment\nLp.Arc.critical_with_open_interval\tLp.Arc.differentiate_weighted\nLp.Arc.critical_with_open_interval\tLp.Arc.fourth_open\nLp.Arc.diagonal_stationary\tLp.Arc.squares_diff\nLp.Arc.differentiate_weighted\tLp.Arc.uniform_z_derivative\nLp.Arc.dim_three_strict\tLp.Arc.critical_from_sign\nLp.Arc.endpoint_after_minima\t_private.ExactSign.0.Lp.Arc.strict_minimum_excludes_max\nLp.Arc.fourth_open\tLp.Arc.fourth_interpolates\nLp.Arc.fourth_open\tLp.Arc.fourth_sign\nLp.Arc.fourth_sign\tLp.Arc.fourth_convex\nLp.Arc.fourth_sign\tLp.Diagonal.convex_sign\nLp.Arc.high_dim\tLp.Arc.two_chords\nLp.Arc.left_interval\tLp.Arc.OverlapData.critical\nLp.Arc.left_interval\tLp.Arc.no_min\nLp.Arc.original_positive\tLp.Arc.three_signcondition\nLp.Arc.positive_interval\tLp.Arc.left_interval\nLp.Arc.positive_interval\tLp.Arc.right_interval\nLp.Arc.positive_interval_exact\tLp.Arc.positive_nonempty_bounded\nLp.Arc.positive_nonempty_bounded\tLp.Arc.positive_witness\nLp.Arc.positive_ordConnected\tLp.Arc.positive_interval\nLp.Arc.positive_squared_diff\tLp.Layers.LocalArea.section_C1\nLp.Arc.right_interval\tLp.Arc.OverlapData.ratio\nLp.Arc.squares_diff\tLp.Introduction.A_C1_squared\nLp.Arc.stationary\tLp.Arc.diagonal_stationary\nLp.Arc.tail_chord\tLp.Arc.tail_chord_iff\nLp.Arc.three_excludes_endpoint_max\tLp.Arc.three_critical\nLp.Arc.three_interior_original\tLp.Arc.criticalMinimum\nLp.Arc.three_interior_original\tLp.Arc.endpoint_after_minima\nLp.Arc.three_interior_original\tLp.Arc.positive_ordConnected\nLp.Arc.three_interior_original\tLp.Arc.three_signcondition\nLp.Arc.three_interior_original\tLp.Overlap.Manuscript.unconditionalOverlapData\nLp.Arc.three_signcondition\tLp.Arc.critical_of_positive_interval\nLp.Arc.two_chords\tLp.Arc.coord_strictAnti\nLp.Arc.two_chords\tLp.Arc.tail_chord\nLp.Arc.two_chords\tLp.Arc.weight_spec\nLp.Arc.weighted\tLp.Arc.moment\nLp.Bounds.compare_threshold\tLp.Bounds.B_strict\nLp.Bounds.cutoff_by_series\tLp.Bounds.improve_origin_interval\nLp.Bounds.cutoff_by_series\tLp.Bounds.lambda_by_series\nLp.Bounds.derivative_margin\tLp.Bounds.log_two_lower\nLp.Bounds.derivative_margin\tLp.Bounds.series_constants\nLp.Bounds.euler_bound_exact\tLp.Bounds.euler_term_lambda\nLp.Bounds.euler_bound_exact\tLp.Bounds.lambdaTerm_strict\nLp.Bounds.euler_series_lt\tLp.Bounds.euler_term_bounds\nLp.Bounds.euler_series_lt\tLp.Bounds.lambda_margin\nLp.Bounds.euler_term_bounds\tLp.Bounds.euler_term_lambda\nLp.Bounds.euler_term_bounds\tLp.Bounds.lambdaTerm_strict\nLp.Bounds.euler_term_lambda\tLp.Bounds.neg_log_bound\nLp.Bounds.lambda_by_series\tLp.Bounds.euler_bound_exact\nLp.Bounds.lambda_by_series\tLp.Bounds.lambda_margin\nLp.Bounds.lambda_margin\tLp.Bounds.log_two_lower\nLp.Bounds.lambda_margin\tLp.Bounds.series_constants\nLp.Bounds.log_rate_cutoff\tLp.Bounds.derivative_margin\nLp.Bounds.log_rate_cutoff\tLp.Moments.log_rate_strict\nLp.Bounds.log_two_lower\tLp.Bounds.log_two_odd\nLp.Bounds.log_two_odd\tLp.Numerical.artanh_one_third\nLp.Bounds.low_values\tLp.Bounds.B_strict\nLp.Bounds.pair_deriv_negative\tLp.Bounds.log_rate_cutoff\nLp.Bounds.series_sum\tLp.Bounds.telescope_tail\nLp.Cited.caetano_barthe\tLp.Cited.coordinate_maximal\nLp.Cited.coordinate_comparison\tLp.Cited.Slab.section_limit\nLp.Cited.coordinate_comparison\tLp.Cited.coordinate_slab\nLp.Cited.coordinate_maximal\tLp.Cited.coordinate_comparison\nLp.Cited.coordinate_slab\tLp.Cited.gauss_compare\nLp.Cited.meyer_pajor\tLp.Cited.coordinate_maximal\nLp.Density.W_convolution_deriv\tLp.Density.convD\nLp.Density.W_convolution_deriv\tLp.Density.profile_hasDerivAt\nLp.Density.W_convolution_deriv\tLp.FourierTail.W_convolution\nLp.Density.W_normalized_deriv\tLp.Density.W_convolution_deriv\nLp.Density.Z_section\tLp.Density.Z_volume\nLp.Density.ball_volume_formula\tLp.Density.kernel_volume\nLp.Density.chartFrame\tLp.Density.graph\nLp.Density.diag_plane\tLp.Density.diag_prefix_plane\nLp.Density.graph\tLp.Density.graph._proof_5\nLp.Density.graph._proof_5\tLp.Density.diag_plane\nLp.Density.kernel_volume\tLp.Density.Z_volume\nLp.Density.profile_hasDerivAt\tLp.Density.convD_shift\nLp.Density.test_positive\tLp.Diagonal.MomentData.positive\nLp.Density.test_positive\tLp.Diagonal.dg_formula\nLp.Density.test_positive\tLp.Diagonal.dg_zero_moment\nLp.Density.test_positive\tLp.Diagonal.slopeC_pos\nLp.Diagonal.MomentData.positive\tLp.Diagonal.convex_sign\nLp.Diagonal.dg_zero_moment\tLp.Diagonal.local_gaussian\nLp.Diagonal.local_gaussian\t_private.ZeroMoments.0.Lp.Diagonal.dg_from_log\nLp.Diagonal.slopeC_pos\tLp.Bounds.series_sum\nLp.Eligible.split\tLp.split_prefix\nLp.EulerLambda.log_ratio_sum\tLp.Bounds.euler_series_lt\nLp.FourierTail.W_convolution\tLp.Density.chartFrame\nLp.FourierTail.W_convolution\tLp.FourierTail.diagonal_marginal\nLp.FourierTail.W_convolution\tLp.FourierTail.normalized_by_density\nLp.FourierTail.chi_L1\tLp.FourierTail.chi_second_bound\nLp.FourierTail.chi_expectation\tLp.FourierTail.standard_law\nLp.FourierTail.chi_second_bound\tLp.FourierTail.chi_second_formula\nLp.FourierTail.chi_second_bound\tLp.FourierTail.int_g2\nLp.FourierTail.chi_second_formula\tLp.FourierTail.dg2\nLp.FourierTail.chi_second_formula\tLp.FourierTail.second_derivative_integrable\nLp.FourierTail.convolution_inversion\tLp.FourierTail.marginal_zero_all\nLp.FourierTail.diagonal_inversion\tLp.FourierTail.convolution_inversion\nLp.FourierTail.inversion_unit\tLp.FourierTail.real_inversion_all\nLp.FourierTail.marginal_scaled\tLp.Layers.prelim_density\nLp.FourierTail.marginal_zero_all\tLp.FourierTail.productChi_L1\nLp.FourierTail.normalized_by_density\tLp.FourierTail.density_scaled\nLp.FourierTail.normalized_by_density\tLp.FourierTail.marginal_scaled\nLp.FourierTail.productChi_L1\tLp.FourierTail.chi_L1\nLp.FourierTail.standard_density\tLp.FourierTail.standard_moment\nLp.FourierTail.standard_density\tLp.FourierTail.variance_formula\nLp.FourierTail.standard_moment\tLp.Mixing.raw_moment\nLp.FourierTail.variance_formula\tLp.Mixing.density_moment\nLp.Introduction.A_C1\tLp.Layers.LocalArea.A_C1\nLp.Introduction.A_C1_squared\tLp.Introduction.A_C1\nLp.Introduction.arc_bound_area\tLp.Introduction.arc_bound_from\nLp.Introduction.arc_bound_from\tLp.arc_by_dimension\nLp.Introduction.arc_local_area\tLp.sphere_local_iff\nLp.Introduction.comparison_except_one_of\tLp.Bounds.at_most_one\nLp.Introduction.consequences_of\tLp.Introduction.arc_bound_area\nLp.Introduction.consequences_of\tLp.Introduction.arc_local_area\nLp.Introduction.consequences_of\tLp.Introduction.diagonal_all_iff\nLp.Introduction.consequences_of\tLp.Introduction.diagonal_asymptotic\nLp.Introduction.consequences_of\tLp.Introduction.diagonal_limit\nLp.Introduction.consequences_of\tLp.Introduction.eventual_unique\nLp.Introduction.consequences_of\tLp.Introduction.finite_maximum\nLp.Introduction.consequences_of\tLp.Introduction.konig\nLp.Introduction.consequences_of\tLp.Introduction.maximalVolume\nLp.Introduction.consequences_of\tLp.Introduction.planar_formula\nLp.Introduction.consequences_of\tLp.Introduction.sharp\nLp.Introduction.consequences_of\tLp.Numerical.lowdiag\nLp.Introduction.consequences_of\tLp.diag\nLp.Introduction.consequences_of\tLp.padding\nLp.Introduction.consequences_of\tLp.scale\nLp.Introduction.consequences_of\tLp.sectionVol\nLp.Introduction.diagonal_all_iff\tLp.Orbit\nLp.Introduction.diagonal_all_iff\tLp.arc\nLp.Introduction.diagonal_asymptotic\tLp.plane\nLp.Introduction.diagonal_limit\tLp.wn\nLp.Introduction.diagonal_threshold\tLp.thresholds_proved\nLp.Introduction.dimension_free\tLp.Introduction.dimension_free_le\nLp.Introduction.dimension_free\tLp.Introduction.padding_exists\nLp.Introduction.dimension_free\t_private.Introduction.0.Lp.Introduction.zero_excludes_diagonal\nLp.Introduction.finite_attained_limit\tLp.Introduction.finite_maximum\nLp.Introduction.finite_maximum\tLp.Introduction.dimension_free\nLp.Introduction.finite_maximum\tLp.Maximizes\nLp.Introduction.finite_maximum\tLp.Planar.diagonal_max\nLp.Introduction.finite_maximum\tLp.maximum_attained\nLp.Introduction.konig\tLp.Introduction.diagonal_threshold\nLp.Introduction.normalized_pair_value\t_private.IntroConstants.0.Lp.Introduction.line_volume\nLp.Introduction.planar_area\tLp.Planar.length\nLp.Introduction.planar_formula\tLp.Introduction.normalized_pair_value\nLp.Introduction.planar_formula\tLp.Introduction.planar_area\nLp.Introduction.planar_formula\tLp.Planar.diag_length\nLp.Introduction.planar_formula\tLp.Planar.sharp_length\nLp.Layers.LocalArea.A_C1\tLp.Layers.LocalArea.J_C1\nLp.Layers.LocalArea.A_joint\tLp.Layers.LocalArea.J_joint\nLp.Layers.LocalArea.A_joint\tLp.Layers.LocalArea.has_pivot\nLp.Layers.LocalArea.F_majorized\tLp.Layers.LocalArea.gaussian_control\nLp.Layers.LocalArea.J_C1\tLp.Layers.LocalArea.DF_bound\nLp.Layers.LocalArea.J_C1\tLp.Layers.LocalArea.J_deriv\nLp.Layers.LocalArea.J_C1\tLp.Layers.LocalArea.weighted_int\nLp.Layers.LocalArea.J_joint\tLp.Layers.LocalArea.F_majorized\nLp.Layers.LocalArea.sphere_continuous\tLp.Layers.LocalArea.A_joint\nLp.Layers.density_identity\tLp.Layers.section_density\nLp.Layers.density_scale\tLp.Layers.axis_density\nLp.Layers.density_scale\tLp.Layers.axis_volume\nLp.Layers.f_cont\tLp.Layers.f_deriv\nLp.Layers.pair_kernel\tLp.PairOverlap.pair_spec\nLp.Layers.pair_realizes\tLp.Layers.pair_kernel\nLp.Layers.prelim_density\tLp.Layers.remainder_cons_density\nLp.Layers.remainder_cons_density\tLp.Layers.event_density\nLp.Layers.section_density\tLp.Density.Z_section\nLp.Layers.section_density\tLp.Layers.chart_integral\nLp.Layers.sweep_eq\tLp.Layers.offset_remainder\nLp.Layers.triple_kernel\tLp.Triple.velocity_by_layers\nLp.Layers.triple_kernel\tLp.Triple.velocity_strict\nLp.Layers.triple_realizes\tLp.Layers.triple_kernel\nLp.LogDerivative.log_pair_eq\tLp.W_two_eq\nLp.Low.AllDim.D_normalized\tLp.Low.D_raw\nLp.Low.AllDim.F_binomial\tLp.Low.AllDim.F_step\nLp.Low.AllDim.F_step\tLp.Low.AllDim.D_normalized\nLp.Low.AllDim.F_step\tLp.Low.AllDim.raw_formula\nLp.Low.AllDim.F_step\tLp.Low.AllDim.scaledSum\nLp.Low.AllDim.F_step\tLp.Low.AllDim.scaledSum_raw\nLp.Low.AllDim.L_integral\tLp.Low.AllDim.ratios_after_time\nLp.Low.AllDim.L_jensen\tLp.Low.AllDim.jensen_shifted\nLp.Low.AllDim.L_ratio\tLp.Low.AllDim.finite_simplex\nLp.Low.AllDim.L_ratio\tLp.Low.AllDim.nested_simplex\nLp.Low.AllDim.L_ratio\tLp.Low.AllDim.original_ratio\nLp.Low.AllDim.U_power\tLp.Low.AllDim.sample_signed\nLp.Low.AllDim.U_reflected_integral\tLp.Low.AllDim.U_reflection\nLp.Low.AllDim.binomial_expectation\tLp.Low.AllDim.F_binomial\nLp.Low.AllDim.binomial_expectation\tLp.Low.AllDim.normalized_cut\nLp.Low.AllDim.box_ray_expansion\tLp.Low.AllDim.ray_box\nLp.Low.AllDim.collapse\tLp.Low.AllDim.finite_jensen\nLp.Low.AllDim.first_box\tLp.Low.box_mixture\nLp.Low.AllDim.jensen_shifted\tLp.Low.AllDim.collapse\nLp.Low.AllDim.joint_slice\tLp.Low.AllDim.radius_ratio\nLp.Low.AllDim.joint_slice\tLp.Low.AllDim.ratio_substitution\nLp.Low.AllDim.original_ratio\tLp.Low.AllDim.L_integral\nLp.Low.AllDim.original_ratio\tLp.Low.AllDim.L_jensen\nLp.Low.AllDim.original_ratio\tLp.Low.AllDim.L_one_exact\nLp.Low.AllDim.radius_ratio\tLp.Low.AllDim.normalized_ratio\nLp.Low.AllDim.ratio_det\tLp.Low.ratio_jacobian\nLp.Low.AllDim.ratio_differential\tLp.Low.ratio_deriv\nLp.Low.AllDim.ratio_substitution\tLp.Low.AllDim.ratio_det\nLp.Low.AllDim.ratio_substitution\tLp.Low.AllDim.ratio_differential\nLp.Low.AllDim.ratio_substitution\tLp.Low.AllDim.ratio_image\nLp.Low.AllDim.ratio_substitution\tLp.Low.AllDim.ratio_injective\nLp.Low.AllDim.ratio_substitution\tLp.Low.AllDim.sample_formula\nLp.Low.AllDim.ratios_after_time\tLp.Low.AllDim.joint_integrable\nLp.Low.AllDim.ratios_after_time\tLp.Low.AllDim.joint_slice\nLp.Low.AllDim.ratios_after_time\tLp.Low.AllDim.time_moment\nLp.Low.AllDim.raw_formula\tLp.Low.AllDim.raw_ray\nLp.Low.AllDim.raw_formula\tLp.Low.AllDim.ray_convolution\nLp.Low.AllDim.raw_ray\tLp.Low.AllDim.box_ray_expansion\nLp.Low.AllDim.raw_ray\tLp.Low.AllDim.first_box\nLp.Low.AllDim.ray_box\tLp.Low.AllDim.translated_closed\nLp.Low.AllDim.sample_formula\tLp.Low.AllDim.sample_density\nLp.Low.AllDim.sample_integral\tLp.Low.exp_power_map\nLp.Low.AllDim.sample_integral\tLp.Low.radii\nLp.Low.AllDim.scaledSum_raw\tLp.Low.scaled_density\nLp.Low.Cubic.L2_triangle\tLp.Low.Cubic.l2_pair\nLp.Low.Cubic.L3_ge_L2\tLp.Low.Cubic.l2_tail\nLp.Low.Cubic.L3_ge_L2\tLp.Low.Cubic.norm_power\nLp.Low.Cubic.cubic_upper\tLp.Low.Cubic.signed_cs\nLp.Low.Cubic.lower_eval\tLp.Low.Cubic.root_lower\nLp.Low.Cubic.norm_power\tLp.Low.Cubic.signed_pair\nLp.Low.Cubic.rms_lower\tLp.Low.Cubic.truncated_shift\nLp.Low.Cubic.root_bounds\tLp.Low.Cubic.cubic_upper\nLp.Low.Cubic.root_lower\tLp.Low.Cubic.rms_lower\nLp.Low.Cubic.truncated_shift\tLp.Low.Cubic.L2_triangle\nLp.Low.Cubic.truncated_shift\tLp.Low.Cubic.L3_ge_L2\nLp.Low.Cubic.truncated_shift\tLp.Low.Cubic.symmetric_shift\nLp.Low.Cubic.upper_eval\tLp.Low.Cubic.root_bounds\nLp.Low.Cubic.upper_eval\tLp.Low.signed_22_4\nLp.Low.DY_bounds\tLp.Low.DY_formula\nLp.Low.DY_bounds\tLp.Low.Dmoments\nLp.Low.DY_bounds\tLp.Low.Dweight_valid\nLp.Low.DY_bounds\tLp.Low.dpow_bounds\nLp.Low.DY_formula\tLp.Low.AllDim.L_ratio\nLp.Low.DY_formula\tLp.Low.AllDim.pref_product\nLp.Low.D_lower_near\tLp.Low.L3_mono\nLp.Low.Dweight_valid\tLp.Low.Dmass\nLp.Low.F3\tLp.Low.Sample.moment2\nLp.Low.F4\tLp.Low.Sample.U_middle_four\nLp.Low.F4\tLp.Low.Sample.moment3\nLp.Low.F5\tLp.Low.AllDim.U\nLp.Low.F5\tLp.Low.AllDim.binomial_expectation\nLp.Low.F5\tLp.Low.Sample.U_paired\nLp.Low.F5\tLp.Low.Sample.moment4\nLp.Low.F_left3\tLp.Low.F3\nLp.Low.F_left4\tLp.Low.Cubic.lower_eval\nLp.Low.F_left4\tLp.Low.F4\nLp.Low.F_right4\tLp.Low.Cubic.upper_eval\nLp.Low.F_right5\tLp.Low.F5\nLp.Low.L3_mono\tLp.Low.compare_integrals\nLp.Low.L3_mono\tLp.Low.conditional\nLp.Low.L3_mono\tLp.Low.exp_comp\nLp.Low.L3_mono\tLp.Low.exponential\nLp.Low.L3_mono\tLp.Low.likelihood_order\nLp.Low.L3_mono\tLp.Low.moment\nLp.Low.L3_mono\tLp.Low.radii\nLp.Low.L3_mono\tLp.Low.tilt\nLp.Low.L3_mono\tLp.Low.weighted_mean\nLp.Low.L4_dirichlet\tLp.Low.tetra_factorial_lt\nLp.Low.L5_dirichlet\tLp.Low.tetra_factorial_lt\nLp.Low.L_order\tLp.Low.AllDim.U\nLp.Low.L_order\tLp.Low.L_expectation\nLp.Low.L_order\tLp.Low.U_step\nLp.Low.L_order\tLp.Low.exponential\nLp.Low.L_order\tLp.Low.negative_cut_int\nLp.Low.L_order\tLp.Overlap.J\nLp.Low.Sample.U_complement\tLp.Low.AllDim.U_reflected_integral\nLp.Low.Sample.U_middle\tLp.Low.AllDim.middle\nLp.Low.Sample.U_middle_four\tLp.Low.Sample.U_middle\nLp.Low.Sample.U_middle_four\tLp.Low.Sample.V3_expectation\nLp.Low.Sample.U_paired\tLp.Low.AllDim.pair_reflected\nLp.Low.Sample.U_paired\tLp.Low.Sample.U_complement\nLp.Low.Sample.U_poly\tLp.Low.AllDim.U_power\nLp.Low.Sample.U_poly\tLp.Low.Sample.Y\nLp.Low.Sample.U_poly\tLp.Low.Sample.Y_centered\nLp.Low.Sample.Y_centered\tLp.Low.Sample.Y_moment\nLp.Low.Sample.Y_centered\tLp.Low.Sample.sample_mean\nLp.Low.Sample.coordinate_moment\tLp.Low.R_moment\nLp.Low.Sample.coordinate_moment\tLp.Low.d_moment\nLp.Low.Sample.moment4\tLp.Low.Sample.U_poly\nLp.Low.Sample.sample_mean\tLp.Low.Sample.coordinate_moment\nLp.Low.centered_linear\tLp.Low.centered_poly_law\nLp.Low.centered_poly_law\tLp.Low.move_centered\nLp.Low.conditional\tLp.Low.payoff\nLp.Low.correction_interval\tLp.Low.L_nonneg\nLp.Low.correction_interval\tLp.Low.L_order\nLp.Low.corrections_lower\tLp.Low.L_nonneg\nLp.Low.corrections_upper\tLp.Low.L\nLp.Low.corrections_upper\tLp.Low.L_order\nLp.Low.corrections_upper\tLp.Low.correction_interval\nLp.Low.d_moment\tLp.Low.R_poly\nLp.Low.exp_comp\tLp.Low.exp_power_map\nLp.Low.likelihood_order\tLp.Low.conditional_mono\nLp.Low.likelihood_order\tLp.Low.tilt_ratio_mono\nLp.Low.low_table\tLp.Low.DY_bounds\nLp.Low.low_table\tLp.Low.D_lower_near\nLp.Low.low_table\tLp.Low.F_left3\nLp.Low.low_table\tLp.Low.F_left4\nLp.Low.low_table\tLp.Low.F_left5\nLp.Low.low_table\tLp.Low.F_right4\nLp.Low.low_table\tLp.Low.F_right5\nLp.Low.low_table\tLp.Low.L\nLp.Low.low_table\tLp.Low.L4_dirichlet\nLp.Low.low_table\tLp.Low.L5_dirichlet\nLp.Low.low_table\tLp.Low.corrections_lower\nLp.Low.low_table\tLp.Low.corrections_upper\nLp.Low.low_table\tLp.Low.m\nLp.Low.low_table\tLp.Numerical.at7_4\nLp.Low.low_tests\tLp.Low.low_table\nLp.Low.low_tests\tLp.Numerical.endpoints3\nLp.Low.low_tests\tLp.Numerical.ten\nLp.Low.move_centered\tLp.Low.R_centered\nLp.Low.negative_cut_int\tLp.Low.AllDim.sample_integral\nLp.Low.quartic_law\tLp.Low.centered_linear\nLp.Low.quartic_law\tLp.Low.centered_n\nLp.Low.scaled_density\tLp.Low.radius_probability\nLp.Low.signed_22_4\tLp.Low.quartic_law\nLp.Low.simplexThree_le\tLp.Low.product_simplex\nLp.Low.simplex_dirichlet\tLp.Low.simplexThree_formula\nLp.Low.simplex_dirichlet\tLp.Low.simplexThree_le\nLp.Low.tetra_factorial\tLp.Low.tetra_moment\nLp.Low.tetra_factorial_lt\tLp.Low.tetra_factorial\nLp.Low.tetra_moment\tLp.Low.simplex_dirichlet\nLp.Low.tilt_ratio_mono\tLp.Low.tilt_ratio_strict\nLp.Mixing.betaAvg_one\tLp.Mixing.joint_beta_gamma\nLp.Mixing.beta_gamma_avg\tLp.Mixing.joint_beta_gamma_integrable\nLp.Mixing.density_moment\tLp.Mixing.abs_power_gamma_pos\nLp.Mixing.joint_beta_gamma_integrable\t_private.RadialBeta.0.Lp.Mixing.joint_slice\nLp.Mixing.radial_beta\tLp.Mixing.beta_gamma_avg\nLp.Moments.Euler.first_product\tLp.Moments.Euler.gamma_limit_open\nLp.Moments.Euler.gamma_limit\tLp.Moments.Euler.gamma_limit_open\nLp.Moments.Euler.log_derivative\tLp.Moments.Euler.log_limit\nLp.Moments.Euler.log_derivative\tLp.Moments.Euler.uniform_open\nLp.Moments.Euler.log_limit\tLp.Moments.Euler.first_product\nLp.Moments.Euler.ratio_strict\tLp.Moments.Euler.second_product\nLp.Moments.Euler.ratio_strict\tLp.Moments.Euler.second_strict\nLp.Moments.Euler.second_product\tLp.Moments.Euler.gamma_limit\nLp.Moments.Euler.series_closed\tLp.Moments.Euler.log_derivative\nLp.Moments.log_deriv\tLp.Moments.Euler.series_closed\nLp.Moments.log_rate_strict\tLp.Moments.log_strict\nLp.Numerical.BoundsConclusion\tLp.Bounds.UniqueMaximum\nLp.Numerical.BoundsConclusion\tLp.Numerical.Bp\nLp.Numerical.C_p10\tLp.Moments.C_strict\nLp.Numerical.C_p10\tLp.Moments.endpoints\nLp.Numerical.C_p10\tLp.Numerical.C_sq\nLp.Numerical.H_second\tLp.Numerical.R_logGamma_second\nLp.Numerical.H_slope\tLp.Numerical.euler_second\nLp.Numerical.H_slope\tLp.Numerical.gapD_pair\nLp.Numerical.H_slope\tLp.Numerical.second_telescope\nLp.Numerical.H_slope\tLp.Numerical.telescopeU\nLp.Numerical.R_logGamma_second\tLp.Numerical.H_slope\nLp.Numerical.W_at1\tLp.Numerical.W_interval\nLp.Numerical.W_at1\tLp.Numerical.at1_0\nLp.Numerical.W_at1\tLp.Numerical.at1_3\nLp.Numerical.W_interval\tLp.Numerical.W_sq\nLp.Numerical.W_interval\tLp.Numerical.manuscript_pi\nLp.Numerical.W_interval\tLp.W_two_positive\nLp.Numerical.actual_crossings\tLp.Moments.theta_strict\nLp.Numerical.actual_crossings\tLp.manuscript_crossing\nLp.Numerical.appendix\tLp.Appendix.asymptotic_thresholds\nLp.Numerical.appendix\tLp.Numerical.cor_bounds\nLp.Numerical.appendix\tLp.Numerical.limit_interval\nLp.Numerical.artanh_one_third\tLp.Numerical.artanh_log\nLp.Numerical.at1_0\tLp.Numerical.check_power\nLp.Numerical.at1_3\tLp.Numerical.check_m\nLp.Numerical.at7_4\tLp.Numerical.check_m\nLp.Numerical.check_m\tLp.Numerical.exp_at\nLp.Numerical.check_m\tLp.Numerical.log_m_bounds\nLp.Numerical.check_m\tLp.Numerical.numerical_log_range\nLp.Numerical.check_power\tLp.Numerical.manuscript_log2\nLp.Numerical.cor_bounds\tLp.Bounds.low_values\nLp.Numerical.cor_bounds\tLp.Low.low_tests\nLp.Numerical.cor_bounds\tLp.Numerical.actual_crossings\nLp.Numerical.cor_bounds\tLp.Numerical.high_at_crossing\nLp.Numerical.cor_bounds\tLp.Numerical.lowdiag\nLp.Numerical.cor_bounds\tLp.Numerical.sixth\nLp.Numerical.delta_lower\tLp.Numerical.delta_pos_of_convex\nLp.Numerical.delta_pos_of_convex\tLp.Numerical.delta_nonneg\nLp.Numerical.delta_upper\tLp.Numerical.delta_square\nLp.Numerical.endpoints3\tLp.Numerical.theta_at4\nLp.Numerical.euler_second\tLp.Numerical.euler_psi\nLp.Numerical.exp_at\tLp.Numerical.exp_fifth\nLp.Numerical.high_at_crossing\tLp.Numerical.Bn_at_crossing\nLp.Numerical.limit_interval\tLp.Numerical.W_at0\nLp.Numerical.limit_interval\tLp.Numerical.W_at1\nLp.Numerical.locate_dimension\tLp.Bounds.compare_threshold\nLp.Numerical.log_bounds\tLp.Numerical.A_bounds\nLp.Numerical.log_bounds\tLp.Numerical.artanh_log\nLp.Numerical.log_m_bounds\tLp.Numerical.error_bounds_full\nLp.Numerical.log_m_bounds\tLp.Numerical.term_bounds\nLp.Numerical.lowdiag\tLp.Bounds.low_intervals\nLp.Numerical.lowdiag\tLp.Low.low_tests\nLp.Numerical.lowdiag\tLp.Numerical.actual_crossings\nLp.Numerical.numerical_log_range\tLp.Numerical.H_second\nLp.Numerical.numerical_log_range\tLp.Numerical.H_slope\nLp.Numerical.numerical_log_range\tLp.Numerical.T\nLp.Numerical.numerical_log_range\tLp.Numerical.T_U\nLp.Numerical.numerical_log_range\tLp.Numerical.delta_bounds_convex\nLp.Numerical.numerical_log_range\tLp.Numerical.delta_lower\nLp.Numerical.numerical_log_range\tLp.Numerical.delta_upper\nLp.Numerical.numerical_log_range\tLp.Numerical.shifted_ratio\nLp.Numerical.second_telescope\tLp.Numerical.R_second_step\nLp.Numerical.sharpComparison_of\tLp.Numerical.locate_dimension\nLp.Numerical.sharpComparison_of\tLp.Numerical.locate_dimension_four\nLp.Numerical.sixth\tLp.Arc.Fourier.uniformdiag\nLp.Numerical.sixth\tLp.Numerical.Bn\nLp.Numerical.sixth\tLp.Numerical.Bn_sign\nLp.Numerical.sixth\tLp.Numerical.ten\nLp.Numerical.ten\tLp.Numerical.theta_at2\nLp.Numerical.term_bounds\tLp.Numerical.log_bounds\nLp.Numerical.theta_at2\tLp.Numerical.theta_interval\nLp.Numerical.theta_at4\tLp.Numerical.theta_interval\nLp.Numerical.theta_interval\tLp.Numerical.theta_eq\nLp.Numerical.theta_p10\tLp.Numerical.theta_p10_strict\nLp.Overlap.L_analytic\tLp.Overlap.analytic_inverse_exists\nLp.Overlap.L_pos\tLp.Overlap.upper\nLp.Overlap.M_continuous\tLp.Overlap.M_origin\nLp.Overlap.M_origin\tLp.Overlap.minus_at_zero\nLp.Overlap.M_pos\tLp.Overlap.L_pos\nLp.Overlap.M_unit_deriv\tLp.Overlap.M_unit_identity\nLp.Overlap.M_unit_identity\tLp.Overlap.M_unit_log\nLp.Overlap.Manuscript.F_derivative\tLp.Overlap.avg_deriv\nLp.Overlap.Manuscript.F_derivative\tLp.Overlap.normalized_avg\nLp.Overlap.Manuscript.F₁_zero\tLp.Overlap.Manuscript.h_first_zero\nLp.Overlap.Manuscript.K_deriv\tLp.Overlap.Manuscript.integralK_deriv\nLp.Overlap.Manuscript.L_hasDerivAt_one\tLp.Overlap.Manuscript.endpoint_slopes\nLp.Overlap.Manuscript.L_odd_factor\tLp.Overlap.Manuscript.L_odd_inverse\nLp.Overlap.Manuscript.L_odd_factor\tLp.Overlap.Manuscript.oddL\nLp.Overlap.Manuscript.L_odd_factor\tLp.Overlap.analytic_odd_factor\nLp.Overlap.Manuscript.L_odd_inverse\tLp.Overlap.analytic_inverse_exists\nLp.Overlap.Manuscript.M_extension\tLp.Overlap.L_analytic\nLp.Overlap.Manuscript.M_extension\tLp.Overlap.Manuscript.L_odd_factor\nLp.Overlap.Manuscript.N_AC\tLp.Overlap.Manuscript.branches_C1\nLp.Overlap.Manuscript.N_deriv\tLp.Overlap.Dplus_identity\nLp.Overlap.Manuscript.Q_diff\tLp.Overlap.Manuscript.Q_density_scaled\nLp.Overlap.Manuscript.Q_diff\tLp.Overlap.Manuscript.denominator_int_deriv\nLp.Overlap.Manuscript.Q_lt_W\tLp.Overlap.Manuscript.Q_lt_middle\nLp.Overlap.Manuscript.Q_lt_W\tLp.Overlap.Q_estimate\nLp.Overlap.Manuscript.Q_lt_middle\tLp.Overlap.Manuscript.second_moment_direct\nLp.Overlap.Manuscript.Q_lt_middle\tLp.Overlap.first_moment_coeff\nLp.Overlap.Manuscript.Q_lt_middle\tLp.Overlap.phi0_lower\nLp.Overlap.Manuscript.Q_lt_middle\tLp.Overlap.slope_nonpos\nLp.Overlap.Manuscript.Q_parts\tLp.Overlap.edge_integrable\nLp.Overlap.Manuscript.Q_parts\tLp.Overlap.primitiveQ_deriv\nLp.Overlap.Manuscript.Q_upper\tLp.Overlap.Manuscript.Q_negative_of_T_le\nLp.Overlap.Manuscript.Q_upper\tLp.Overlap.Manuscript.Q_pos_unit\nLp.Overlap.Manuscript.Q_upper\tLp.Overlap.Manuscript.strict_gap\nLp.Overlap.Manuscript.Q_upper\tLp.Overlap.Manuscript.weighted\nLp.Overlap.Manuscript.Q_upper\tLp.Overlap.delta_range\nLp.Overlap.Manuscript.Q_upper\tLp.Overlap.gap_gt\nLp.Overlap.Manuscript.Q_upper\tLp.Overlap.threshold_range\nLp.Overlap.Manuscript.U_absolute\tLp.Overlap.Manuscript.U_tonelli\nLp.Overlap.Manuscript.U_compare\tLp.Overlap.Manuscript.dilate_N\nLp.Overlap.Manuscript.U_cont_pos\tLp.Overlap.Manuscript.U_global\nLp.Overlap.Manuscript.U_deriv\tLp.Overlap.Manuscript.U_expectations_ae\nLp.Overlap.Manuscript.U_deriv\tLp.Overlap.Manuscript.U_recovers\nLp.Overlap.Manuscript.U_deriv\tLp.Overlap.Manuscript.regularSlope_cont\nLp.Overlap.Manuscript.U_deriv\tLp.Overlap.Manuscript.scaleMean\nLp.Overlap.Manuscript.U_deriv\tLp.Overlap.Manuscript.slope_ae\nLp.Overlap.Manuscript.U_expectations_ae\tLp.Overlap.Manuscript.negNSlope_scale\nLp.Overlap.Manuscript.U_global\tLp.Overlap.Manuscript.U_absolute\nLp.Overlap.Manuscript.U_recovers\tLp.Overlap.Manuscript.U_deriv_ae_Ioc\nLp.Overlap.Manuscript.U_tonelli\tLp.Overlap.Manuscript.negNSlope_integral\nLp.Overlap.Manuscript.U_tonelli\tLp.Overlap.Manuscript.u_from_absolute\nLp.Overlap.Manuscript.V_calculus\tLp.Overlap.Manuscript.M_extension\nLp.Overlap.Manuscript.V_calculus\tLp.Overlap.vTerm_deriv\nLp.Overlap.Manuscript.V_compare\tLp.Overlap.Manuscript.dilate_M\nLp.Overlap.Manuscript.V_deriv\tLp.Overlap.Manuscript.V_calculus\nLp.Overlap.Manuscript.WQ_positive_unit\tLp.Overlap.Manuscript.WQ_positive\nLp.Overlap.Manuscript.W_deriv\tLp.Overlap.Manuscript.K_deriv\nLp.Overlap.Manuscript.W_deriv\tLp.Overlap.Manuscript.W_expansion\nLp.Overlap.Manuscript.W_deriv\tLp.Overlap.Manuscript.loss_int_deriv\nLp.Overlap.Manuscript.W_expansion\tLp.Overlap.Manuscript.W_untruncated\nLp.Overlap.Manuscript.W_expansion\tLp.Overlap.Manuscript.fullLoss_normalize\nLp.Overlap.Manuscript.W_expansion\tLp.Overlap.residue_integral\nLp.Overlap.Manuscript.Y_analytic\tLp.Overlap.Manuscript.Y_series\nLp.Overlap.Manuscript.Y_equation\tLp.Overlap.Manuscript.X_derivative\nLp.Overlap.Manuscript.Y_equation\tLp.Overlap.Manuscript.dot_Y_raw\nLp.Overlap.Manuscript.Y_pos\tLp.Overlap.Manuscript.Y_equation\nLp.Overlap.Manuscript.Y_pos\tLp.Overlap.Manuscript.Y_zero\nLp.Overlap.Manuscript.Y_series\tLp.Overlap.Manuscript.stretch_series\nLp.Overlap.Manuscript.Y_series\tLp.Overlap.Manuscript.stretch_series_order\nLp.Overlap.Manuscript.analyticIdentities\tLp.Overlap.K_pos\nLp.Overlap.Manuscript.analyticIdentities\tLp.Overlap.Manuscript.Q_density\nLp.Overlap.Manuscript.analyticIdentities\tLp.Overlap.Manuscript.Q_diff\nLp.Overlap.Manuscript.analyticIdentities\tLp.Overlap.Manuscript.Q_log_derivative\nLp.Overlap.Manuscript.analyticIdentities\tLp.Overlap.Manuscript.Q_parts\nLp.Overlap.Manuscript.arcThree_second\tLp.Overlap.Manuscript.lambda_h\nLp.Overlap.Manuscript.assemble\tLp.Overlap.Manuscript.phi_mono\nLp.Overlap.Manuscript.assemble\tLp.Overlap.Manuscript.phi_sub_anti\nLp.Overlap.Manuscript.assemble\tLp.Overlap.Manuscript.phi_tangent\nLp.Overlap.Manuscript.assemble\tLp.Overlap.Manuscript.wStar_strict_sharp\nLp.Overlap.Manuscript.assemble\tLp.Overlap.star_mono\nLp.Overlap.Manuscript.assemble\tLp.Overlap.tangent_parts\nLp.Overlap.Manuscript.beta_comparison\tLp.Overlap.Manuscript.crossings\nLp.Overlap.Manuscript.beta_comparison\tLp.Overlap.Manuscript.psi_convex\nLp.Overlap.Manuscript.beta_comparison\tLp.Overlap.Manuscript.signed_psi\nLp.Overlap.Manuscript.boundary_zero\tLp.Overlap.Manuscript.raw_bounds\nLp.Overlap.Manuscript.branches_absolute\tLp.Overlap.Manuscript.L_absolute\nLp.Overlap.Manuscript.branches_absolute\tLp.Overlap.Manuscript.N_absolute\nLp.Overlap.Manuscript.contact\tLp.Overlap.Manuscript.Q_lt_W\nLp.Overlap.Manuscript.contact\tLp.Overlap.Manuscript.Q_upper\nLp.Overlap.Manuscript.contact\tLp.Overlap.Manuscript.WQ_positive_unit\nLp.Overlap.Manuscript.contact\tLp.Overlap.W_bounds\nLp.Overlap.Manuscript.critical\tLp.Overlap.Manuscript.contact\nLp.Overlap.Manuscript.critical\tLp.Overlap.Manuscript.criticalInputs\nLp.Overlap.Manuscript.critical\tLp.Overlap.diff_identity\nLp.Overlap.Manuscript.critical\tLp.Overlap.target\nLp.Overlap.Manuscript.criticalInputs\tLp.Overlap.Manuscript.analyticIdentities\nLp.Overlap.Manuscript.criticalInputs\tLp.Overlap.Manuscript.assemble\nLp.Overlap.Manuscript.critical_difference\tLp.Overlap.Manuscript.U_deriv\nLp.Overlap.Manuscript.critical_difference\tLp.Overlap.Manuscript.V_deriv\nLp.Overlap.Manuscript.critical_difference\tLp.Overlap.Manuscript.overlap_curvature\nLp.Overlap.Manuscript.critical_difference\tLp.Overlap.Manuscript.twice_differentiable\nLp.Overlap.Manuscript.critical_difference\tLp.Overlap.fullLoss\nLp.Overlap.Manuscript.critical_difference\tLp.Overlap.qMean\nLp.Overlap.Manuscript.crossings\tLp.Overlap.Manuscript.ratio_ends\nLp.Overlap.Manuscript.crossings\tLp.Overlap.Manuscript.ratio_monotone\nLp.Overlap.Manuscript.curvature_proved\tLp.Layers.f\nLp.Overlap.Manuscript.curvature_proved\tLp.Overlap.Manuscript.F_derivative\nLp.Overlap.Manuscript.curvature_proved\tLp.Overlap.Manuscript.arcThree_second\nLp.Overlap.Manuscript.curvature_proved\tLp.Overlap.Manuscript.wtwo_curvature\nLp.Overlap.Manuscript.curvature_proved\tLp.log_lambdaZero\nLp.Overlap.Manuscript.delta_between_limits\tLp.Overlap.Manuscript.delta_endpoints\nLp.Overlap.Manuscript.delta_coefficient\tLp.Overlap.Manuscript.L_odd_factor\nLp.Overlap.Manuscript.delta_endpoints\tLp.Overlap.Manuscript.delta_strictMono\nLp.Overlap.Manuscript.delta_even_series\tLp.Overlap.Manuscript.delta_coefficient\nLp.Overlap.Manuscript.delta_local_increment\tLp.Overlap.Manuscript.delta_between_limits\nLp.Overlap.Manuscript.delta_strictMono\tLp.Overlap.Manuscript.wStar_strict_lower\nLp.Overlap.Manuscript.denominator_int_deriv\tLp.Overlap.Manuscript.scaled_bounds\nLp.Overlap.Manuscript.density_moments\tLp.Overlap.beta_rec\nLp.Overlap.Manuscript.dilate_M\tLp.Overlap.Manuscript.log_dilation_incr\nLp.Overlap.Manuscript.dilate_N\tLp.Overlap.Manuscript.dilate_N_before\nLp.Overlap.Manuscript.dilate_N_before\tLp.Overlap.Manuscript.log_reciprocal_decr\nLp.Overlap.Manuscript.dilate_N_before\tLp.Overlap.NM_decr\nLp.Overlap.Manuscript.dot_Y_raw\tLp.Overlap.Manuscript.dot_stretch\nLp.Overlap.Manuscript.energy_identity\tLp.Overlap.Manuscript.h_second_zero\nLp.Overlap.Manuscript.enhanced_at\tLp.Overlap.stretch_transform\nLp.Overlap.Manuscript.enhanced_deriv\tLp.Overlap.stretch_deriv\nLp.Overlap.Manuscript.enhanced_log_deriv\tLp.Overlap.Manuscript.dot_coordinates\nLp.Overlap.Manuscript.enhanced_log_deriv\tLp.Overlap.delta_deriv\nLp.Overlap.Manuscript.enhanced_lt\tLp.Overlap.Manuscript.Y_analytic\nLp.Overlap.Manuscript.enhanced_lt\tLp.Overlap.Manuscript.Yflow\nLp.Overlap.Manuscript.enhanced_lt\tLp.Overlap.Manuscript.enhanced_deriv\nLp.Overlap.Manuscript.enhanced_lt\tLp.Overlap.Manuscript.enhanced_log_chain\nLp.Overlap.Manuscript.enhanced_lt\tLp.Overlap.Manuscript.enhanced_log_deriv\nLp.Overlap.Manuscript.enhanced_lt\tLp.Overlap.Manuscript.forward_inside\nLp.Overlap.Manuscript.enhanced_lt\tLp.Overlap.Manuscript.star_Y\nLp.Overlap.Manuscript.fourth_moment\tLp.Overlap.Manuscript.weighted_cauchy_schwarz\nLp.Overlap.Manuscript.gamma_evaluation\tLp.Overlap.Manuscript.energy_scale\nLp.Overlap.Manuscript.gamma_evaluation\tLp.Overlap.Manuscript.h_gamma\nLp.Overlap.Manuscript.h_first_zero\tLp.Overlap.lower\nLp.Overlap.Manuscript.h_second\tLp.Overlap.Manuscript.h_prime\nLp.Overlap.Manuscript.h_second_zero\tLp.Overlap.Manuscript.h_second\nLp.Overlap.Manuscript.harmonic_mean\tLp.Overlap.numerator_eq\nLp.Overlap.Manuscript.integralK_deriv\tLp.Overlap.Manuscript.integralK_smooth\nLp.Overlap.Manuscript.lambda_density\tLp.Overlap.Manuscript.gamma_evaluation\nLp.Overlap.Manuscript.lambda_h\tLp.Overlap.Manuscript.energy_identity\nLp.Overlap.Manuscript.leftExtension_deriv\tLp.Overlap.Manuscript.leftExtension_one\nLp.Overlap.Manuscript.leftExtension_deriv\tLp.Overlap.delta_one\nLp.Overlap.Manuscript.log_dilation\tLp.Overlap.Manuscript.logM\nLp.Overlap.Manuscript.log_dilation_incr\tLp.Overlap.Manuscript.log_dilation_sign\nLp.Overlap.Manuscript.log_dilation_sign\tLp.Overlap.Manuscript.log_dilation\nLp.Overlap.Manuscript.log_dilation_sign\tLp.Overlap.Manuscript.w_decreasing\nLp.Overlap.Manuscript.log_dilation_sign\tLp.Overlap.Manuscript.w_one\nLp.Overlap.Manuscript.log_dilation_sign\tLp.Overlap.Manuscript.w_positive\nLp.Overlap.Manuscript.log_reciprocal_decr\tLp.Overlap.Manuscript.log_reciprocal_sign\nLp.Overlap.Manuscript.loss_int_deriv\tLp.Overlap.Manuscript.loss_uniform\nLp.Overlap.Manuscript.loss_int_deriv\tLp.Overlap.loss_integrable\nLp.Overlap.Manuscript.loss_uniform\tLp.Overlap.Manuscript.trunc_ratio_deriv\nLp.Overlap.Manuscript.loss_uniform\tLp.Overlap.Manuscript.trunc_ratio_uniform\nLp.Overlap.Manuscript.mean_gap\tLp.Overlap.Manuscript.harmonic_mean\nLp.Overlap.Manuscript.mean_gap\tLp.Overlap.Manuscript.num_pos\nLp.Overlap.Manuscript.mean_gap\tLp.Overlap.QIdentities.estimate\nLp.Overlap.Manuscript.mean_gap\tLp.Overlap.scaled_delta\nLp.Overlap.Manuscript.moment_strict\tLp.Overlap.Manuscript.num_mass\nLp.Overlap.Manuscript.negAverage_parts\tLp.Overlap.Manuscript.boundary_zero\nLp.Overlap.Manuscript.negAverage_parts\tLp.Overlap.Manuscript.raw_parts\nLp.Overlap.Manuscript.negAverage_parts\tLp.Overlap.beta_mass\nLp.Overlap.Manuscript.negAverage_parts\t_private.Restore5Parts.0.Lp.Overlap.Manuscript.parts_limit\nLp.Overlap.Manuscript.negNSlope_integral\tLp.Overlap.Manuscript.N_AC\nLp.Overlap.Manuscript.negNSlope_scale\tLp.Overlap.Manuscript.scaled_L_derivative\nLp.Overlap.Manuscript.overlap_curvature\tLp.Overlap.Manuscript.critical\nLp.Overlap.Manuscript.phi_deriv_strict\tLp.Overlap.Manuscript.Y_lt\nLp.Overlap.Manuscript.phi_deriv_strict\tLp.Overlap.Manuscript.Y_pos\nLp.Overlap.Manuscript.phi_deriv_strict\tLp.Overlap.Manuscript.phi_series_exact\nLp.Overlap.Manuscript.phi_deriv_strict\tLp.Overlap.Manuscript.phi_slope_from_Y\nLp.Overlap.Manuscript.phi_deriv_strict\tLp.Overlap.coef_range\nLp.Overlap.Manuscript.phi_from_delta\tLp.Overlap.Manuscript.delta_even_series\nLp.Overlap.Manuscript.phi_mono\tLp.Overlap.Manuscript.phi_deriv_strict\nLp.Overlap.Manuscript.phi_mono\tLp.Overlap.Phi\nLp.Overlap.Manuscript.phi_series_exact\tLp.Overlap.Manuscript.phi_from_delta\nLp.Overlap.Manuscript.phi_slope_from_Y\tLp.Overlap.Manuscript.delta_limit_exact\nLp.Overlap.Manuscript.phi_tangent\tLp.Overlap.Manuscript.phi_full_exact\nLp.Overlap.Manuscript.psi_convex\tLp.Overlap.Manuscript.kernel_convex\nLp.Overlap.Manuscript.psi_convex\tLp.Overlap.Manuscript.psi_integral\nLp.Overlap.Manuscript.ratio\tLp.Overlap.M_pos\nLp.Overlap.Manuscript.ratio\tLp.Overlap.Manuscript.U_compare\nLp.Overlap.Manuscript.ratio\tLp.Overlap.Manuscript.V_compare\nLp.Overlap.Manuscript.ratio\tLp.Overlap.U_pos\nLp.Overlap.Manuscript.ratio\tLp.Overlap.V_pos\nLp.Overlap.Manuscript.raw_parts\tLp.Overlap.Manuscript.ac_parts_interval\nLp.Overlap.Manuscript.raw_parts\tLp.Overlap.Manuscript.raw_absolute\nLp.Overlap.Manuscript.regularSlope_cont\tLp.Overlap.Manuscript.branches_absolute\nLp.Overlap.Manuscript.regularSlope_cont\tLp.Overlap.fullLoss_bound\nLp.Overlap.Manuscript.scaleMean\tLp.Overlap.Manuscript.scaleDerivative\nLp.Overlap.Manuscript.scaled_L_derivative\tLp.Overlap.Manuscript.N_deriv\nLp.Overlap.Manuscript.scaled_bounds\tLp.Overlap.Manuscript.k_integrable\nLp.Overlap.Manuscript.scaled_bounds\tLp.Overlap.Manuscript.xi_fifth\nLp.Overlap.Manuscript.second_moment_direct\tLp.Overlap.Manuscript.beta_comparison\nLp.Overlap.Manuscript.second_moment_direct\tLp.Overlap.Manuscript.weight_decr_strict\nLp.Overlap.Manuscript.signed_moments\tLp.Overlap.Manuscript.density_moments\nLp.Overlap.Manuscript.signed_moments\tLp.Overlap.Manuscript.reference_moments\nLp.Overlap.Manuscript.signed_psi\tLp.Overlap.Manuscript.density_psi\nLp.Overlap.Manuscript.signed_psi\tLp.Overlap.Manuscript.reference_psi\nLp.Overlap.Manuscript.signed_psi\tLp.Overlap.Manuscript.signed_moments\nLp.Overlap.Manuscript.slope_ae\tLp.Overlap.Manuscript.negAverage_parts\nLp.Overlap.Manuscript.slope_ae\tLp.Overlap.Manuscript.negNSlope_integrable\nLp.Overlap.Manuscript.star_Y\tLp.Overlap.wStar_formula\nLp.Overlap.Manuscript.stretch_series\tLp.Overlap.LocalPhi.factor_origin\nLp.Overlap.Manuscript.stretch_series\tLp.Overlap.Manuscript.minus_series_order\nLp.Overlap.Manuscript.strict_gap\tLp.Overlap.Manuscript.fourth_moment\nLp.Overlap.Manuscript.strict_gap\tLp.Overlap.Manuscript.mean_gap\nLp.Overlap.Manuscript.strict_gap\tLp.Overlap.Manuscript.moment_strict\nLp.Overlap.Manuscript.trunc_ratio_deriv\tLp.Overlap.Manuscript.leftExtension_deriv\nLp.Overlap.Manuscript.trunc_ratio_uniform\tLp.Overlap.Manuscript.delta_local_increment\nLp.Overlap.Manuscript.twice_differentiable\tLp.Overlap.Manuscript.W_deriv\nLp.Overlap.Manuscript.twice_differentiable\tLp.Overlap.gain\nLp.Overlap.Manuscript.twice_differentiable\tLp.Overlap.inverse_slope\nLp.Overlap.Manuscript.twice_differentiable\tLp.Overlap.w\nLp.Overlap.Manuscript.unconditionalOverlapData\tLp.Overlap.Manuscript.U_cont_pos\nLp.Overlap.Manuscript.unconditionalOverlapData\tLp.Overlap.Manuscript.critical_difference\nLp.Overlap.Manuscript.unconditionalOverlapData\tLp.Overlap.Manuscript.ratio\nLp.Overlap.Manuscript.unconditionalOverlapData\tLp.Overlap.U_vanish\nLp.Overlap.Manuscript.unconditionalOverlapData\tLp.Overlap.V_continuous\nLp.Overlap.Manuscript.unconditionalOverlapData\tLp.Overlap.V_positive\nLp.Overlap.Manuscript.wStar_strict_sharp\tLp.Overlap.Manuscript.enhanced_at\nLp.Overlap.Manuscript.wStar_strict_sharp\tLp.Overlap.Manuscript.enhanced_lt\nLp.Overlap.Manuscript.wStar_strict_sharp\tLp.Overlap.Manuscript.phi_Y\nLp.Overlap.Manuscript.wStar_strict_sharp\tLp.Overlap.phi_delta_identity\nLp.Overlap.Manuscript.wStar_strict_sharp\tLp.Overlap.slope0_id\nLp.Overlap.Manuscript.w_decreasing\tLp.Overlap.Manuscript.right_strict\nLp.Overlap.Manuscript.w_one\tLp.Overlap.Manuscript.L_hasDerivAt_one\nLp.Overlap.Manuscript.wtwo_curvature\tLp.Overlap.Manuscript.F₁_zero\nLp.Overlap.Manuscript.wtwo_curvature\tLp.Overlap.Manuscript.arcThree_second_h\nLp.Overlap.Manuscript.wtwo_curvature\tLp.Overlap.Manuscript.lambda_density\nLp.Overlap.Manuscript.xi_fifth\tLp.Overlap.Manuscript.xi_radial\nLp.Overlap.NM_decr\tLp.Overlap.L_decr\nLp.Overlap.NM_decr\tLp.Overlap.NM_identity\nLp.Overlap.NM_decr\tLp.Overlap.diff_slope\nLp.Overlap.Q_estimate\tLp.Overlap.qTerm_bound\nLp.Overlap.U_vanish\tLp.Overlap.vanish\nLp.Overlap.U_weight_integrable\tLp.Overlap.U_cont\nLp.Overlap.V\tLp.Overlap.vTerm\nLp.Overlap.V_continuous\tLp.Overlap.M_continuous\nLp.Overlap.V_weight_integrable\tLp.Overlap.beta_averages\nLp.Overlap.W_bounds\tLp.Overlap.beta_first\nLp.Overlap.W_bounds\tLp.Overlap.gain_lower\nLp.Overlap.average_M\tLp.Overlap.h_deriv_layers\nLp.Overlap.average_N\tLp.Overlap.h_layers\nLp.Overlap.avg_deriv\tLp.Overlap.base_x\nLp.Overlap.avg_deriv\tLp.Overlap.h_deriv_bound\nLp.Overlap.avg_parts\tLp.Overlap.mul_h_int\nLp.Overlap.base_x\tLp.Curv.wt_int\nLp.Overlap.beta_first\tLp.Overlap.beta_gap\nLp.Overlap.combine_terms\tLp.Overlap.common_V\nLp.Overlap.combine_terms\tLp.Overlap.ratio_common\nLp.Overlap.combine_terms\tLp.Overlap.raw_to_U\nLp.Overlap.combine_terms\tLp.Overlap.raw_to_V\nLp.Overlap.common_V\tLp.Overlap.common_bounded\nLp.Overlap.condition_third\tLp.Layers.section_density\nLp.Overlap.density_integrable\tLp.Arc.density\nLp.Overlap.density_integrable\tLp.Overlap.U_weight_integrable\nLp.Overlap.density_integrable\tLp.Overlap.V_weight_integrable\nLp.Overlap.edge_integrable\tLp.Overlap.edge_bound\nLp.Overlap.first_moment_coeff\tLp.Overlap.beta_drop_bound\nLp.Overlap.first_moment_coeff\tLp.Overlap.moment_endpoint\nLp.Overlap.first_moment_coeff\tLp.Overlap.moment_trend\nLp.Overlap.first_moment_coeff\tLp.Overlap.slope_identity\nLp.Overlap.fold_V\tLp.Overlap.fold_gamma\nLp.Overlap.fold_gamma\tLp.Mixing.beta_gamma\nLp.Overlap.fullLoss_bound\tLp.Overlap.tangent_L\nLp.Overlap.gain\tLp.Overlap.truncArg\nLp.Overlap.gain\tLp.Overlap.truncRatio\nLp.Overlap.gain_lower\tLp.Overlap.power_drop\nLp.Overlap.gain_lower\tLp.Overlap.trunc_delta\nLp.Overlap.gap_gt\tLp.Overlap.middle_facts\nLp.Overlap.h_deriv_bound\tLp.Overlap.h_pair\nLp.Overlap.h_deriv_bound\tLp.PairOverlap.pair\nLp.Overlap.h_deriv_layers\tLp.PairOverlap.pair_deriv_layers\nLp.Overlap.h_layers\tLp.PairOverlap.pair_layers\nLp.Overlap.h_zero_pos\tLp.Overlap.h_zero\nLp.Overlap.inverse_slope\tLp.Overlap.minus_diff\nLp.Overlap.loss_integrable\tLp.Overlap.trunc_bounds\nLp.Overlap.middle_facts\tLp.Overlap.slope_pos\nLp.Overlap.minus_diff\tLp.Overlap.diff_convex\nLp.Overlap.mixedSlope_anti\tLp.Overlap.response_strict\nLp.Overlap.mul_h_int\tLp.Overlap.h_bound\nLp.Overlap.normalized_avg\tLp.Overlap.condition_third\nLp.Overlap.phi0_lower\tLp.Overlap.chord_pow\nLp.Overlap.prefactor_diff\tLp.Overlap.prefactor_smooth\nLp.Overlap.qMean\tLp.Overlap.qTerm\nLp.Overlap.qTerm\tLp.Overlap.LStar\nLp.Overlap.ratio_common\tLp.Overlap.exp_moment\nLp.Overlap.raw_to_U\tLp.Overlap.fold_U\nLp.Overlap.raw_to_V\tLp.Overlap.fold_V\nLp.Overlap.response_strict\tLp.Overlap.M_strict\nLp.Overlap.slope0_id\tLp.Overlap.cCoef_id\nLp.Overlap.tangent_L\tLp.Overlap.L_strict_left\nLp.Overlap.target\tLp.Overlap.threshold\nLp.Overlap.three_formula\tLp.Arc.weighted\nLp.Overlap.three_formula\tLp.Overlap.combine_terms\nLp.Overlap.three_formula\tLp.Overlap.h_zero_pos\nLp.Overlap.three_formula\tLp.Overlap.ratio_sub\nLp.Overlap.three_formula\tLp.Overlap.three_raw\nLp.Overlap.three_raw\tLp.Overlap.average_M\nLp.Overlap.three_raw\tLp.Overlap.average_N\nLp.Overlap.three_raw\tLp.Overlap.avg_parts\nLp.Overlap.threshold\tLp.Overlap.j\nLp.Overlap.trunc_delta\tLp.Overlap.trunc_delta_fraction\nLp.Overlap.trunc_delta_fraction\tLp.Overlap.trunc_phi_comparison\nLp.Overlap.vTerm\tLp.Overlap.M\nLp.Overlap.vTerm_deriv\tLp.Overlap.M_unit_deriv\nLp.Overlap.wStar_formula\tLp.Overlap.minus_ode\nLp.PairKernel.Profile.on_segment\tLp.PairKernel.Profile.ordered\nLp.PairKernel.Profile.strict\tLp.PairKernel.Profile.on_segment\nLp.PairKernel.StrictProfile.integral_pos\tLp.PairKernel.StrictProfile.compare\nLp.PairOverlap.geometric_integrals\tLp.PairOverlap.hi_spec\nLp.PairOverlap.geometric_integrals\tLp.PairOverlap.layer_eq\nLp.PairOverlap.geometric_integrals\tLp.PairOverlap.layer_out\nLp.PairOverlap.hi_spec\tLp.PairOverlap.energy_edge\nLp.PairOverlap.hi_spec\tLp.PairOverlap.energy_value\nLp.PairOverlap.layer_branches\tLp.PairOverlap.lo_sign\nLp.PairOverlap.layer_coords\tLp.PairOverlap.endpoint_sums\nLp.PairOverlap.layer_empty\tLp.PairOverlap.energy_min\nLp.PairOverlap.layer_eq\tLp.PairOverlap.layer_scale\nLp.PairOverlap.layer_eq\tLp.PairOverlap.layer_unit\nLp.PairOverlap.layer_identification\tLp.PairOverlap.layer_branches\nLp.PairOverlap.layer_identification\tLp.PairOverlap.layer_coords\nLp.PairOverlap.layer_integrals\tLp.PairOverlap.geometric_integrals\nLp.PairOverlap.layer_integrals\tLp.PairOverlap.layer_identification\nLp.PairOverlap.layer_out\tLp.PairOverlap.layer_empty\nLp.PairOverlap.pair_layers\tLp.PairOverlap.layer_integrals\nLp.PairOverlap.pair_spec\tLp.Overlap.mixedSlope_anti\nLp.PairOverlap.pair_spec\tLp.PairOverlap.profile_diff\nLp.PairOverlap.profile_diff\tLp.PairOverlap.test_pair_diff\nLp.PairOverlap.test_pair_diff\tLp.PairOverlap.pair_deriv\nLp.Planar.diag_length\tLp.Planar.length\nLp.Planar.diagonal_max\tLp.Planar.length_lt\nLp.Planar.length_lt\tLp.Planar.gauge_strict\nLp.Planar.planar_iff\tLp.Planar.length_lt\nLp.Planar.sharp_length\tLp.Planar.diag_length\nLp.Planar.sharp_length\tLp.Planar.planar_iff\nLp.RadialData.positive\tLp.PairKernel.StrictProfile.integral_pos\nLp.RadialInput.balance\tLp.RadialInput.eligible\nLp.RadialInput.balance\tLp.balance\nLp.RadialInput.eligible\tLp.Eligible.split\nLp.RadialInput.eligible\tLp.coordinate_balancing\nLp.SavedComparison.toCrossing\tLp.Bounds.cutoff_by_series\nLp.SavedComparison.toCrossing\tLp.Bounds.strictAnti_log_rate\nLp.SavedComparison.toCrossing\tLp.fourier_tail_limit\nLp.Space.Joint.origin_profile\tLp.Space.Joint.absorb\nLp.Space.Joint.origin_profile\tLp.Space.Joint.pair_origin_pos\nLp.Space.Joint.origin_profile\tLp.Space.Joint.pair_ray_analytic\nLp.Space.Joint.origin_profile\tLp.Space.pair_origin_decay\nLp.Space.Joint.origin_profile\tLp.Space.spatial_weak\nLp.Space.Joint.origin_profile\tLp.Space.sumDensity_origin\nLp.Space.Joint.pair_origin_pos\tLp.Space.Joint.pair_eq_integral\nLp.Space.Joint.pair_origin_pos\tLp.Space.Joint.pair_int\nLp.Space.Joint.pair_ray_analytic\tLp.Space.Joint.joint_analytic\nLp.Space.Joint.pair_ray_analytic\tLp.Space.Joint.pair_transform\nLp.Space.Joint.strict_from_joint\tLp.PairKernel.Profile.strict\nLp.Space.Joint.strict_from_joint\tLp.Space.Joint.origin_profile\nLp.Space.RotationInvariant.spherical\tLp.Space.rotation_transitive\nLp.Space.balanced_physical\tLp.Space.eta_deriv\nLp.Space.balanced_physical\tLp.Space.physical_partial\nLp.Space.ball_shrink\tLp.Space.ball_average_tendsto\nLp.Space.ball_weak\tLp.Space.marginalConstant\nLp.Space.ball_weak\tLp.Space.marginalConstant_pos\nLp.Space.ball_weak\tLp.Space.physical_comparison\nLp.Space.ball_weak\tLp.Space.smooth_to_uniform\nLp.Space.ball_weak\tLp.Space.spatial_probability\nLp.Space.block_law\tLp.Space.blocks_permuted\nLp.Space.block_perm\tLp.Space.prim_diff\nLp.Space.blocks\tLp.Space.bundle_falling\nLp.Space.blocks\tLp.Space.strict_marginal_of_radial\nLp.Space.blocks_permuted\tLp.Space.block_perm\nLp.Space.blocks_permuted\tLp.Space.blocks\nLp.Space.blocks_permuted\tLp.Space.groupLaw_eq\nLp.Space.bundle_falling\tLp.Layers.pair_realizes\nLp.Space.bundle_falling\tLp.Layers.triple_realizes\nLp.Space.bundle_falling\tLp.Space.falling_append\nLp.Space.derivative_by_radius\tLp.Space.secondMoment_integrable\nLp.Space.diagonal_block\tLp.Density.profile_succ\nLp.Space.diagonal_block\tLp.Density.profile_zero\nLp.Space.diagonal_test_convex\tLp.Space.blocks_permuted\nLp.Space.diagonal_test_convex\tLp.Space.diagonal_block\nLp.Space.diagonal_test_convex\tLp.Space.equal_bundle\nLp.Space.displaced_partial\tLp.Space.displaced_tail\nLp.Space.equal_bundle\tLp.Triangle\nLp.Space.eta_average\tLp.Space.eq_of_densityLaw\nLp.Space.eta_average\tLp.Space.eta_law\nLp.Space.eta_deriv\tLp.Space.radius_derivative\nLp.Space.eta_valid\tLp.Space.RotationInvariant.spherical\nLp.Space.exact_diagonal\tLp.TwoClasses.A\nLp.Space.exact_diagonal\tLp.diagonal_normalized\nLp.Space.exact_diagonal\tLp.normalized_diagonal_value\nLp.Space.exact_radial\tLp.Arc.Fourier.LobeFamily.probability\nLp.Space.exact_radial\tLp.Layers.c\nLp.Space.exact_radial\tLp.Overlap.J\nLp.Space.exact_radial\tLp.PairKernel.gain\nLp.Space.exact_radial\tLp.Space.RadialRemainder\nLp.Space.exact_radial\tLp.Space.balanced_physical\nLp.Space.exact_radial\tLp.Space.fixed_profile\nLp.Space.exact_radial\tLp.Space.normalized_scale\nLp.Space.exact_radial\tLp.Space.path_normalized\nLp.Space.exact_radial\tLp.Space.split_spatial\nLp.Space.falling_append\tLp.Space.reflection_conv\nLp.Space.fixed_product\tLp.Space.Joint.strict_from_joint\nLp.Space.fixed_product\tLp.Space.RadialRemainder.rotational\nLp.Space.fixed_product\tLp.Space.sumDensity_law\nLp.Space.fixed_profile\tLp.Space.eq_of_densityLaw\nLp.Space.fixed_profile\tLp.Space.fixed_product\nLp.Space.fixed_profile\tLp.Space.groupLaw\nLp.Space.fixed_profile\tLp.Space.listLaw_perm\nLp.Space.marginalConstant_pos\tLp.Space.spatial_mass_pos\nLp.Space.normalized_scale\tLp.Layers.density_scale\nLp.Space.pair_as_eta\tLp.Space.second_from_radial\nLp.Space.pair_origin_decay\tLp.Space.pair_origin_bound\nLp.Space.path_normalized\tLp.Space.path_density_chain\nLp.Space.physical_comparison\tLp.Space.physical_width_lower\nLp.Space.physical_comparison\tLp.Space.physical_width_path\nLp.Space.physical_comparison\tLp.Space.physical_width_value\nLp.Space.physical_comparison\tLp.Width.BoundedShape.ray_deriv\nLp.Space.physical_comparison\tLp.Width.BoundedShape.widthPath_scaled\nLp.Space.physical_comparison\tLp.Width.H\nLp.Space.physical_comparison\tLp.Width.commonWidths\nLp.Space.physical_comparison\tLp.Width.exchanged\nLp.Space.physical_comparison\tLp.Width.radial_bounded\nLp.Space.physical_comparison\tLp.Width.widthPath_to_ray\nLp.Space.physical_partial\tLp.Space.displaced_partial\nLp.Space.physical_partial\tLp.Space.eta_bound\nLp.Space.physical_partial\tLp.Space.eta_valid\nLp.Space.physical_partial\tLp.Space.pair_as_eta\nLp.Space.physical_partial\tLp.Space.radius_average\nLp.Space.physical_width_derivative\tLp.Width.widthintegral\nLp.Space.physical_width_lower\tLp.Space.physical_width_derivative\nLp.Space.physical_width_lower\tLp.Width.widthintegral_lower\nLp.Space.physical_width_path\tLp.Space.smooth_density_profile\nLp.Space.radius_average\tLp.Space.law_beta\nLp.Space.radius_average\tLp.Space.square_test\nLp.Space.radius_beta\tLp.Mixing.betaWeight\nLp.Space.radius_beta\tLp.Mixing.radial_beta\nLp.Space.radius_beta\tLp.Space.radius_gamma\nLp.Space.radius_derivative\tLp.Space.derivative_by_radius\nLp.Space.smooth_to_uniform\tLp.Space.spatial_weak_limit\nLp.Space.spatial_weak\tLp.Space.ball_shrink\nLp.Space.spatial_weak\tLp.Space.ball_weak\nLp.Space.spatial_weak\tLp.Space.integral_average\nLp.Space.spatial_weak\tLp.Space.superlevel_compare\nLp.Space.split_spatial\tLp.Layers.f_cont\nLp.Space.split_spatial\tLp.Layers.sweep_eq\nLp.Space.split_spatial\tLp.Space.average_list_marginal\nLp.Space.split_spatial\tLp.Space.etaDensity\nLp.Space.split_spatial\tLp.Space.eta_average\nLp.Space.split_spatial\tLp.Space.plane_mass\nLp.Space.split_spatial\tLp.Space.split_tail\nLp.Space.split_tail\tLp.Space.block_law\nLp.Space.split_tail\tLp.Space.erase_spatial_zeros\nLp.Space.split_tail\tLp.Space.listLaw_append\nLp.Space.strict_marginal_of_radial\tLp.Space.root_marginal_from_radial\nLp.Space.sumDensity_law\tLp.Space.sumDensity_law_any\nLp.Space.sumDensity_law\tLp.Space.sumDensity_valid\nLp.Space.sumDensity_origin\tLp.Space.marginal_second\nLp.Space.sumDensity_origin\tLp.Space.sumDensity_marginal\nLp.Space.sumDensity_valid\tLp.Space.RotationInvariant.spherical\nLp.Space.vector_scale\tLp.Space.vector_formula\nLp.Triple.block_minimum\tLp.Triple.phase_minimum_exact\nLp.Triple.box_to_slice\tLp.Triple.tripleBox_integral\nLp.Triple.closed_width_tail\tLp.Triple.box_tail\nLp.Triple.kd_deriv\tLp.Triple.box_curvature\nLp.Triple.phase_minimum_exact\tLp.Triple.phase_minimum\nLp.Triple.phase_ratio\tLp.Triple.phase_ratio_strict\nLp.Triple.point_pos\tLp.Triple.point_half_integral\nLp.Triple.positive_variation\tLp.Triple.primitive\nLp.Triple.positive_variation\tLp.Triple.weighted_phi\nLp.Triple.slice_inclusion_exclusion\tLp.Triple.capped_simplex\nLp.Triple.strict_ratio\tLp.Triple.positive_variation\nLp.Triple.strict_ratio\tLp.Triple.ratio_deriv\nLp.Triple.sum_strict\tLp.Triple.phase\nLp.Triple.sum_strict\tLp.Triple.ratioCoeff\nLp.Triple.sum_strict\tLp.Triple.sum_density\nLp.Triple.sum_strict\tLp.Triple.triple_increasing\nLp.Triple.three_curvature\t_private.TripleConvex.0.Lp.Triple.curvature_DCT\nLp.Triple.three_curvature\t_private.TripleConvex.0.Lp.Triple.increasing_sum\nLp.Triple.tripleBox_slope\tLp.Triple.triple_formula\nLp.Triple.tripleBox_slope\tLp.Triple.triple_formula_all\nLp.Triple.triple_formula_all\tLp.Triple.box_to_slice\nLp.Triple.triple_formula_all\tLp.Triple.capped_slice\nLp.Triple.triple_formula_all\tLp.Triple.slice_inclusion_exclusion\nLp.Triple.triple_increasing\tLp.Triple.block_minimum\nLp.Triple.triple_increasing\tLp.Triple.phase_ratio\nLp.Triple.triple_increasing\tLp.Triple.strict_ratio\nLp.Triple.velocity_by_layers\tLp.Triple.kd_lip\nLp.Triple.velocity_by_layers\tLp.Triple.kd_zero\nLp.Triple.velocity_by_layers\tLp.Triple.tripleBox_slope\nLp.Triple.velocity_by_layers\t_private.TripleConvex.0.Lp.Triple.three_layers\nLp.Triple.velocity_by_layers\t_private.TripleConvex.0.Lp.Triple.widths_regular\nLp.Triple.velocity_strict\tLp.Triple.three_curvature\nLp.Triple.weighted_phi\tLp.Triple.weighted_phi_chain\nLp.TwoClasses.arc_inc_normalized\tLp.Arc.arc_split\nLp.TwoClasses.arc_inc_normalized\tLp.Split\nLp.TwoClasses.arc_inc_normalized\tLp.TwoClasses.speed_positive\nLp.TwoClasses.arc_inc_normalized\tLp.TwoClasses.two_arc\nLp.TwoClasses.arc_inc_normalized\tLp.rest\nLp.TwoClasses.arc_inc_onset\tLp.TwoClasses.arc_inc_normalized\nLp.TwoClasses.increasing_many\tLp.TwoClasses.normal_unit\nLp.TwoClasses.increasing_many\tLp.TwoClasses.positive_many\nLp.TwoClasses.speed\tLp.TwoClasses.velocity\nLp.TwoClasses.speed_positive\tLp.TwoClasses.speed_right\nLp.TwoClasses.speed_positive\tLp.average_normalized\nLp.TwoClasses.speed_right\tLp.Arc.positive_squared_diff\nLp.TwoClasses.speed_right\tLp.TwoClasses.speed\nLp.TwoClasses.velocity\tLp.TwoClasses.velocity_sum\nLp.W_two_positive\tLp.planar_pair\nLp.Width.BoundedShape.average_int\tLp.Width.law_moment\nLp.Width.BoundedShape.average_swap\tLp.Width.BoundedShape.motion_swap\nLp.Width.BoundedShape.boundW\tLp.Width.BoundedShape.sharpW\nLp.Width.BoundedShape.boundW\tLp.Width.BoundedShape.slopeNorm\nLp.Width.BoundedShape.boundZ\tLp.Width.BoundedShape.sharpZ\nLp.Width.BoundedShape.eval\tLp.Width.originH_pair\nLp.Width.BoundedShape.eval_bound\tLp.Width.BoundedShape.eval\nLp.Width.BoundedShape.expMotion_int\tLp.Width.BoundedShape.expMotion_bound\nLp.Width.BoundedShape.expWidths_int\tLp.Width.BoundedShape.eval_bound\nLp.Width.BoundedShape.motion_swap\tLp.Width.originH_perm\nLp.Width.BoundedShape.moving_bound\tLp.Width.BoundedShape.boundZ\nLp.Width.BoundedShape.moving_deriv\tLp.Width.BoundedShape.varies\nLp.Width.BoundedShape.path_deriv\tLp.Width.BoundedShape.moving_bound\nLp.Width.BoundedShape.path_deriv\tLp.Width.BoundedShape.moving_deriv\nLp.Width.BoundedShape.ray_deriv\tLp.Width.BoundedShape.path_deriv\nLp.Width.BoundedShape.widthPath_deriv\tLp.Width.BoundedShape.expWidths_deriv\nLp.Width.BoundedShape.widthPath_scaled\tLp.Width.BoundedShape.expWidths_int\nLp.Width.BoundedShape.widthPath_scaled\tLp.Width.law_scale\nLp.Width.BoundedShape.widthPath_scaled\tLp.Width.widthWeight_fubini\nLp.Width.ConditionalCoordinate.density\tLp.Width.ConditionalCoordinate.independent\nLp.Width.ConditionalCoordinate.density\tLp.Width.ConditionalCoordinate.joint\nLp.Width.ConditionalCoordinate.density\tLp.Width.sum_trial_mass\nLp.Width.ConditionalCoordinate.mean\tLp.Width.ConditionalCoordinate.density\nLp.Width.ConditionalCoordinate.mean\tLp.Width.coord_expectation\nLp.Width.DecreasingProfile.convolve\tLp.Width.hasDeriv_box\nLp.Width.DecreasingProfile.iterate\tLp.Width.DecreasingProfile.convolve\nLp.Width.H\tLp.Width.originH\nLp.Width.OrderedKernel.box_inside\tLp.Width.OrderedKernel.initial\nLp.Width.OrderedKernel.box_outside\tLp.Width.OrderedKernel.box_derivative_closed\nLp.Width.OrderedKernel.initial\tLp.Width.OrderedKernel.positive_to_width\nLp.Width.area_derivative\tLp.Width.area_preserving\nLp.Width.barExt\tLp.Width.bar\nLp.Width.barExt_anti\tLp.Width.barExt_left\nLp.Width.barExt_anti\tLp.Width.bar_left_limit\nLp.Width.barExt_separation\tLp.Width.barExt_anti\nLp.Width.barExt_separation\tLp.Width.separation_choice\nLp.Width.bar_anti\tLp.Width.bar_plateau\nLp.Width.bar_anti\t_private.Trapezoid.0.Lp.Width.bar_flank_anti\nLp.Width.bar_root\tLp.Width.barExt_cont\nLp.Width.bar_root\tLp.Width.bar_right_limit\nLp.Width.conditionalMean\tLp.Width.conditionalMean._proof_1\nLp.Width.conditionalMean._proof_1\tLp.Width.regular_coordinate\nLp.Width.conditionalMean_nonnegative\tLp.Width.conditionalMean_ratio\nLp.Width.conditionalMean_nonnegative\tLp.Width.numerator_nonnegative\nLp.Width.conditionalMean_ratio\tLp.Width.ConditionalCoordinate.mean\nLp.Width.conditionalMean_ratio\tLp.Width.regular_coordinate\nLp.Width.contribution_bound\tLp.Width.psi_zero\nLp.Width.contribution_bound\tLp.Width.two_width_inequality\nLp.Width.densityMean_ratio\tLp.Width.ConditionalCoordinate.density\nLp.Width.density_coordinate_nonneg\tLp.Width.interval_sum_kernel\nLp.Width.double_integral_barExt\tLp.Width.trapezoid_fold\nLp.Width.double_integral_barExt\tLp.Width.trapezoid_weighted\nLp.Width.erased_widthMean_nonneg\tLp.Width.conditionalMean\nLp.Width.erased_widthMean_nonneg\tLp.Width.conditionalMean_nonnegative\nLp.Width.erased_widthMean_nonneg\tLp.Width.extra_widthMean\nLp.Width.exchanged\tLp.Width.widthMean\nLp.Width.exchanged_bound\tLp.Width.loss_exchange\nLp.Width.exchanged_bound\tLp.Width.partW_neg_dominates\nLp.Width.exchanged_bound\tLp.Width.psi_compare\nLp.Width.exchanged_bound\tLp.Width.radialMarginal_integrable\nLp.Width.exchanged_bound\tLp.Width.sum_widthMean_mul_le\nLp.Width.factor_anti\tLp.Width.factor_strict\nLp.Width.factor_strict\tLp.Width.tail_ratio\nLp.Width.initial_kernel\tLp.Width.initial_order\nLp.Width.initial_kernel\tLp.Width.kernel_of_base\nLp.Width.initial_order\tLp.Width.factor_anti\nLp.Width.initial_order\tLp.Width.q_factor\nLp.Width.initial_order\tLp.Width.q_translated\nLp.Width.integrable_loss\tLp.Width.exchange_preserves\nLp.Width.integrable_loss\tLp.Width.exchanged_bound\nLp.Width.integrable_loss\tLp.Width.widthMean_meas\nLp.Width.integrable_loss\tLp.Width.widthMean_nonneg\nLp.Width.integrable_main\tLp.Width.BoundedShape.boundW\nLp.Width.law_moment\tLp.Width.law_moments\nLp.Width.law_scale\tLp.Width.width_density_unit\nLp.Width.originH_pair\tLp.Width.originH_one\nLp.Width.originH_partial_pos\tLp.Width.hasDeriv_originH\nLp.Width.partW_neg_dominates\tLp.Width.radial_partial_nonneg\nLp.Width.q_identities\tLp.Width.plain_integral\nLp.Width.q_identities\tLp.Width.signed_integral\nLp.Width.q_identities\tLp.Width.trap\nLp.Width.q_identities\tLp.Width.width_derivatives\nLp.Width.q_translated\tLp.Width.translated_eq\nLp.Width.radial_bounded\tLp.Width.marginal_eq\nLp.Width.radial_bounded\tLp.Width.radial_profile\nLp.Width.radial_largest\tLp.Width.originH_rectangle\nLp.Width.radial_largest\tLp.Width.radial_transfer\nLp.Width.radial_largest\tLp.Width.signedWidth_mean_difference\nLp.Width.radial_order\tLp.Width.radial_recur\nLp.Width.radial_order\t_private.QOrder.0.Lp.Width.sort_widths\nLp.Width.radial_partial_nonneg\tLp.Width.radial_partial_pos\nLp.Width.radial_partial_pos\tLp.Width.originH_partial_pos\nLp.Width.radial_profile\tLp.Width.DecreasingProfile.iterate\nLp.Width.radial_recur\tLp.Width.OrderedKernel.box_inside\nLp.Width.radial_recur\tLp.Width.OrderedKernel.box_outside\nLp.Width.radial_recur\tLp.Width.QOrder\nLp.Width.radial_recur\tLp.Width.Smooth2.q_box\nLp.Width.radial_recur\tLp.Width.initial_kernel\nLp.Width.radial_transfer\tLp.Width.radial_order\nLp.Width.radial_transfer\tLp.Width.widthLambda\nLp.Width.radial_transfer\tLp.Width.width_transfer\nLp.Width.regular_coordinate\tLp.Width.trial_joint\nLp.Width.regular_coordinate\tLp.Width.trial_sum\nLp.Width.residual_nonnegative\tLp.Width.density_coordinate_nonneg\nLp.Width.signedWidth_mean_difference\tLp.Width.signedWidth_eq\nLp.Width.signed_integral\tLp.Width.two_width_integral\nLp.Width.sum_all_conditionalMeans\tLp.Width.sum_conditionalMean_eq\nLp.Width.sum_conditionalMean_le\tLp.Width.densityMean_ratio\nLp.Width.sum_conditionalMean_le\tLp.Width.residual_nonnegative\nLp.Width.sum_conditionalMean_le\tLp.Width.sum_all_conditionalMeans\nLp.Width.sum_widthMean_le\tLp.Width.sum_conditionalMean_le\nLp.Width.sum_widthMean_mul_le\tLp.Width.erased_widthMean_nonneg\nLp.Width.sum_widthMean_mul_le\tLp.Width.sum_widthMean_le\nLp.Width.total_joint\tLp.Width.totalWidth_box\nLp.Width.trap_ratio\tLp.Width.trap_log_concave\nLp.Width.trapezoid_fold\tLp.Width.bar_anti\nLp.Width.trapezoid_fold\tLp.Width.bar_root\nLp.Width.trapezoid_fold\tLp.Width.mass_pos\nLp.Width.trapezoid_weighted\tLp.Width.barExt_mass\nLp.Width.trapezoid_weighted\tLp.Width.barExt_separation\nLp.Width.trapezoid_weighted\tLp.Width.fold_zero\nLp.Width.trapezoid_weighted\tLp.Width.folded_halfline\nLp.Width.trial_joint\tLp.Width.coord_joint\nLp.Width.trial_joint\tLp.Width.factorMass\nLp.Width.two_width_inequality\tLp.Width.radial_largest\nLp.Width.two_width_inequality\tLp.Width.two_widths_transfer\nLp.Width.two_width_integral\t_private.WidthIntegral.0.Lp.Width.strip_affine\nLp.Width.two_widths\tLp.Width.marginalPsi_value\nLp.Width.two_widths\tLp.Width.two_widths_psi\nLp.Width.two_widths_transfer\tLp.Width.two_widths\nLp.Width.widthMean_meas\tLp.Width.total_joint\nLp.Width.widthMean_nonneg\tLp.Width.totalWidth_pos\nLp.Width.widthWeight_fubini\tLp.Width.law_change\nLp.Width.width_derivatives\tLp.Width.area_derivative\nLp.Width.width_integral_bound\tLp.Width.contribution_bound\nLp.Width.width_integral_bound\tLp.Width.exchanged_eq\nLp.Width.width_transfer\tLp.Width.barExt\nLp.Width.width_transfer\tLp.Width.double_integral_barExt\nLp.Width.width_transfer\tLp.Width.q_identities\nLp.Width.widthintegral\tLp.Width.BoundedShape.average_swap\nLp.Width.widthintegral\tLp.Width.BoundedShape.expMotion_int\nLp.Width.widthintegral\tLp.Width.BoundedShape.widthPath_deriv\nLp.Width.widthintegral\tLp.Width.motion\nLp.Width.widthintegral\tLp.Width.pair_motion\nLp.Width.widthintegral_lower\tLp.Width.BoundedShape.average_int\nLp.Width.widthintegral_lower\tLp.Width.assembled_motion\nLp.Width.widthintegral_lower\tLp.Width.integrable_loss\nLp.Width.widthintegral_lower\tLp.Width.integrable_main\nLp.Width.widthintegral_lower\tLp.Width.ratio_anti\nLp.Width.widthintegral_lower\tLp.Width.width_integral_bound\nLp.all_bounded\tLp.endpoint_only\nLp.all_bounded\tLp.maximum_attained\nLp.all_inputs\tLp.Arc.Estimates.physical\nLp.all_inputs\tLp.Overlap.Manuscript.curvature_proved\nLp.all_inputs\tLp.RadialInput.balance\nLp.all_inputs\tLp.Space.exact_diagonal\nLp.all_inputs\tLp.Space.exact_radial\nLp.all_inputs\tLp.arc_estimates_proved\nLp.all_inputs\tLp.diagonal_sign\nLp.all_inputs\tLp.first_lobe_fourier\nLp.all_inputs\tLp.log_deriv_proved\nLp.arc_bound_exact\tLp.Arc.dim_three_strict\nLp.arc_bound_exact\tLp.Arc.high_dim\nLp.arc_by_dimension\tLp.Arc.Fourier.section_interior\nLp.arc_by_dimension\tLp.Arc.three_interior_original\nLp.arc_by_dimension\tLp.arc_bound_exact\nLp.arc_estimates_proved\tLp.Arc.Fourier.full_chord\nLp.arc_estimates_proved\tLp.Overlap.Manuscript.unconditionalOverlapData\nLp.arc_estimates_proved\tLp.Overlap.U\nLp.arc_estimates_proved\tLp.Overlap.V\nLp.arc_estimates_proved\tLp.Overlap.density_integrable\nLp.arc_estimates_proved\tLp.Overlap.prefactor\nLp.arc_estimates_proved\tLp.Overlap.prefactor_diff\nLp.arc_estimates_proved\tLp.Overlap.three_formula\nLp.average_normalized\tLp.Space.exact_radial\nLp.average_normalized\tLp.TwoClasses.average_right\nLp.balance_density_cont\tLp.balance_norm\nLp.classification\tLp.Maximizes\nLp.classification\tLp.Orbit\nLp.classification\tLp.Orbit.volume_eq\nLp.classification\tLp.all_bounded\nLp.classification\tLp.arc\nLp.classification\tLp.endpoint_only\nLp.classification_with_thresholds\tLp.W\nLp.classification_with_thresholds\tLp.classification\nLp.classification_with_thresholds\tLp.diag\nLp.classification_with_thresholds\tLp.padding\nLp.classification_with_thresholds\tLp.scale\nLp.classification_with_thresholds\tLp.sectionVol\nLp.coordinate_balancing\tLp.RadialData.positive\nLp.coordinate_balancing\tLp.balance_density_cont\nLp.diagonal_normalized\tLp.TwoClasses.increasing_many\nLp.diagonal_sign\tLp.Density.W_normalized_deriv\nLp.diagonal_sign\tLp.Density.test_positive\nLp.diagonal_sign\tLp.Space.diagonal_test_convex\nLp.endpoint_only\tLp.Introduction.arc_bound_from\nLp.endpoint_only\tLp.sphere_global_iff\nLp.exists_thresholds\tLp.CrossingHyp.lt_one\nLp.exists_thresholds\t_private.MaximalSections.0.Lp.single_crossing\nLp.first_lobe_fourier\tLp.Arc.Fourier.LobeFamily.manuscriptI_eq\nLp.first_lobe_fourier\tLp.Arc.Fourier.iconvex\nLp.first_lobe_fourier\tLp.Arc.Fourier.main_error\nLp.local_equal\tLp.average_normalized\nLp.local_equal\tLp.balance_level\nLp.local_on_arc\tLp.arcM_inj\nLp.local_on_arc\tLp.levels_from_equal\nLp.local_on_arc\tLp.local_equal\nLp.log_deriv_full\tLp.LogDerivative.log_pair_eq\nLp.log_deriv_full\tLp.Moments.log_deriv\nLp.log_deriv_proved\tLp.log_deriv_full\nLp.log_lambdaZero\tLp.EulerLambda.log_ratio_sum\nLp.main_theorem\tLp.all_inputs\nLp.main_theorem\tLp.classification_with_thresholds\nLp.main_theorem\tLp.thresholds_proved\nLp.manuscript_crossing\tLp.AnalyticInputs.comparison\nLp.manuscript_crossing\tLp.SavedComparison.toCrossing\nLp.manuscript_crossing\tLp.wn\nLp.manuscript_crossing\tLp.wtwo\nLp.maximum_attained\tLp.Layers.LocalArea.sphere_continuous\nLp.original_complete\tLp.Appendix.Bn_uniform_eventually\nLp.original_complete\tLp.Introduction.comparison_except_one_of\nLp.original_complete\tLp.Introduction.consequences_of\nLp.original_complete\tLp.Low.corrections_upper\nLp.original_complete\tLp.Numerical.BoundsConclusion\nLp.original_complete\tLp.Numerical.sharpComparison_of\nLp.original_complete\tLp.W\nLp.original_complete\tLp.original_with_bounds\nLp.original_main\tLp.main_theorem\nLp.original_with_bounds\tLp.Numerical.BoundsConclusion\nLp.original_with_bounds\tLp.Numerical.appendix\nLp.original_with_bounds\tLp.W\nLp.original_with_bounds\tLp.all_inputs\nLp.original_with_bounds\tLp.classification\nLp.original_with_bounds\tLp.diag\nLp.original_with_bounds\tLp.padding\nLp.original_with_bounds\tLp.scale\nLp.original_with_bounds\tLp.sectionVol\nLp.padding\tLp.AppendZero.diag_padding\nLp.pair_explicit\tLp.C_origin\nLp.pair_origin_exact\tLp.Moments.endpoints\nLp.pair_origin_exact\tLp.pair_explicit\nLp.pair_origin_strict\tLp.pair_origin_exact\nLp.parameter_unique\tLp.arc_height\nLp.parameter_unique\tLp.level_lower\nLp.parameter_unique\tLp.maxPair\nLp.parameter_unique\tLp.maxPair_level\nLp.planar_pair\tLp.Planar.sharp_length\nLp.planar_pair\tLp.Planar.unit_line_volume\nLp.scale\tLp.ballP\nLp.sectionVol\tLp.plane\nLp.shape_on_level\tLp.local_area_iff\nLp.shape_on_level\tLp.shape_on_level_normalized\nLp.shape_on_level_normalized\tLp.level_compact\nLp.shape_on_level_normalized\tLp.local_on_arc\nLp.sphere_global_iff\tLp.Arc.cont_by_density\nLp.sphere_global_iff\tLp.Layers.LocalArea.sphere_continuous\nLp.sphere_global_iff\tLp.maximum_among_local\nLp.sphere_global_iff\tLp.sphere_local_iff\nLp.sphere_local_iff\tLp.arcParameter_cont\nLp.sphere_local_iff\tLp.level\nLp.sphere_local_iff\tLp.parameter_unique\nLp.sphere_local_iff\tLp.projection_dominates\nLp.sphere_local_iff\tLp.shape_on_level\nLp.split_prefix\tLp.Triangle.of_equal\nLp.thresholds_proved\tLp.exists_thresholds\nLp.thresholds_proved\tLp.manuscript_crossing\nLp.wn\tLp.AnalyticInputs.comparison\nLp.wn\tLp.CrossingHyp.lt_one\nLp.wn\tLp.SavedComparison.toCrossing\nLp.wtwo\tLp.Bounds.pair_deriv_negative\nLp.wtwo\tLp.W_two_positive\n_private.ArcFourier.0.Lp.Arc.Fourier.wave_int\tLp.Arc.Fourier.exponential_moment\n_private.ArcLaplace.0.Lp.Arc.Fourier.A_estimate\tLp.Arc.Fourier.TailFactor.E_decreasing\n_private.ArcLaplace.0.Lp.Arc.Fourier.J_estimate\t_private.ArcLaplace.0.Lp.Arc.Fourier.A_estimate\n_private.ArcLaplace.0.Lp.Arc.Fourier.J_estimate\t_private.ArcLaplace.0.Lp.Arc.Fourier.coeff_estimate\n_private.ArcTail.0.Lp.Arc.Fourier.comparison_error\tLp.Arc.Fourier.tail_ratio_integral\n_private.ArcTail.0.Lp.Arc.Fourier.first_error\t_private.ArcTail.0.Lp.Arc.Fourier.comparison_error\n_private.ArcTail.0.Lp.Arc.Fourier.first_error\t_private.ArcTail.0.Lp.Arc.Fourier.envelope_pow\n_private.ArcTail.0.Lp.Arc.Fourier.second_error\tLp.Arc.Fourier.tail_after_first_piece\n_private.ArcTail.0.Lp.Arc.Fourier.two_error\tLp.Arc.Fourier.tail_after_first_piece\n_private.ArcTail.0.Lp.Arc.Fourier.two_error\t_private.ArcTail.0.Lp.Arc.Fourier.two_geom\n_private.ArcTail.0.Lp.Arc.Fourier.two_error\t_private.ArcTail.0.Lp.Arc.Fourier.two_residual\n_private.ArcTail.0.Lp.Arc.Fourier.two_estimate\tLp.Arc.Fourier.endpoint_nonneg\n_private.ArcTail.0.Lp.Arc.Fourier.two_estimate\t_private.ArcTail.0.Lp.Arc.Fourier.two_error\n_private.ArcTail.0.Lp.Arc.Fourier.two_estimate\t_private.ArcTail.0.Lp.Arc.Fourier.two_weight\n_private.ArcTail.0.Lp.Arc.Fourier.two_geom\tLp.Arc.Fourier.TailFactor.two_geom\n_private.ArcTail.0.Lp.Arc.Fourier.two_weight\tLp.Arc.Fourier.k_range\n_private.BoundaryLaw.0.Lp.Arc.Fourier.compare_exp\tLp.Arc.Fourier.density_tail_order\n_private.BoundaryLaw.0.Lp.Arc.Fourier.compare_exp\tLp.Arc.Fourier.height_bound\n_private.BoundaryLaw.0.Lp.Arc.Fourier.compare_exp\tLp.Arc.Fourier.log_tilt_concave\n_private.BoundaryLaw.0.Lp.Arc.Fourier.compare_exp\t_private.BoundaryLaw.0.Lp.Arc.Fourier.cross_log\n_private.ChordCurvature.0.Lp.Arc.Fourier.slopeRate_bound_closed\tLp.Arc.Fourier.LobeFamily.Shape.doubled_bound\n_private.DiagonalExpansion.0.Lp.Appendix.first_error\tLp.Arc.Fourier.main_identity\n_private.DiagonalExpansion.0.Lp.Appendix.first_error\tLp.Arc.Fourier.mainpart\n_private.DiagonalExpansion.0.Lp.Appendix.tail_error\tLp.Appendix.fourth_gap\n_private.DiagonalHazard.0.Lp.Arc.Fourier.mix_centered\tLp.Arc.Fourier.centered_identity\n_private.DiagonalHazard.0.Lp.Arc.Fourier.mix_centered\tLp.Arc.Fourier.centered_second\n_private.DiagonalHazard.0.Lp.Arc.Fourier.poly_compare\tLp.Arc.Fourier.power_quadratic\n_private.DiagonalLayer.0.Lp.Arc.Fourier.rat_estimate\tLp.Arc.Fourier.invLobe_deriv\n_private.DiagonalLayer.0.Lp.Arc.Fourier.rat_estimate\t_private.DiagonalLayer.0.Lp.Arc.Fourier.rat_speed\n_private.DiagonalLayer.0.Lp.Arc.Fourier.rat_speed\tLp.Arc.Fourier.hazard_refined\n_private.DiagonalLayer.0.Lp.Arc.Fourier.rat_speed\t_private.DiagonalLayer.0.Lp.Arc.Fourier.rat_bound\n_private.ExponentialLaw.0.Lp.Arc.Fourier.decay_gap\t_private.ExponentialLaw.0.Lp.Arc.Fourier.exp_aux\n_private.FirstZero.0.Lp.Arc.Fourier.LobeFamily.FirstContact.nonpositive\tLp.Arc.Fourier.LobeFamily.D\n_private.FirstZero.0.Lp.Arc.Fourier.LobeFamily.FirstContact.nonpositive\tLp.Arc.Fourier.LobeFamily.D_expectation\n_private.FirstZero.0.Lp.Arc.Fourier.LobeFamily.FirstContact.nonpositive\tLp.Arc.Fourier.LobeFamily.FirstContact.first\n_private.FirstZero.0.Lp.Arc.Fourier.LobeFamily.FirstContact.nonpositive\tLp.Arc.Fourier.LobeFamily.FirstContact.on_first_lobe\n_private.FirstZero.0.Lp.Arc.Fourier.LobeFamily.FirstContact.nonpositive\tLp.Arc.Fourier.LobeFamily.H_deriv\n_private.IntroConstants.0.Lp.Introduction.line_volume\tLp.Density.ball_volume_formula\n_private.LobeFoundation.0.Lp.Arc.Fourier.LobeFamily.FirstContact.first_positive\t_private.LobeFoundation.0.Lp.Arc.Fourier.LobeFamily.FirstContact.h₁_zero\n_private.LobeFoundation.0.Lp.Arc.Fourier.LobeFamily.FirstContact.h₁_zero\tLp.Arc.Fourier.LobeFamily.FirstContact.scale_loss\n_private.LobeFoundation.0.Lp.Arc.Fourier.LobeFamily.FirstContact.h₁_zero\tLp.Arc.Fourier.LobeFamily.FirstContact.scaled_origin\n_private.ManuscriptEnvelope.0.Lp.Arc.Fourier.chi_envelope\tLp.Arc.Fourier.boundary\n_private.ManuscriptEnvelope.0.Lp.Arc.Fourier.chi_envelope\tLp.Arc.Fourier.envelope_low\n_private.ManuscriptEnvelope.0.Lp.Arc.Fourier.chi_envelope\tLp.Arc.Fourier.envelope_of_boundary\n_private.MomentWindow.0.Lp.Arc.Fourier.energy_order\tLp.Arc.Fourier.profile_reflect\n_private.MomentWindow.0.Lp.Arc.Fourier.energy_order\t_private.MomentWindow.0.Lp.Arc.Fourier.nonpositive_left\n_private.MomentWindow.0.Lp.Arc.Fourier.nonpositive_left\tLp.Arc.Fourier.profile_decreases_to_D\n_private.Oscillation.0.Lp.Arc.Fourier.standard_eq\tLp.FourierTail.standard_scale\n_private.Oscillation.0.Lp.Arc.Fourier.widthD_tail\t_private.Oscillation.0.Lp.Arc.Fourier.standard_eq\n_private.Restore4Bounds.0.Lp.Arc.Fourier.ClosedLayer.rate_abs\tLp.Arc.Fourier.ClosedLayer.slopePhi_abs\n_private.Restore4Log.0.Lp.Arc.Fourier.TailFactor.T_cap\tLp.Arc.Fourier.TailFactor.sinh_exp\n_private.Restore4Mirror.0.Lp.Arc.Fourier.mid_taylor\tLp.Arc.Fourier.H_odd_series\n_private.Restore4Mirror.0.Lp.Arc.Fourier.mid_taylor\t_private.Restore4Mirror.0.Lp.Arc.Fourier.jet_nonnegative\n_private.Restore4Peak.0.Lp.Arc.Fourier.after_min\t_private.Restore4Peak.0.Lp.Arc.Fourier.D_ge_min\n_private.Restore4Sturm.0.Lp.Arc.Fourier.first_angle\tLp.Arc.Fourier.Sturm.regular_three\n_private.Restore4Sturm.0.Lp.Arc.Fourier.first_angle\tLp.Arc.Fourier.first_ratio\n_private.Restore4Sturm.0.Lp.Arc.Fourier.residual_nonneg\tLp.Arc.Fourier.Scale.Equation.star_residual\n_private.Restore4Sturm.0.Lp.Arc.Fourier.second_angle\tLp.Arc.Fourier.Sturm.regular_five\n_private.Restore4Sturm.0.Lp.Arc.Fourier.second_angle\tLp.Arc.Fourier.second_ratio\n_private.Restore4Sturm.0.Lp.Arc.Fourier.second_eq\tLp.Arc.Fourier.Scale.mix_square_lower\n_private.RootExpansion.0.Lp.Appendix.crossing_error\tLp.Appendix.diagonal_uniform\n_private.S4Products.0.Lp.Arc.Fourier.LobeFamily.H₀_dilate\tLp.Arc.Fourier.LobeFamily.H\n_private.S4SincAll.0.Lp.Arc.Fourier.sinc_mix_finite\tLp.Mixing.betaAvg_one\n_private.ScaleEdge.0.Lp.Arc.Fourier.Scale.edge_zero\tLp.Arc.Fourier.Scale.boundary_bigO\n_private.TailPair.0.Lp.Arc.Fourier.PairWindow.integral\tLp.Arc.Fourier.PairWindow.ordered\n_private.TailPair.0.Lp.Arc.Fourier.PairWindow.integral\tLp.Arc.Fourier.PairWindow.substitution\n_private.TailPair.0.Lp.Arc.Fourier.PairWindow.integral\t_private.TailPair.0.Lp.Arc.Fourier.PairWindow.lower\n_private.TailPair.0.Lp.Arc.Fourier.PairWindow.integral\t_private.TailPair.0.Lp.Arc.Fourier.PairWindow.pair\n_private.TailPair.0.Lp.Arc.Fourier.PairWindow.integral\t_private.TailPair.0.Lp.Arc.Fourier.flux_bound\n_private.TailPair.0.Lp.Arc.Fourier.PairWindow.pair\t_private.TailPair.0.Lp.Arc.Fourier.pair_exponential\n_private.TailPair.0.Lp.Arc.Fourier.flux_bound\tLp.Arc.Fourier.reverse_chebyshev_integral\n_private.TailPair.0.Lp.Arc.Fourier.pair_exponential\tLp.Arc.Fourier.paired_sinh_bound\n_private.Trapezoid.0.Lp.Width.bar_flank_anti\tLp.Width.trap_ratio\n_private.TripleConvex.0.Lp.Triple.curvature_DCT\tLp.Triple.kd_deriv\n_private.TripleConvex.0.Lp.Triple.increasing_sum\tLp.Triple.point_pos\n_private.TripleConvex.0.Lp.Triple.increasing_sum\tLp.Triple.sumDensity\n_private.TripleConvex.0.Lp.Triple.increasing_sum\tLp.Triple.sum_strict\n_private.TripleConvex.0.Lp.Triple.increasing_sum\tLp.Triple.tested_sum\n_private.TripleConvex.0.Lp.Triple.three_layers\tLp.Triple.closed_pair\n_private.TripleConvex.0.Lp.Triple.three_layers\tLp.Triple.closed_width_tail\n_private.TripleConvex.0.Lp.Triple.three_layers\tLp.Triple.pair_boxes\n_private.WidthIntegral.0.Lp.Width.strip_affine\tLp.Width.intervalKernel_eq\n_private.WidthIntegral.0.Lp.Width.strip_affine\tLp.Width.strip_geometry\n_private.ZeroMoments.0.Lp.Diagonal.dg_from_log\tLp.Diagonal.log_density_identity"
  let mut lookup : Std.HashMap String Name := {}
  let expected : List String := ["MaximalSections", "Continuity", "Blocks", "Kernel", "Balance", "Levels", "AreaDef", "DensityLayer", "DensityKernel", "LogDerivative", "GeneralDensity", "DiagonalDensity", "DensityChart", "AreaGraph", "Pairing", "QOrder", "QAppend", "Trapezoid", "Fold", "WidthIntegral", "WidthDerivative", "Transfer", "WidthLambda", "WidthMeans", "TwoWidths", "MeanFactors", "MeanPairing", "MeanSum", "WidthComparison", "RayFormula", "GeneratedRay", "OverlapRatio", "CurvKernel", "PairGeometry", "PairSlope", "CurvModel", "LayerSlope", "Secant", "MomentSign", "StandardDensity", "BetaGamma", "RadialBeta", "ExactPower", "FourierTail", "StandardBridge", "TestDensity", "WeightMoments", "ScoreInt", "ScoreBound", "ProductDensity", "WTestDerivative", "ZeroMoments", "DerivativeTest", "PairOverlap", "BetaAverages", "OverlapIntegrals", "SpatialDensity", "WidthMix", "WidthLaw", "OffsetKernel", "ProductLaw", "Conditioning", "KernelPositive", "Uniform", "Increase", "SmoothVolume", "ExactConditional", "ExactArea", "LocalShape", "ShapeDerivative", "ShapeJoint", "ShapeBounds", "WidthCharge", "SymmetricPair", "MovingWidths", "WidthChange", "RayMotion", "SmoothRay", "Triple", "TripleRatio", "TripleWindow", "BoxIntegral", "BoxLayers", "OffsetBoxes", "SignedKernel", "GaussianShape", "SingleWidths", "InsertedCone", "RampGrid", "BallLimit", "RampLimit", "KernelDecay", "KernelLaplace", "KernelAnalytic", "BalanceCurve", "LayerBalance", "ActualDensity", "SmallScales", "ProfileDensity", "MarginalLaw", "MarginalPositive", "MarginalApprox", "GeneralProduct", "OriginDensity", "OriginProduct", "OriginSymmetry", "ScalarLaw", "AppendZero", "Dimension", "EulerLambda", "CurvIso", "Curvature", "SectionContinuity", "AreaContinuity", "ArcRegular", "ArcEstimates", "NormalSlice", "ProfileRec", "PrelimDensity", "FourierInversion", "FoldGamma", "ThreeRaw", "ThreeDerivative", "ArcFourier", "ArcMain", "Restore4Log", "Restore4Exact", "ArcTail", "ArcLaplace", "RatioSub", "FoldRaw", "CommonWeight", "RatioFubini", "CriticalBase", "CriticalBeta", "CriticalQSmall", "CriticalQBound", "CriticalW", "CriticalOverlap", "ThreeFormula", "FourthParameter", "SweepOrder", "WindowBounds", "SumDensity", "CrossIntegral", "TestedSum", "WindowLaw", "TriplePerm", "KDLayer", "KDDelta", "TripleVelocity", "TripleConvex", "Magnitude", "StrictTrapezoid", "CapSlope", "CapIntegral", "RadialLayer", "RadialLift", "RadialConvex", "ProfileStep", "ProfilePair", "PairSpec", "BlockCore", "BundleDensity", "BundleClosure", "BlockKernel", "ActLemma", "PairScale", "BlockProfile", "FullDensity", "SpaceAxis", "SpacePlane", "SpaceConv", "SpaceDensity", "SpaceCombine", "SpaceProjection", "SpaceDifferentiation", "SpaceBlocks", "SpaceRadii", "SpaceRemainder", "SpaceSpherical", "SpaceAverage", "SpaceOrigin", "SpaceRotation", "SpaceProduct", "SpaceDensityLaw", "SpaceScaling", "SpaceSumLaw", "Restore3Geometry", "ExactVariance", "S4SincAll", "LobeFoundation", "FirstZero", "LobeReduction", "LobeEnvelope", "PhiInv", "PhiBarrier", "PhiRefined", "PhiBounds", "PhiInputs", "Restore4Root", "MomentConvexity", "Oscillation", "OverlapV", "OverlapQ", "OverlapGain", "OverlapPrimitive", "OverlapParts", "OverlapU", "OverlapCorrection", "OverlapComplete", "Restore5Weights", "OddFactorSeries", "PhiSeries", "PhiExtension", "PhiStrictBounds", "PhiAnalytic", "Exact5Series", "Restore5Crossings", "Restore5Secant", "Restore5Beta", "Restore5Join", "R93OddInverse", "Restore5Regular", "Restore5Primitive", "Restore5AC", "Restore5Auxiliary", "Exact5Delta", "Restore5Barrier", "Restore5Bounds", "Restore5V", "Exact5Origin", "Restore5Q", "Restore5Smooth", "Restore5Tonelli", "Exact5AC", "R93ACParts", "Restore5Parts", "Restore5Gain", "Restore5K", "Restore5Curvature", "Restore5Expectation", "Exact5Moments", "Restore5Inputs", "OverlapCurvature", "LobeODE", "HazardConvex", "SlopeODE", "SlopeRatio", "ExponentialLaw", "BoundaryLaw", "TailPair", "Restore4Core", "Restore4Taylor", "Restore4Curvature", "ChordMoments", "ChordTilt", "ChordRate", "FamilyConvex", "ChordInverse", "FamilySlope", "FamilyShape", "Restore4Mirror", "MirrorLobe", "MomentWindow", "AppendixUniform", "ScaleEdge", "ExactMeans", "FamilyLaw", "FamilyPower", "ManuscriptLobe", "ChordCurvature", "ChordLens", "ChordLayers", "ChordMinor", "ChordDerivative", "ChordStrict", "S4Ratio", "Restore4Sturm", "S4Products", "Restore4Peak", "ZeroComparison", "ChordSpeed", "ChordOrigin", "Restore4Endpoint", "Restore4Bounds", "ChordEndpoint", "Restore4Support", "ChordFamily", "FamilyZeros", "Restore4Window", "ManuscriptEnvelope", "FullChord", "DiagonalHazard", "DiagonalLayer", "ChordZero", "MainPart", "Restore3Laplace", "Exact3Smooth", "Exact3Layers", "Restore3Strict", "Exact3Tail", "Exact3Split", "Exact3Radius", "Exact3Physical", "Exact3Balance", "ExactDiagonalBlocks", "ExactSign", "ExactPairValue", "ExactPairCutoff", "ArcProjection", "SphereLocal", "TwoChordConclusion", "ThreeArcCritical", "ExactReduction", "ConvolutionDerivative", "MainTheorem", "QuadraticRates", "QuadraticLobe", "QuadraticMain", "RatioStirling", "RatioTelescope", "RatioDifference", "RatioEuler", "LogPolynomial", "RatioIntervals", "LargeEndpoints", "NumericalForm", "LimitExponent", "ThirdNumerics", "FourthNumerics", "FifthNumerics", "SmallEndpoints", "UniformEnvelope", "DiagonalExpansion", "PairExpansion", "RootExpansion", "ThresholdExpansion", "SineComparison", "UniformTail", "Planar", "Introduction", "Sixth", "LowRadii", "LowGrowth", "LowMove", "ExponentialRadii", "ExactHalfLine", "LowConvolution", "LowPoly", "LowExpansion", "IndependentSums", "LowFormulas", "CubicTangent", "CubicTools", "CubicBounds", "LowCompare", "LowBeta", "LowScale", "LowWeight", "LowFinite", "LowJoint", "LowSimplex", "LowJensen", "ExactCubic", "LowCoefficients", "LowTable", "LowTriangle", "LowThree", "LowTetra", "LowTails", "LowTailMono", "ExactDirichlet", "ExactTetra", "LowChecks", "Corollary", "SpaceDirection", "Restore3Endpoints", "Exact3Supplement", "Statements", "IntroConstants", "IntroSharp", "ThreeMinimum", "OverlapSign", "OverlapOrigin", "Restore2Laws", "Restore4Product", "CitedStatements", "PlanarChords", "CitedMixtures", "CitedTransfer", "CitedGaussian", "CitedSlabLimit", "CitedCoordinate", "CitedCube", "CitedConcavity", "Restore4BE", "Original"]
  for md in env.header.moduleData, nm in env.header.moduleNames do
    if expected.contains nm.toString then
      for c in md.constNames do
        lookup := lookup.insert c.toString c
  let mut checked := 0
  for line in source.splitOn "\n" do
    let [a,b] := line.splitOn "\t" | throwError "invalid audit edge {line}"
    let some n := lookup[a]? | throwError "missing caller {a}"
    let some k := lookup[b]? | throwError "missing callee {b}"
    let some ci := env.checked.get.find? n | throwError "missing declaration {a}"
    let some v := ci.value? | throwError "missing proof or value {a}"
    unless v.getUsedConstants.contains k do
      throwError "missing edge {a} -> {b}"
    checked := checked + 1
  unless checked == 1771 do throwError "incomplete value dependency check"
  logInfo m!"PROOF EDGES {checked}"
  -- For every selected step, recompute reachability from the conclusion
  -- using only proof and definition bodies in this project.
  let constraints : String := "Lp.Appendix.Bn_uniform_eventually\t+Lp.Appendix.Bn_uniform\nLp.Arc.Fourier.ClosedLayer.comparison_strict\t+Lp.Arc.Fourier.ClosedLayer.support_closed\nLp.Arc.Fourier.ClosedLayer.support_closed\t+Lp.Arc.Fourier.ClosedLayer.support_deriv_right\t+Lp.Arc.Fourier.ClosedLayer.support_strict\nLp.Arc.Fourier.ClosedLayer.support_deriv_double\t+Lp.Arc.Fourier.ClosedLayer.chord_deriv_within\nLp.Arc.Fourier.ClosedLayer.support_deriv_right\t+Lp.Arc.Fourier.ClosedLayer.support_deriv_double\nLp.Arc.Fourier.ClosedLayer.support_deriv_strict\t+Lp.Arc.Fourier.ClosedLayer.rescaled_strict_anti\nLp.Arc.Fourier.ClosedLayer.support_strict\t+Lp.Arc.Fourier.ClosedLayer.support_deriv_strict\nLp.Arc.Fourier.H_through_min\t+Lp.Arc.Fourier.LobeFamily.first_minimum\nLp.Arc.Fourier.LobeFamily.FirstContact.F5_log_expectation\t+Lp.Arc.Fourier.LobeFamily.family5_ode\nLp.Arc.Fourier.LobeFamily.FirstContact.h₂_integral\t+Lp.Arc.Fourier.LobeFamily.FirstContact.h_expectation_ode\nLp.Arc.Fourier.LobeFamily.eta_bounds\t+Lp.Arc.Fourier.LobeFamily.eta_moments\nLp.Arc.Fourier.LobeFamily.fourshape\t+Lp.Arc.Fourier.LobeFamily.power_lobe\nLp.Arc.Fourier.LobeFamily.manuscript_hazard\t+Lp.Arc.Fourier.LobeFamily.shape_statement\nLp.Arc.Fourier.Quadratic.K_at_zero\t+Lp.Arc.Fourier.Quadratic.four_roots\nLp.Arc.Fourier.Quadratic.K_diff\t+Lp.Arc.Fourier.Quadratic.four_roots\nLp.Arc.Fourier.Quadratic.four_roots\t+Lp.Arc.Fourier.Quadratic.factor_ratios\nLp.Arc.Fourier.Quadratic.logRatio_convex\t+Lp.Arc.Fourier.Quadratic.K_at_zero\nLp.Arc.Fourier.Scale.Equation.star_bound_closed\t+Lp.Arc.Fourier.Scale.Equation.star_second_closed\nLp.Arc.Fourier.Scale.Equation.star_residual\t+Lp.Arc.Fourier.Scale.Equation.star_bound_closed\nLp.Arc.Fourier.comparison_quadratic\t+Lp.Arc.Fourier.gamma_moments\nLp.Arc.Fourier.density_tail_order\t+Lp.Arc.Fourier.density_crossing\nLp.Arc.Fourier.first_ratio\t+Lp.Arc.Fourier.Scale.Equation.star_second_closed\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.wronskian_mono\nLp.Arc.Fourier.full_chord\t-Lp.Arc.Fourier.ArcBounds.inputs\t+Lp.Arc.Fourier.LobeFamily.FirstContact.G_dominated\t+Lp.Arc.Fourier.LobeFamily.FirstContact.h_expectation\t+Lp.Arc.Fourier.LobeFamily.FirstContact.h₂_integral\t+Lp.Arc.Fourier.LobeFamily.FirstContact.h₂_positive\t+Lp.Arc.Fourier.LobeFamily.FirstContact.weightedG_derivatives\t-Lp.Arc.Fourier.LobeFamily.Law.strict\t-Lp.Arc.Fourier.LobeFamily.Law.strictMono\t+Lp.Arc.Fourier.LobeFamily.first_minimum\t+Lp.Arc.Fourier.LobeFamily.fourshape\t+Lp.Arc.Fourier.LobeFamily.lobeenvelope\t+Lp.Arc.Fourier.LobeFamily.power_lobe\t+Lp.Arc.Fourier.LobeFamily.product_majorant\t+Lp.Arc.Fourier.LobeFamily.shape_statement\t+Lp.Arc.Fourier.LobeFamily.tail_envelope\t+Lp.Arc.Fourier.Sturm.normalized_ratio\t-Lp.Arc.Fourier.ZeroBounds.mgf\t+Lp.Arc.Fourier.boundary\t+Lp.Arc.Fourier.boundary_of_radius\t+Lp.Arc.Fourier.chi_lower\t+Lp.Arc.Fourier.chi_mul_deriv\t+Lp.Arc.Fourier.chi_mul_deriv_le\t+Lp.Arc.Fourier.chi_mul_lipschitz\t+Lp.Arc.Fourier.chi_sinc\t+Lp.Arc.Fourier.chordError_decreasing\t-Lp.Arc.Fourier.cutoff_bound\t+Lp.Arc.Fourier.exact_shape\t+Lp.Arc.Fourier.first_radius_gt_one\t+Lp.Arc.Fourier.fourzeros\t+Lp.Arc.Fourier.high_error\t+Lp.Arc.Fourier.k_range\t+Lp.Arc.Fourier.lam_strict\t+Lp.Arc.Fourier.manuscript_chord\t+Lp.Arc.Fourier.manuscript_mgf\t+Lp.Arc.Fourier.sinc₀_lower\t+Lp.Arc.Fourier.standard_zero_C\t+Lp.Arc.Fourier.standard_zero_bound\t+Lp.Arc.Fourier.tailsmall\t+Lp.Arc.Fourier.tailuniform\t+Lp.FourierTail.origin_density\t+Lp.Moments.C_strict\t+Lp.Moments.endpoints\nLp.Arc.Fourier.scaledInv_lt\t+Lp.Arc.Fourier.LobeFamily.fourshape\nLp.Arc.Fourier.second_ratio\t+Lp.Arc.Fourier.Scale.Equation.star_second_closed\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.wronskian_mono\nLp.Arc.Fourier.tail_after_first_piece\t+Lp.Arc.Fourier.first_piece_bound\nLp.Arc.critical_from_sign\t+Lp.Arc.critical_of_positive_interval\nLp.Arc.fourth_open\t+Lp.Arc.fourth_sign\nLp.Arc.fourth_sign\t+Lp.Arc.fourth_convex\nLp.Arc.high_dim\t+Lp.Arc.two_chords\nLp.Arc.original_positive\t+Lp.Arc.three_signcondition\nLp.Arc.positive_interval_exact\t+Lp.Arc.positive_nonempty_bounded\nLp.Arc.squares_diff\t+Lp.Introduction.A_C1_squared\nLp.Arc.three_excludes_endpoint_max\t+Lp.Arc.three_critical\nLp.Arc.three_interior_original\t+Lp.Arc.endpoint_after_minima\t+Lp.Arc.three_signcondition\nLp.Bounds.log_two_odd\t+Lp.Numerical.artanh_one_third\nLp.Cited.caetano_barthe\t+Lp.Cited.Slab.section_limit\t+Lp.Cited.coordinate_maximal\t+Lp.Cited.gauss_compare\nLp.Cited.meyer_pajor\t+Lp.Cited.Slab.section_limit\t+Lp.Cited.coordinate_maximal\t+Lp.Cited.gauss_compare\nLp.Density.W_normalized_deriv\t+Lp.Density.W_convolution_deriv\nLp.FourierTail.chi_second_formula\t+Lp.FourierTail.second_derivative_integrable\nLp.FourierTail.standard_density\t+Lp.FourierTail.variance_formula\nLp.Introduction.arc_bound_from\t+Lp.arc_by_dimension\nLp.Introduction.dimension_free\t+Lp.Introduction.dimension_free_le\t+Lp.Introduction.padding_exists\t+_private.Introduction.0.Lp.Introduction.zero_excludes_diagonal\nLp.Introduction.finite_attained_limit\t+Lp.Introduction.finite_maximum\nLp.Low.AllDim.collapse\t+Lp.Low.AllDim.finite_jensen\nLp.Low.AllDim.ratio_det\t+Lp.Low.ratio_jacobian\nLp.Low.AllDim.ratio_substitution\t+Lp.Low.AllDim.ratio_det\nLp.Low.AllDim.ray_box\t+Lp.Low.AllDim.translated_closed\nLp.Low.L4_dirichlet\t+Lp.Low.tetra_factorial_lt\nLp.Low.L5_dirichlet\t+Lp.Low.tetra_factorial_lt\nLp.Low.Sample.sample_mean\t+Lp.Low.Sample.coordinate_moment\nLp.Low.correction_interval\t+Lp.Low.L_order\nLp.Low.corrections_upper\t+Lp.Low.correction_interval\nLp.Low.tetra_factorial\t+Lp.Low.tetra_moment\nLp.Mixing.betaAvg_one\t+Lp.Mixing.joint_beta_gamma\nLp.Numerical.H_slope\t+Lp.Numerical.euler_second\t+Lp.Numerical.second_telescope\nLp.Numerical.R_logGamma_second\t+Lp.Numerical.H_slope\t+Lp.Numerical.R_second_step\t+Lp.Numerical.euler_second\t+Lp.Numerical.second_telescope\nLp.Numerical.cor_bounds\t+Lp.Numerical.lowdiag\nLp.Numerical.delta_pos_of_convex\t+Lp.Numerical.delta_nonneg\nLp.Numerical.euler_second\t+Lp.Numerical.euler_psi\nLp.Numerical.lowdiag\t+Lp.Low.AllDim.D_normalized\t+Lp.Low.AllDim.U_reflection\t+Lp.Low.AllDim.binomial_expectation\t+Lp.Low.AllDim.box_ray_expansion\t+Lp.Low.AllDim.middle\t+Lp.Low.AllDim.original_ratio\t+Lp.Low.AllDim.pair_reflected\t+Lp.Low.AllDim.ratio_substitution\t+Lp.Low.AllDim.raw_formula\t+Lp.Low.AllDim.sample_integral\t+Lp.Low.Cubic.L2_triangle\t+Lp.Low.Cubic.L3_ge_L2\t+Lp.Low.Cubic.rms_lower\t+Lp.Low.Cubic.signed_cs\t+Lp.Low.Cubic.symmetric_shift\t+Lp.Low.DY_bounds\t+Lp.Low.DY_formula\t+Lp.Low.Dmoments\t+Lp.Low.L_expectation\t+Lp.Low.L_order\t+Lp.Low.R_moment\t+Lp.Low.Sample.U_middle_four\t+Lp.Low.Sample.U_paired\t+Lp.Low.Sample.V3_expectation\t+Lp.Low.Sample.Y_moment\t+Lp.Low.Sample.moment2\t+Lp.Low.Sample.moment3\t+Lp.Low.Sample.moment4\t+Lp.Low.U_step\t+Lp.Low.box_mixture\t+Lp.Low.centered_linear\t+Lp.Low.centered_n\t+Lp.Low.conditional_mono\t+Lp.Low.corrections_lower\t+Lp.Low.corrections_upper\t+Lp.Low.d_moment\t+Lp.Low.likelihood_order\t+Lp.Low.radius_probability\t+Lp.Low.ratio_jacobian\t-Lp.Low.ratio_sub\t+Lp.Low.simplexThree_formula\t+Lp.Low.tilt_ratio_mono\t+Lp.Low.weighted_mean\nLp.Numerical.second_telescope\t+Lp.Numerical.R_second_step\nLp.Numerical.sharpComparison_of\t+Lp.Numerical.locate_dimension_four\nLp.Overlap.Manuscript.L_odd_factor\t+Lp.Overlap.Manuscript.L_odd_inverse\nLp.Overlap.Manuscript.L_odd_inverse\t+Lp.Overlap.analytic_inverse_exists\nLp.Overlap.Manuscript.M_extension\t+Lp.Overlap.Manuscript.L_odd_factor\nLp.Overlap.Manuscript.U_cont_pos\t+Lp.Overlap.Manuscript.U_global\nLp.Overlap.Manuscript.U_deriv\t+Lp.Overlap.Manuscript.raw_parts\nLp.Overlap.Manuscript.V_calculus\t+Lp.Overlap.Manuscript.L_odd_inverse\t+Lp.Overlap.Manuscript.M_extension\nLp.Overlap.Manuscript.assemble\t+Lp.Overlap.Manuscript.wStar_strict_sharp\nLp.Overlap.Manuscript.delta_coefficient\t+Lp.Overlap.Manuscript.L_odd_factor\nLp.Overlap.Manuscript.delta_endpoints\t+Lp.Overlap.Manuscript.delta_strictMono\nLp.Overlap.Manuscript.delta_even_series\t+Lp.Overlap.Manuscript.L_odd_inverse\t+Lp.Overlap.Manuscript.delta_coefficient\nLp.Overlap.Manuscript.log_dilation_incr\t+Lp.Overlap.Manuscript.log_dilation_sign\nLp.Overlap.Manuscript.negAverage_parts\t+Lp.Overlap.Manuscript.ac_parts_interval\t+Lp.Overlap.Manuscript.boundary_zero\t+Lp.Overlap.Manuscript.raw_absolute\t+Lp.Overlap.Manuscript.raw_parts\nLp.Overlap.Manuscript.raw_parts\t+Lp.Overlap.Manuscript.ac_parts_interval\t+Lp.Overlap.Manuscript.raw_absolute\nLp.Overlap.V_weight_integrable\t+Lp.Overlap.beta_averages\nLp.Overlap.trunc_delta_fraction\t+Lp.Overlap.trunc_phi_comparison\nLp.PairKernel.Profile.on_segment\t+Lp.PairKernel.Profile.ordered\nLp.PairKernel.Profile.strict\t+Lp.PairKernel.Profile.on_segment\nLp.Space.Joint.origin_profile\t+Lp.Space.spatial_weak\nLp.Space.Joint.strict_from_joint\t+Lp.Space.Joint.origin_profile\nLp.Space.RotationInvariant.spherical\t+Lp.Space.rotation_transitive\nLp.Space.block_law\t+Lp.Space.blocks_permuted\nLp.Space.eta_average\t+Lp.Space.eq_of_densityLaw\t+Lp.Space.eta_law\nLp.Space.eta_valid\t+Lp.Space.RotationInvariant.spherical\nLp.Space.exact_diagonal\t+Lp.diagonal_normalized\nLp.Space.exact_radial\t+Lp.Space.Joint.origin_profile\t+Lp.Space.RotationInvariant.spherical\t+Lp.Space.balanced_physical\t+Lp.Space.ball_weak\t+Lp.Space.fixed_product\t+Lp.Space.fixed_profile\t+Lp.Space.physical_comparison\t+Lp.Space.physical_width_derivative\t+Lp.Space.physical_width_lower\t+Lp.Space.physical_width_value\t+Lp.Space.smooth_to_uniform\t+Lp.Space.spatial_weak\t+Lp.Space.spatial_weak_limit\t+Lp.Width.BoundedShape.expMotion_bound\t+Lp.Width.BoundedShape.expWidths_deriv\t+Lp.Width.BoundedShape.widthPath_deriv\t+Lp.Width.BoundedShape.widthPath_scaled\t-Lp.Width.FoldData.separate\t-Lp.Width.FoldData.weighted\t+Lp.Width.assembled_motion\t+Lp.Width.barExt_anti\t+Lp.Width.barExt_mass\t+Lp.Width.barExt_separation\t+Lp.Width.bar_root\t+Lp.Width.double_integral_barExt\t-Lp.Width.double_integral_comparison\t+Lp.Width.exchanged_eq\t+Lp.Width.fold_zero\t+Lp.Width.folded_halfline\t+Lp.Width.pair_motion\t-Lp.Width.paired_derivative\t-Lp.Width.paired_derivative_closed\t+Lp.Width.radialMarginal_integrable\t+Lp.Width.radial_largest\t+Lp.Width.radial_transfer\t+Lp.Width.trapezoid_weighted\t+Lp.Width.two_width_inequality\t+Lp.Width.widthPath_to_ray\t+Lp.Width.width_integral_bound\t+Lp.Width.width_transfer\t+Lp.Width.widthintegral\t+Lp.Width.widthintegral_lower\nLp.Space.fixed_product\t+Lp.PairKernel.Profile.ordered\t+Lp.Space.spatial_weak\nLp.Space.fixed_profile\t+Lp.Space.eq_of_densityLaw\t+Lp.Space.fixed_product\nLp.Space.pair_as_eta\t+Lp.Space.second_from_radial\nLp.Space.split_spatial\t+Lp.Space.eta_average\nLp.Space.strict_marginal_of_radial\t+Lp.Space.root_marginal_from_radial\nLp.Space.sumDensity_valid\t+Lp.Space.RotationInvariant.spherical\nLp.TwoClasses.arc_inc_onset\t+Lp.TwoClasses.arc_inc_normalized\nLp.TwoClasses.speed_positive\t+Lp.average_normalized\nLp.Width.ConditionalCoordinate.density\t+Lp.Width.ConditionalCoordinate.independent\t+Lp.Width.ConditionalCoordinate.joint\nLp.Width.ConditionalCoordinate.mean\t+Lp.Width.ConditionalCoordinate.density\nLp.Width.barExt_anti\t+Lp.Width.bar_left_limit\nLp.Width.bar_root\t+Lp.Width.bar_right_limit\nLp.Width.conditionalMean_ratio\t+Lp.Width.regular_coordinate\nLp.Width.density_coordinate_nonneg\t+Lp.Width.interval_sum_kernel\nLp.Width.exchanged_bound\t+Lp.Width.radialMarginal_integrable\nLp.Width.residual_nonnegative\t+Lp.Width.density_coordinate_nonneg\nLp.all_bounded\t-Lp.AnalyticInputs.balancing\t+Lp.Introduction.arc_bound_from\t+Lp.endpoint_only\nLp.arc_by_dimension\t+Lp.Arc.Fourier.interpolate_given\t+Lp.Arc.Fourier.section_interior\t+Lp.Arc.three_interior_original\t+Lp.Arc.three_signcondition\nLp.classification\t+Lp.Arc.Fourier.ClosedLayer.chord_deriv_within\t+Lp.Arc.Fourier.ClosedLayer.comparison_strict\t+Lp.Arc.Fourier.ClosedLayer.inner_rescaled\t+Lp.Arc.Fourier.ClosedLayer.rescaled_strict_anti\t+Lp.Arc.Fourier.ClosedLayer.support_closed\t+Lp.Arc.Fourier.ClosedLayer.support_deriv_double\t+Lp.Arc.Fourier.ClosedLayer.support_deriv_right\t+Lp.Arc.Fourier.ClosedLayer.support_deriv_strict\t+Lp.Arc.Fourier.ClosedLayer.support_strict\t+Lp.Arc.Fourier.Scale.Equation.star_bound_closed\t+Lp.Arc.Fourier.Scale.Equation.star_cont_sq\t+Lp.Arc.Fourier.Scale.Equation.star_deriv_closed\t+Lp.Arc.Fourier.Scale.Equation.star_residual\t+Lp.Arc.Fourier.Scale.Equation.star_second_closed\t+Lp.Arc.Fourier.density_crossing\t+Lp.Arc.Fourier.density_tail_order\t+Lp.Arc.Fourier.first_ratio\t+Lp.Arc.Fourier.reverse_chebyshev_integral\t+Lp.Arc.Fourier.second_ratio\t+Lp.Arc.Fourier.section_interior\t+Lp.Arc.fourth_convex\t+Lp.Arc.fourth_open\t+Lp.Arc.fourth_sign\t+Lp.Arc.three_interior_original\t+Lp.Arc.three_signcondition\t+Lp.Diagonal.convex_sign\t+Lp.Introduction.arc_bound_from\t+Lp.Overlap.Manuscript.L_odd_factor\t+Lp.Overlap.Manuscript.L_odd_inverse\t+Lp.Overlap.Manuscript.M_extension\t+Lp.Overlap.Manuscript.V_calculus\t+Lp.Overlap.Manuscript.ac_parts_interval\t+Lp.Overlap.Manuscript.delta_coefficient\t+Lp.Overlap.Manuscript.delta_even_series\t+Lp.Overlap.Manuscript.negAverage_parts\t+Lp.Overlap.Manuscript.oddL\t+Lp.Overlap.Manuscript.raw_parts\t+Lp.Overlap.analytic_inverse_exists\t+Lp.Overlap.analytic_odd_factor\t+Lp.PairKernel.Profile.on_segment\t+Lp.PairKernel.Profile.ordered\t+Lp.PairKernel.Profile.strict\t+Lp.Space.Joint.origin_profile\t+Lp.Space.Joint.strict_from_joint\t+Lp.Space.RadialRemainder.rotational\t+Lp.Space.RotationInvariant.spherical\t+Lp.Space.block_law\t+Lp.Space.eq_of_densityLaw\t+Lp.Space.eta_average\t+Lp.Space.eta_valid\t+Lp.Space.fixed_profile\t+Lp.Space.rotation_transitive\t+Lp.Space.spatial_weak\t+Lp.Space.split_spatial\t+Lp.Space.sumDensity_marginal\t+Lp.Space.sumDensity_valid\t+Lp.Width.ConditionalCoordinate.density\t+Lp.Width.ConditionalCoordinate.mean\t+Lp.Width.conditionalMean_ratio\t+Lp.Width.densityMean_ratio\t+Lp.Width.exchanged_bound\t+Lp.Width.radialMarginal_integrable\t+Lp.Width.regular_coordinate\t+Lp.all_bounded\t+Lp.arc_by_dimension\t+Lp.endpoint_only\t+Lp.sphere_global_iff\t+_private.BoundaryLaw.0.Lp.Arc.Fourier.compare_exp\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.wronskian_mono\t+_private.Restore5Parts.0.Lp.Overlap.Manuscript.parts_limit\t+_private.TailPair.0.Lp.Arc.Fourier.flux_bound\nLp.diagonal_sign\t+Lp.Density.W_normalized_deriv\nLp.endpoint_only\t+Lp.Introduction.arc_bound_from\t+Lp.arc_bound_exact\t+Lp.average_normalized\t+Lp.shape_on_level\t+Lp.sphere_global_iff\nLp.first_lobe_fourier\t+Lp.Arc.Fourier.LobeFamily.manuscriptI_eq\nLp.local_equal\t+Lp.average_normalized\nLp.manuscript_crossing\t+Lp.wn\t+Lp.wtwo\nLp.original_complete\t-Lp.AnalyticInputs.balancing\t+Lp.AppendZero.diag_padding\t+Lp.AppendZero.normalized\t+Lp.AppendZero.pad_unit\t+Lp.Appendix.Bn_uniform\t+Lp.Appendix.Bn_uniform_eventually\t+Lp.Appendix.crossing_expansion\t+Lp.Appendix.diagonal_uniform\t+Lp.Appendix.fourth_gap\t+Lp.Appendix.leading_eq\t+Lp.Appendix.leading_pos\t+Lp.Appendix.lower_error\t+Lp.Appendix.q_expansion\t+Lp.Appendix.q_limit\t+Lp.Appendix.q_order\t+Lp.Appendix.q_remainder\t+Lp.Appendix.reciprocal_error\t+Lp.Appendix.theta_error\t+Lp.Appendix.theta_order\t+Lp.Appendix.threshold_equivalent\t+Lp.Appendix.threshold_expansion\t+Lp.Appendix.uniform_bound\t+Lp.Appendix.upper_error\t+Lp.Arc.Estimates.physical\t+Lp.Arc.Fourier.C\t+Lp.Arc.Fourier.ClosedLayer.I_deriv\t+Lp.Arc.Fourier.ClosedLayer.M_inner\t+Lp.Arc.Fourier.ClosedLayer.M_right\t+Lp.Arc.Fourier.ClosedLayer.N_bound\t+Lp.Arc.Fourier.ClosedLayer.N_deriv\t+Lp.Arc.Fourier.ClosedLayer.N_differentiation\t+Lp.Arc.Fourier.ClosedLayer.N_layer\t+Lp.Arc.Fourier.ClosedLayer.N_right\t+Lp.Arc.Fourier.ClosedLayer.N_zero\t+Lp.Arc.Fourier.ClosedLayer.chart_deriv\t+Lp.Arc.Fourier.ClosedLayer.chord_deriv\t+Lp.Arc.Fourier.ClosedLayer.chord_deriv_within\t+Lp.Arc.Fourier.ClosedLayer.closed_layer\t+Lp.Arc.Fourier.ClosedLayer.comparison_strict\t+Lp.Arc.Fourier.ClosedLayer.dCone_inner\t+Lp.Arc.Fourier.ClosedLayer.dCone_integrable\t+Lp.Arc.Fourier.ClosedLayer.dCone_outer\t+Lp.Arc.Fourier.ClosedLayer.inner_rescaled\t+Lp.Arc.Fourier.ClosedLayer.interchange_derivative\t+Lp.Arc.Fourier.ClosedLayer.kernelJ_strict\t+Lp.Arc.Fourier.ClosedLayer.layer_deriv\t+Lp.Arc.Fourier.ClosedLayer.minor_before_swap\t+Lp.Arc.Fourier.ClosedLayer.phi_right\t+Lp.Arc.Fourier.ClosedLayer.phi_zero\t+Lp.Arc.Fourier.ClosedLayer.rescale_formula\t+Lp.Arc.Fourier.ClosedLayer.rescaled_strict_anti\t+Lp.Arc.Fourier.ClosedLayer.slopeM_bound\t+Lp.Arc.Fourier.ClosedLayer.supportI_deriv\t+Lp.Arc.Fourier.ClosedLayer.support_closed\t+Lp.Arc.Fourier.ClosedLayer.support_deriv_double\t+Lp.Arc.Fourier.ClosedLayer.support_deriv_right\t+Lp.Arc.Fourier.ClosedLayer.support_deriv_strict\t+Lp.Arc.Fourier.ClosedLayer.support_exact\t+Lp.Arc.Fourier.ClosedLayer.support_le\t+Lp.Arc.Fourier.ClosedLayer.support_rep\t+Lp.Arc.Fourier.ClosedLayer.support_strict\t+Lp.Arc.Fourier.ClosedLayer.ψ_anti\t+Lp.Arc.Fourier.F\t+Lp.Arc.Fourier.H_odd_series\t+Lp.Arc.Fourier.H_through_min\t+Lp.Arc.Fourier.J\t+Lp.Arc.Fourier.LobeFamily.D\t+Lp.Arc.Fourier.LobeFamily.D_alternating\t+Lp.Arc.Fourier.LobeFamily.D_deriv\t+Lp.Arc.Fourier.LobeFamily.D_expectation\t+Lp.Arc.Fourier.LobeFamily.F5\t+Lp.Arc.Fourier.LobeFamily.F5_first\t+Lp.Arc.Fourier.LobeFamily.F5_second\t+Lp.Arc.Fourier.LobeFamily.F5_signs\t+Lp.Arc.Fourier.LobeFamily.FirstContact.F5_log_expectation\t+Lp.Arc.Fourier.LobeFamily.FirstContact.G_dominated\t+Lp.Arc.Fourier.LobeFamily.FirstContact.h_expectation\t+Lp.Arc.Fourier.LobeFamily.FirstContact.h_expectation_ode\t+Lp.Arc.Fourier.LobeFamily.FirstContact.h₂_integral\t+Lp.Arc.Fourier.LobeFamily.FirstContact.h₂_positive\t+Lp.Arc.Fourier.LobeFamily.FirstContact.logG_first\t+Lp.Arc.Fourier.LobeFamily.FirstContact.logG_second\t+Lp.Arc.Fourier.LobeFamily.FirstContact.numerator_int\t+Lp.Arc.Fourier.LobeFamily.FirstContact.on_first_lobe\t+Lp.Arc.Fourier.LobeFamily.FirstContact.positive_integrand\t+Lp.Arc.Fourier.LobeFamily.FirstContact.scale_loss\t+Lp.Arc.Fourier.LobeFamily.FirstContact.scaled_origin\t+Lp.Arc.Fourier.LobeFamily.FirstContact.weightedG_derivatives\t+Lp.Arc.Fourier.LobeFamily.H\t+Lp.Arc.Fourier.LobeFamily.H_deriv\t+Lp.Arc.Fourier.LobeFamily.H₀\t+Lp.Arc.Fourier.LobeFamily.P_product\t+Lp.Arc.Fourier.LobeFamily.Shape.doubled_bound\t+Lp.Arc.Fourier.LobeFamily.arc_fourth\t+Lp.Arc.Fourier.LobeFamily.chi_deriv_D\t+Lp.Arc.Fourier.LobeFamily.chi_from_H\t+Lp.Arc.Fourier.LobeFamily.entireH_diff\t+Lp.Arc.Fourier.LobeFamily.eta\t+Lp.Arc.Fourier.LobeFamily.eta_bounds\t+Lp.Arc.Fourier.LobeFamily.eta_moments\t+Lp.Arc.Fourier.LobeFamily.family5_ode\t+Lp.Arc.Fourier.LobeFamily.first_minimum\t+Lp.Arc.Fourier.LobeFamily.fourshape\t+Lp.Arc.Fourier.LobeFamily.hazard_origin\t+Lp.Arc.Fourier.LobeFamily.jet_deriv\t+Lp.Arc.Fourier.LobeFamily.jet_iterated\t+Lp.Arc.Fourier.LobeFamily.jet_strict\t+Lp.Arc.Fourier.LobeFamily.jet_top_strict\t+Lp.Arc.Fourier.LobeFamily.law_density\t+Lp.Arc.Fourier.LobeFamily.law_eta\t+Lp.Arc.Fourier.LobeFamily.law_mean\t+Lp.Arc.Fourier.LobeFamily.lobeenvelope\t+Lp.Arc.Fourier.LobeFamily.manuscriptI_eq\t+Lp.Arc.Fourier.LobeFamily.manuscript_hazard\t+Lp.Arc.Fourier.LobeFamily.manuscript_potential\t+Lp.Arc.Fourier.LobeFamily.mean_origin\t+Lp.Arc.Fourier.LobeFamily.next_bound\t+Lp.Arc.Fourier.LobeFamily.origin_moment\t+Lp.Arc.Fourier.LobeFamily.poly_limit\t+Lp.Arc.Fourier.LobeFamily.power_lobe\t+Lp.Arc.Fourier.LobeFamily.probability\t+Lp.Arc.Fourier.LobeFamily.product_majorant\t+Lp.Arc.Fourier.LobeFamily.rate_reciprocal\t+Lp.Arc.Fourier.LobeFamily.shape_statement\t+Lp.Arc.Fourier.LobeFamily.slope_first\t+Lp.Arc.Fourier.LobeFamily.slope_hazard\t+Lp.Arc.Fourier.LobeFamily.slope_zero_exists\t+Lp.Arc.Fourier.LobeFamily.tail_envelope\t+Lp.Arc.Fourier.LobeFamily.weighted5_density\t+Lp.Arc.Fourier.LobeFamily.weighted5_expectation\t+Lp.Arc.Fourier.LobeFamily.weighted5_one\t+Lp.Arc.Fourier.PairWindow\t+Lp.Arc.Fourier.PairWindow.Q_formula\t+Lp.Arc.Fourier.PairWindow.ordered\t+Lp.Arc.Fourier.PairWindow.substitution\t+Lp.Arc.Fourier.PairWindow.t_density\t+Lp.Arc.Fourier.PairWindow.t_law\t+Lp.Arc.Fourier.PairWindow.weight_formula\t+Lp.Arc.Fourier.Quadratic.K_at_zero\t+Lp.Arc.Fourier.Quadratic.K_diff\t+Lp.Arc.Fourier.Quadratic.P_deriv\t+Lp.Arc.Fourier.Quadratic.P_le\t+Lp.Arc.Fourier.Quadratic.Q_strict\t+Lp.Arc.Fourier.Quadratic.R_strict\t+Lp.Arc.Fourier.Quadratic.beta_pos\t+Lp.Arc.Fourier.Quadratic.curvature_exp\t+Lp.Arc.Fourier.Quadratic.curvature_exp_closed\t+Lp.Arc.Fourier.Quadratic.curvature_tangent_closed\t+Lp.Arc.Fourier.Quadratic.factor_ratios\t+Lp.Arc.Fourier.Quadratic.four_roots\t+Lp.Arc.Fourier.Quadratic.inverse_lobe_quadratic\t+Lp.Arc.Fourier.Quadratic.logRatio_convex\t+Lp.Arc.Fourier.Quadratic.speed_lower\t+Lp.Arc.Fourier.Quadratic.weighted_exponential\t+Lp.Arc.Fourier.Root.First.before\t+Lp.Arc.Fourier.Root.First.lower\t+Lp.Arc.Fourier.Root.First.minimum\t+Lp.Arc.Fourier.Root.sinc_critical_value\t+Lp.Arc.Fourier.Scale.Equation.differential\t+Lp.Arc.Fourier.Scale.Equation.parts_identity\t+Lp.Arc.Fourier.Scale.Equation.star_bound\t+Lp.Arc.Fourier.Scale.Equation.star_bound_closed\t+Lp.Arc.Fourier.Scale.Equation.star_cont_sq\t+Lp.Arc.Fourier.Scale.Equation.star_deriv\t+Lp.Arc.Fourier.Scale.Equation.star_deriv_closed\t+Lp.Arc.Fourier.Scale.Equation.star_residual\t+Lp.Arc.Fourier.Scale.Equation.star_second\t+Lp.Arc.Fourier.Scale.Equation.star_second_closed\t+Lp.Arc.Fourier.Scale.Equation.tangent_bound\t+Lp.Arc.Fourier.Scale.Zstar\t+Lp.Arc.Fourier.Scale.boundary_bigO\t+Lp.Arc.Fourier.Scale.mix_square_lower\t+Lp.Arc.Fourier.Scale.omega_log_derivative\t+Lp.Arc.Fourier.Scale.parts\t+Lp.Arc.Fourier.Scale.parts_equal\t+Lp.Arc.Fourier.Scale.scaleGap\t+Lp.Arc.Fourier.Scale.wLaw\t+Lp.Arc.Fourier.Scale.wLaw_eq\t+Lp.Arc.Fourier.Scale.w_first\t+Lp.Arc.Fourier.Scale.w_mean_compare\t+Lp.Arc.Fourier.Scale.w_mono\t+Lp.Arc.Fourier.Scale.w_second\t+Lp.Arc.Fourier.Scale.w_strict\t+Lp.Arc.Fourier.Shape.chord\t+Lp.Arc.Fourier.Sturm.homogeneous3\t+Lp.Arc.Fourier.Sturm.homogeneous5\t+Lp.Arc.Fourier.Sturm.normalized_ratio\t+Lp.Arc.Fourier.Sturm.regular_five\t+Lp.Arc.Fourier.Sturm.regular_three\t+Lp.Arc.Fourier.Sturm.small_g\t+Lp.Arc.Fourier.Sturm.z5_at_origin\t+Lp.Arc.Fourier.Sturm.z5_sinc\t+Lp.Arc.Fourier.TailFactor.E_decreasing\t+Lp.Arc.Fourier.TailFactor.F_continuous\t+Lp.Arc.Fourier.TailFactor.F_formula\t+Lp.Arc.Fourier.TailFactor.F_half\t+Lp.Arc.Fourier.TailFactor.F_strict\t+Lp.Arc.Fourier.TailFactor.F_third\t+Lp.Arc.Fourier.TailFactor.F_zero\t+Lp.Arc.Fourier.TailFactor.T\t+Lp.Arc.Fourier.TailFactor.T_decreasing\t+Lp.Arc.Fourier.TailFactor.T_eight_ninths\t+Lp.Arc.Fourier.TailFactor.T_five_sixths\t+Lp.Arc.Fourier.TailFactor.T_one\t+Lp.Arc.Fourier.TailFactor.T_repr\t+Lp.Arc.Fourier.TailFactor.coth_bound\t+Lp.Arc.Fourier.TailFactor.fourthRoot_convex\t+Lp.Arc.Fourier.TailFactor.fourthRoot_quarter\t+Lp.Arc.Fourier.TailFactor.log_bound_exact\t+Lp.Arc.Fourier.TailFactor.sinh_exp\t+Lp.Arc.Fourier.TailFactor.two_geom\t+Lp.Arc.Fourier.U\t+Lp.Arc.Fourier.U_normalized\t+Lp.Arc.Fourier.Window.first_zero_bounds\t+Lp.Arc.Fourier.Window.gap_bounds\t+Lp.Arc.Fourier.Window.gap_precise\t+Lp.Arc.Fourier.Window.paired_window\t+Lp.Arc.Fourier.Window.r₀_slope\t+Lp.Arc.Fourier.Window.slope_strict_fraction\t+Lp.Arc.Fourier.Window.slope_strict_polynomial\t+Lp.Arc.Fourier.Y\t+Lp.Arc.Fourier.beta_centered\t+Lp.Arc.Fourier.boundary_of_radius\t+Lp.Arc.Fourier.bracket_strict\t+Lp.Arc.Fourier.centerBound_le\t+Lp.Arc.Fourier.centered_identity\t+Lp.Arc.Fourier.centered_second\t+Lp.Arc.Fourier.chi_beyond\t+Lp.Arc.Fourier.chi_cap\t+Lp.Arc.Fourier.chi_lower\t+Lp.Arc.Fourier.chi_mul_bound\t+Lp.Arc.Fourier.chi_mul_deriv_le\t+Lp.Arc.Fourier.chi_mul_lipschitz\t+Lp.Arc.Fourier.chi_oscillation\t+Lp.Arc.Fourier.chi_sinc\t+Lp.Arc.Fourier.chordError\t+Lp.Arc.Fourier.chordError_decreasing\t+Lp.Arc.Fourier.comparisonExt_cont\t+Lp.Arc.Fourier.comparisonExt_deriv\t+Lp.Arc.Fourier.comparison_lower_n\t+Lp.Arc.Fourier.comparison_quadratic\t+Lp.Arc.Fourier.comparison_upper\t+Lp.Arc.Fourier.curvature_deriv\t+Lp.Arc.Fourier.curvature_deriv_closed\t+Lp.Arc.Fourier.curvature_deriv_full\t+Lp.Arc.Fourier.curvature_identity\t+Lp.Arc.Fourier.curvature_identity_closed\t+Lp.Arc.Fourier.curvature_range_exact\t+Lp.Arc.Fourier.curve_strict\t+Lp.Arc.Fourier.decay\t+Lp.Arc.Fourier.density_crossing\t+Lp.Arc.Fourier.density_tail_order\t+Lp.Arc.Fourier.direction3_uniform\t+Lp.Arc.Fourier.direction_avg\t+Lp.Arc.Fourier.ell\t+Lp.Arc.Fourier.ell_last_strict\t+Lp.Arc.Fourier.endpoint_bound\t+Lp.Arc.Fourier.endpoint_nonneg\t+Lp.Arc.Fourier.energy\t+Lp.Arc.Fourier.energy_left\t+Lp.Arc.Fourier.energy_left_strict\t+Lp.Arc.Fourier.envelope_integral\t+Lp.Arc.Fourier.envelope_low\t+Lp.Arc.Fourier.envelope_of_boundary\t+Lp.Arc.Fourier.even_remainder\t+Lp.Arc.Fourier.exact_majorant\t+Lp.Arc.Fourier.exact_shape\t+Lp.Arc.Fourier.expectation\t+Lp.Arc.Fourier.expectation_one\t+Lp.Arc.Fourier.expo_holder\t+Lp.Arc.Fourier.exponential_moment\t+Lp.Arc.Fourier.first_lobe_decay\t+Lp.Arc.Fourier.first_piece_bound\t+Lp.Arc.Fourier.first_radius_bound\t+Lp.Arc.Fourier.first_radius_epsilon\t+Lp.Arc.Fourier.first_radius_pi\t+Lp.Arc.Fourier.first_ratio\t+Lp.Arc.Fourier.first_zero\t+Lp.Arc.Fourier.forty_nine_fortieths\t+Lp.Arc.Fourier.fourzeros\t+Lp.Arc.Fourier.full_chord\t+Lp.Arc.Fourier.gammaMean\t+Lp.Arc.Fourier.gammaMonomial_succ\t+Lp.Arc.Fourier.gamma_layer\t+Lp.Arc.Fourier.gamma_moments\t+Lp.Arc.Fourier.hazard_deriv\t+Lp.Arc.Fourier.hazard_power_mean\t+Lp.Arc.Fourier.hazard_refined\t+Lp.Arc.Fourier.height_bound\t+Lp.Arc.Fourier.high_error\t+Lp.Arc.Fourier.iconvex\t+Lp.Arc.Fourier.iconvex_interval\t+Lp.Arc.Fourier.intermediatePower\t+Lp.Arc.Fourier.interpolate\t+Lp.Arc.Fourier.interpolate_area\t+Lp.Arc.Fourier.interpolate_given\t+Lp.Arc.Fourier.interpolate_section\t+Lp.Arc.Fourier.invLobe_deriv\t+Lp.Arc.Fourier.invWeight\t+Lp.Arc.Fourier.inverse_lobe_cubic\t+Lp.Arc.Fourier.inversion\t+Lp.Arc.Fourier.k_range\t+Lp.Arc.Fourier.lam\t+Lp.Arc.Fourier.lam_strict\t+Lp.Arc.Fourier.laplace\t+Lp.Arc.Fourier.logPhi_bound\t+Lp.Arc.Fourier.logPhi_deriv\t+Lp.Arc.Fourier.logPhi_square\t+Lp.Arc.Fourier.log_tilt_concave\t+Lp.Arc.Fourier.main_error\t+Lp.Arc.Fourier.main_identity\t+Lp.Arc.Fourier.main_quadratic\t+Lp.Arc.Fourier.mainpart\t+Lp.Arc.Fourier.mainpart_lower\t+Lp.Arc.Fourier.major_left\t+Lp.Arc.Fourier.major_right\t+Lp.Arc.Fourier.manuscriptPsi_anti\t+Lp.Arc.Fourier.manuscript_chord\t+Lp.Arc.Fourier.manuscript_estimates\t+Lp.Arc.Fourier.manuscript_mgf\t+Lp.Arc.Fourier.mgfBound\t+Lp.Arc.Fourier.mgf_of_window\t+Lp.Arc.Fourier.mix_fourth\t+Lp.Arc.Fourier.mix_order\t+Lp.Arc.Fourier.mix_ratio\t+Lp.Arc.Fourier.mixed_chi\t+Lp.Arc.Fourier.omegaS\t+Lp.Arc.Fourier.paired_cosh_average\t+Lp.Arc.Fourier.paired_sinh_bound\t+Lp.Arc.Fourier.pairing_conditions\t+Lp.Arc.Fourier.pointwise_major\t+Lp.Arc.Fourier.potential_repr\t+Lp.Arc.Fourier.power_quadratic\t+Lp.Arc.Fourier.precise_pair\t+Lp.Arc.Fourier.prefactor_strict\t+Lp.Arc.Fourier.profileSlope_pos\t+Lp.Arc.Fourier.profile_decreases_to_D\t+Lp.Arc.Fourier.profile_power_lower\t+Lp.Arc.Fourier.profile_reflect\t+Lp.Arc.Fourier.radial_beta_sinc\t+Lp.Arc.Fourier.radial_characteristic\t+Lp.Arc.Fourier.radius_chain\t+Lp.Arc.Fourier.ratio\t+Lp.Arc.Fourier.reverse_chebyshev_integral\t+Lp.Arc.Fourier.right_expectation\t+Lp.Arc.Fourier.scaledInv_lt\t+Lp.Arc.Fourier.second_ratio\t+Lp.Arc.Fourier.section_interior\t+Lp.Arc.Fourier.sinc₀_lower\t+Lp.Arc.Fourier.slope_first_bound\t+Lp.Arc.Fourier.slope_positive_inverse\t+Lp.Arc.Fourier.slope_root_bound\t+Lp.Arc.Fourier.speed_deriv\t+Lp.Arc.Fourier.split\t+Lp.Arc.Fourier.standard_zero_bound\t+Lp.Arc.Fourier.standardized_radius\t+Lp.Arc.Fourier.tailData\t+Lp.Arc.Fourier.tailFreq\t+Lp.Arc.Fourier.tailGap\t+Lp.Arc.Fourier.tailQ\t+Lp.Arc.Fourier.tailWeight\t+Lp.Arc.Fourier.tail_after_first_piece\t+Lp.Arc.Fourier.tail_at_cut\t+Lp.Arc.Fourier.tail_integral_bound\t+Lp.Arc.Fourier.tail_one\t+Lp.Arc.Fourier.tail_ratio_integral\t+Lp.Arc.Fourier.tail_small\t+Lp.Arc.Fourier.tailsmall\t+Lp.Arc.Fourier.tailuniform\t+Lp.Arc.Fourier.theta_moment\t+Lp.Arc.Fourier.tilt_nonneg\t+Lp.Arc.Fourier.uniform_of_tail\t+Lp.Arc.Fourier.uniformdiag\t+Lp.Arc.Fourier.weight_inv\t+Lp.Arc.Fourier.weight_inv_quotient\t+Lp.Arc.Fourier.weight_normalized\t+Lp.Arc.Fourier.weight_unique\t+Lp.Arc.Fourier.widthD_deriv\t+Lp.Arc.OverlapData.critical\t+Lp.Arc.OverlapData.ratio\t+Lp.Arc.arc_coordinates\t+Lp.Arc.arc_split\t-Lp.Arc.area_minimum\t+Lp.Arc.budget\t+Lp.Arc.coord\t+Lp.Arc.coord_strictAnti\t+Lp.Arc.criticalMinimum\t+Lp.Arc.critical_from_sign\t-Lp.Arc.critical_iff_sqrt\t+Lp.Arc.critical_of_positive_interval\t+Lp.Arc.critical_with_open_interval\t+Lp.Arc.density\t+Lp.Arc.diagonal_stationary\t+Lp.Arc.differentiate_weighted\t+Lp.Arc.dim_three_strict\t+Lp.Arc.endpoint_after_minima\t+Lp.Arc.fourth\t+Lp.Arc.fourth_convex\t+Lp.Arc.fourth_interpolates\t+Lp.Arc.fourth_open\t+Lp.Arc.fourth_sign\t+Lp.Arc.fourth_strictAnti\t+Lp.Arc.high_dim\t+Lp.Arc.left_interval\t+Lp.Arc.moment\t+Lp.Arc.no_min\t+Lp.Arc.onset_lt_half\t-Lp.Arc.original_positive\t+Lp.Arc.positive_interval\t+Lp.Arc.positive_interval_exact\t+Lp.Arc.positive_nonempty_bounded\t+Lp.Arc.positive_ordConnected\t+Lp.Arc.positive_witness\t+Lp.Arc.right_interval\t-Lp.Arc.secant_factor\t+Lp.Arc.squares_diff\t+Lp.Arc.stationary\t+Lp.Arc.strict_minimum_of_second\t+Lp.Arc.tail_chord\t+Lp.Arc.tail_chord_iff\t-Lp.Arc.three_critical\t-Lp.Arc.three_excludes_endpoint_max\t+Lp.Arc.three_interior_original\t+Lp.Arc.three_signcondition\t+Lp.Arc.two_chords\t+Lp.Arc.uniform_z_derivative\t+Lp.Arc.weight\t+Lp.Arc.weight_spec\t+Lp.Arc.weighted\t+Lp.Arc.zero_moment\t+Lp.Bounds.B_strict\t+Lp.Bounds.UniqueMaximum\t+Lp.Bounds.at_most_one\t+Lp.Bounds.compare_threshold\t+Lp.Bounds.cutoff_by_series\t+Lp.Bounds.derivative_margin\t+Lp.Bounds.euler_bound_exact\t+Lp.Bounds.euler_term_lambda\t+Lp.Bounds.improve_origin_interval\t+Lp.Bounds.lambdaTerm_strict\t+Lp.Bounds.lambda_by_series\t+Lp.Bounds.lambda_margin\t+Lp.Bounds.log_rate_cutoff\t+Lp.Bounds.log_two_lower\t+Lp.Bounds.log_two_odd\t+Lp.Bounds.low_intervals\t+Lp.Bounds.low_values\t+Lp.Bounds.neg_log_bound\t+Lp.Bounds.pair_deriv_negative\t+Lp.Bounds.series_constants\t+Lp.Bounds.series_sum\t+Lp.Bounds.strictAnti_log_rate\t+Lp.Bounds.telescope_tail\t+Lp.C_origin\t-Lp.Cited.BrazitikosEskenazisConcavity\t-Lp.Cited.Slab.section_limit\t-Lp.Cited.ball_cube_maximal\t-Lp.Cited.brazitikos_eskenazis_concavity\t-Lp.Cited.caetano_barthe\t-Lp.Cited.coordinate_maximal\t-Lp.Cited.euclidean_sections_congruent\t-Lp.Cited.gauss_compare\t-Lp.Cited.meyer_pajor\t-Lp.Cited.theta_decreasing\t+Lp.CrossingHyp.lt_one\t+Lp.Curv.wt_int\t+Lp.Density.W_convolution_deriv\t+Lp.Density.W_normalized_deriv\t+Lp.Density.Z_section\t+Lp.Density.Z_volume\t+Lp.Density.convD\t+Lp.Density.convD_shift\t+Lp.Density.diag_prefix_plane\t-Lp.Density.dotG_test\t+Lp.Density.profile_hasDerivAt\t+Lp.Density.profile_succ\t+Lp.Density.profile_zero\t+Lp.Density.test_positive\t+Lp.Diagonal.MomentData.positive\t+Lp.Diagonal.convex_sign\t+Lp.Diagonal.dg_formula\t+Lp.Diagonal.dg_zero_moment\t+Lp.Diagonal.local_gaussian\t+Lp.Diagonal.log_density_identity\t+Lp.Eligible.split\t+Lp.FourierTail.W_convolution\t+Lp.FourierTail.chi_L1\t+Lp.FourierTail.chi_expectation\t+Lp.FourierTail.chi_second_bound\t+Lp.FourierTail.chi_second_formula\t+Lp.FourierTail.convolution_inversion\t+Lp.FourierTail.density_scaled\t+Lp.FourierTail.dg2\t+Lp.FourierTail.diagonal_inversion\t+Lp.FourierTail.diagonal_marginal\t+Lp.FourierTail.int_g2\t+Lp.FourierTail.inversion_unit\t+Lp.FourierTail.marginal_scaled\t+Lp.FourierTail.normalized_by_density\t+Lp.FourierTail.real_inversion_all\t+Lp.FourierTail.second_derivative_integrable\t+Lp.FourierTail.standard_density\t+Lp.FourierTail.standard_law\t+Lp.FourierTail.standard_moment\t+Lp.FourierTail.standard_scale\t+Lp.FourierTail.variance_formula\t+Lp.Introduction.A_C1_squared\t+Lp.Introduction.arc_bound_area\t+Lp.Introduction.arc_bound_from\t+Lp.Introduction.arc_local_area\t-Lp.Introduction.comparison_except_one\t+Lp.Introduction.comparison_except_one_of\t+Lp.Introduction.consequences_of\t+Lp.Introduction.diagonal_asymptotic\t+Lp.Introduction.diagonal_limit\t+Lp.Introduction.diagonal_threshold\t+Lp.Introduction.dimension_free\t+Lp.Introduction.dimension_free_le\t-Lp.Introduction.eventual_strict_improvement\t+Lp.Introduction.eventual_unique\t-Lp.Introduction.finite_attained_limit\t+Lp.Introduction.finite_maximum\t+Lp.Introduction.konig\t+Lp.Introduction.maximalVolume\t+Lp.Introduction.normalized_pair_value\t+Lp.Introduction.padding_exists\t+Lp.Introduction.planar_formula\t+Lp.Introduction.sharp\t-Lp.Introduction.universal_pair_threshold\t+Lp.Layers.LocalArea.A_joint\t+Lp.Layers.LocalArea.DF_bound\t+Lp.Layers.LocalArea.J_C1\t+Lp.Layers.LocalArea.J_deriv\t+Lp.Layers.LocalArea.J_joint\t+Lp.Layers.LocalArea.gaussian_control\t+Lp.Layers.LocalArea.has_pivot\t+Lp.Layers.LocalArea.section_C1\t+Lp.Layers.LocalArea.sphere_continuous\t+Lp.Layers.LocalArea.weighted_int\t+Lp.Layers.axis_density\t+Lp.Layers.axis_volume\t+Lp.Layers.c\t+Lp.Layers.chart_integral\t+Lp.Layers.density_identity\t+Lp.Layers.density_scale\t+Lp.Layers.event_density\t+Lp.Layers.f\t+Lp.Layers.f_deriv\t+Lp.Layers.offset_remainder\t+Lp.Layers.pair_kernel\t+Lp.Layers.prelim_density\t+Lp.Layers.remainder_cons_density\t+Lp.Layers.section_density\t+Lp.Layers.triple_kernel\t+Lp.Low.AllDim.D_normalized\t+Lp.Low.AllDim.F_binomial\t+Lp.Low.AllDim.F_step\t+Lp.Low.AllDim.L_integral\t+Lp.Low.AllDim.L_jensen\t+Lp.Low.AllDim.L_one_exact\t+Lp.Low.AllDim.L_ratio\t+Lp.Low.AllDim.U\t+Lp.Low.AllDim.U_power\t+Lp.Low.AllDim.U_reflection\t+Lp.Low.AllDim.binomial_expectation\t+Lp.Low.AllDim.box_ray_expansion\t+Lp.Low.AllDim.collapse\t+Lp.Low.AllDim.finite_jensen\t+Lp.Low.AllDim.finite_simplex\t+Lp.Low.AllDim.jensen_shifted\t+Lp.Low.AllDim.joint_integrable\t+Lp.Low.AllDim.joint_slice\t+Lp.Low.AllDim.middle\t+Lp.Low.AllDim.nested_simplex\t+Lp.Low.AllDim.normalized_cut\t+Lp.Low.AllDim.normalized_ratio\t+Lp.Low.AllDim.original_ratio\t+Lp.Low.AllDim.pair_reflected\t+Lp.Low.AllDim.pref_product\t+Lp.Low.AllDim.radius_ratio\t+Lp.Low.AllDim.ratio_det\t+Lp.Low.AllDim.ratio_differential\t+Lp.Low.AllDim.ratio_image\t+Lp.Low.AllDim.ratio_injective\t+Lp.Low.AllDim.ratio_substitution\t+Lp.Low.AllDim.ratios_after_time\t+Lp.Low.AllDim.raw_formula\t+Lp.Low.AllDim.ray_box\t+Lp.Low.AllDim.ray_convolution\t+Lp.Low.AllDim.sample_density\t+Lp.Low.AllDim.sample_formula\t+Lp.Low.AllDim.sample_integral\t+Lp.Low.AllDim.sample_signed\t+Lp.Low.AllDim.scaledSum\t+Lp.Low.AllDim.time_moment\t+Lp.Low.AllDim.translated_closed\t+Lp.Low.Cubic.L2_triangle\t+Lp.Low.Cubic.L3_ge_L2\t+Lp.Low.Cubic.cubic_upper\t+Lp.Low.Cubic.l2_pair\t+Lp.Low.Cubic.l2_tail\t+Lp.Low.Cubic.lower_eval\t+Lp.Low.Cubic.norm_power\t+Lp.Low.Cubic.rms_lower\t+Lp.Low.Cubic.root_bounds\t+Lp.Low.Cubic.root_lower\t+Lp.Low.Cubic.signed_pair\t+Lp.Low.Cubic.symmetric_shift\t+Lp.Low.Cubic.truncated_shift\t+Lp.Low.Cubic.upper_eval\t+Lp.Low.DY_bounds\t+Lp.Low.DY_formula\t+Lp.Low.D_lower_near\t+Lp.Low.D_raw\t+Lp.Low.Dmass\t+Lp.Low.Dmoments\t+Lp.Low.F3\t+Lp.Low.F4\t+Lp.Low.F5\t+Lp.Low.F_left4\t+Lp.Low.F_left5\t+Lp.Low.F_right5\t+Lp.Low.L\t+Lp.Low.L3_mono\t+Lp.Low.L4_dirichlet\t+Lp.Low.L5_dirichlet\t+Lp.Low.L_expectation\t+Lp.Low.L_nonneg\t+Lp.Low.L_order\t+Lp.Low.R_centered\t+Lp.Low.R_moment\t+Lp.Low.R_poly\t+Lp.Low.Sample.U_complement\t+Lp.Low.Sample.U_middle_four\t+Lp.Low.Sample.U_paired\t+Lp.Low.Sample.V3_expectation\t+Lp.Low.Sample.Y\t+Lp.Low.Sample.Y_centered\t+Lp.Low.Sample.Y_moment\t+Lp.Low.Sample.coordinate_moment\t+Lp.Low.Sample.moment2\t+Lp.Low.Sample.moment3\t+Lp.Low.Sample.moment4\t+Lp.Low.Sample.sample_mean\t+Lp.Low.U_step\t+Lp.Low.box_mixture\t+Lp.Low.centered_linear\t+Lp.Low.centered_n\t+Lp.Low.centered_poly_law\t+Lp.Low.compare_integrals\t+Lp.Low.conditional_mono\t+Lp.Low.correction_interval\t+Lp.Low.corrections_lower\t+Lp.Low.corrections_upper\t+Lp.Low.d_moment\t+Lp.Low.dpow_bounds\t+Lp.Low.exp_power_map\t+Lp.Low.exponential\t+Lp.Low.likelihood_order\t+Lp.Low.low_table\t+Lp.Low.low_tests\t+Lp.Low.m\t+Lp.Low.moment\t+Lp.Low.negative_cut_int\t-Lp.Low.pair_jensen\t+Lp.Low.payoff\t+Lp.Low.product_simplex\t+Lp.Low.radii\t+Lp.Low.radius_probability\t+Lp.Low.ratio_deriv\t+Lp.Low.ratio_jacobian\t-Lp.Low.ratio_sub\t+Lp.Low.scaled_density\t+Lp.Low.simplex_dirichlet\t-Lp.Low.tetra_bound\t+Lp.Low.tetra_factorial\t+Lp.Low.tetra_factorial_lt\t+Lp.Low.tetra_moment\t+Lp.Low.tilt\t+Lp.Low.tilt_ratio_mono\t+Lp.Low.tilt_ratio_strict\t+Lp.Low.weighted_mean\t+Lp.Maximizes\t+Lp.Mixing.abs_power_gamma_pos\t+Lp.Mixing.betaAvg_one\t+Lp.Mixing.betaWeight\t+Lp.Mixing.beta_gamma\t+Lp.Mixing.beta_gamma_avg\t+Lp.Mixing.density_moment\t+Lp.Mixing.gammaWeight\t+Lp.Mixing.joint_beta_gamma\t+Lp.Mixing.joint_beta_gamma_integrable\t+Lp.Mixing.radial_beta\t+Lp.Mixing.raw_moment\t+Lp.Moments.C_eq\t+Lp.Moments.C_strict\t+Lp.Moments.Euler.first_product\t+Lp.Moments.Euler.gamma_limit_open\t+Lp.Moments.Euler.log_derivative\t+Lp.Moments.Euler.ratio_strict\t+Lp.Moments.Euler.second_product\t+Lp.Moments.Euler.second_strict\t+Lp.Moments.Euler.series_closed\t+Lp.Moments.Euler.uniform_open\t+Lp.Moments.endpoints\t+Lp.Moments.log_rate_strict\t+Lp.Moments.log_strict\t+Lp.Moments.theta_strict\t+Lp.Numerical.A_bounds\t+Lp.Numerical.Bn\t+Lp.Numerical.Bn_at_crossing\t+Lp.Numerical.Bn_sign\t+Lp.Numerical.BoundsConclusion\t+Lp.Numerical.Bp\t+Lp.Numerical.C_p10\t+Lp.Numerical.C_sq\t-Lp.Numerical.D_step\t+Lp.Numerical.H_slope\t+Lp.Numerical.R_logGamma_second\t+Lp.Numerical.R_second_step\t+Lp.Numerical.T\t+Lp.Numerical.T_U\t+Lp.Numerical.W_at0\t+Lp.Numerical.W_at1\t+Lp.Numerical.W_interval\t+Lp.Numerical.W_sq\t+Lp.Numerical.appendix\t+Lp.Numerical.artanh_log\t+Lp.Numerical.artanh_one_third\t+Lp.Numerical.check_m\t+Lp.Numerical.check_power\t+Lp.Numerical.cor_bounds\t+Lp.Numerical.delta_bounds_convex\t+Lp.Numerical.delta_nonneg\t+Lp.Numerical.delta_pos_of_convex\t+Lp.Numerical.delta_square\t+Lp.Numerical.delta_upper\t+Lp.Numerical.error_bounds_full\t+Lp.Numerical.euler_psi\t+Lp.Numerical.euler_second\t+Lp.Numerical.exp_at\t+Lp.Numerical.exp_fifth\t+Lp.Numerical.gapD_pair\t+Lp.Numerical.high_at_crossing\t+Lp.Numerical.limit_interval\t+Lp.Numerical.locate_dimension\t+Lp.Numerical.locate_dimension_four\t+Lp.Numerical.log_bounds\t+Lp.Numerical.log_m_bounds\t+Lp.Numerical.lowdiag\t+Lp.Numerical.manuscript_log2\t+Lp.Numerical.manuscript_pi\t+Lp.Numerical.numerical_log_range\t+Lp.Numerical.second_telescope\t+Lp.Numerical.sharpComparison_of\t+Lp.Numerical.shifted_ratio\t+Lp.Numerical.sixth\t+Lp.Numerical.telescopeU\t+Lp.Numerical.ten\t+Lp.Numerical.theta_eq\t+Lp.Numerical.theta_p10_strict\t+Lp.Orbit\t+Lp.Orbit.volume_eq\t+Lp.Overlap.Dplus_identity\t+Lp.Overlap.J\t+Lp.Overlap.K_pos\t+Lp.Overlap.LStar\t+Lp.Overlap.L_decr\t+Lp.Overlap.L_strict_left\t-Lp.Overlap.LocalPhi.coord_inverse\t+Lp.Overlap.LocalPhi.factor_origin\t+Lp.Overlap.M\t+Lp.Overlap.M_strict\t+Lp.Overlap.M_unit_deriv\t+Lp.Overlap.M_unit_identity\t+Lp.Overlap.M_unit_log\t+Lp.Overlap.Manuscript.K_deriv\t+Lp.Overlap.Manuscript.L_absolute\t+Lp.Overlap.Manuscript.L_hasDerivAt_one\t+Lp.Overlap.Manuscript.L_odd_factor\t+Lp.Overlap.Manuscript.L_odd_inverse\t+Lp.Overlap.Manuscript.M_extension\t+Lp.Overlap.Manuscript.N_AC\t+Lp.Overlap.Manuscript.N_absolute\t+Lp.Overlap.Manuscript.N_deriv\t+Lp.Overlap.Manuscript.Q_density\t+Lp.Overlap.Manuscript.Q_density_scaled\t+Lp.Overlap.Manuscript.Q_log_derivative\t+Lp.Overlap.Manuscript.Q_lt_W\t+Lp.Overlap.Manuscript.Q_lt_middle\t+Lp.Overlap.Manuscript.Q_negative_of_T_le\t+Lp.Overlap.Manuscript.Q_parts\t+Lp.Overlap.Manuscript.Q_pos_unit\t+Lp.Overlap.Manuscript.Q_upper\t+Lp.Overlap.Manuscript.U_absolute\t+Lp.Overlap.Manuscript.U_compare\t+Lp.Overlap.Manuscript.U_cont_pos\t+Lp.Overlap.Manuscript.U_deriv\t+Lp.Overlap.Manuscript.U_deriv_ae_Ioc\t+Lp.Overlap.Manuscript.U_expectations_ae\t+Lp.Overlap.Manuscript.U_global\t+Lp.Overlap.Manuscript.U_recovers\t+Lp.Overlap.Manuscript.U_tonelli\t+Lp.Overlap.Manuscript.V_calculus\t+Lp.Overlap.Manuscript.V_compare\t+Lp.Overlap.Manuscript.V_deriv\t+Lp.Overlap.Manuscript.WQ_positive\t+Lp.Overlap.Manuscript.WQ_positive_unit\t+Lp.Overlap.Manuscript.W_deriv\t+Lp.Overlap.Manuscript.W_expansion\t+Lp.Overlap.Manuscript.W_untruncated\t+Lp.Overlap.Manuscript.X_derivative\t+Lp.Overlap.Manuscript.Y_analytic\t+Lp.Overlap.Manuscript.Y_equation\t+Lp.Overlap.Manuscript.Y_lt\t+Lp.Overlap.Manuscript.Y_pos\t+Lp.Overlap.Manuscript.Y_series\t+Lp.Overlap.Manuscript.Y_zero\t+Lp.Overlap.Manuscript.Yflow\t+Lp.Overlap.Manuscript.ac_parts_interval\t+Lp.Overlap.Manuscript.arcThree_second_h\t+Lp.Overlap.Manuscript.assemble\t+Lp.Overlap.Manuscript.beta_comparison\t-Lp.Overlap.Manuscript.boundary_deriv\t+Lp.Overlap.Manuscript.boundary_zero\t+Lp.Overlap.Manuscript.branches_C1\t+Lp.Overlap.Manuscript.branches_absolute\t+Lp.Overlap.Manuscript.contact\t+Lp.Overlap.Manuscript.critical\t+Lp.Overlap.Manuscript.criticalInputs\t+Lp.Overlap.Manuscript.critical_difference\t+Lp.Overlap.Manuscript.crossings\t+Lp.Overlap.Manuscript.curvature_proved\t+Lp.Overlap.Manuscript.delta_between_limits\t+Lp.Overlap.Manuscript.delta_coefficient\t+Lp.Overlap.Manuscript.delta_endpoints\t+Lp.Overlap.Manuscript.delta_even_series\t+Lp.Overlap.Manuscript.delta_limit_exact\t+Lp.Overlap.Manuscript.delta_local_increment\t+Lp.Overlap.Manuscript.delta_strictMono\t+Lp.Overlap.Manuscript.density_moments\t+Lp.Overlap.Manuscript.density_psi\t+Lp.Overlap.Manuscript.dilate_M\t+Lp.Overlap.Manuscript.dilate_N\t+Lp.Overlap.Manuscript.dilate_N_before\t+Lp.Overlap.Manuscript.dot_Y_raw\t+Lp.Overlap.Manuscript.dot_coordinates\t+Lp.Overlap.Manuscript.dot_stretch\t+Lp.Overlap.Manuscript.endpoint_slopes\t+Lp.Overlap.Manuscript.energy_identity\t+Lp.Overlap.Manuscript.energy_scale\t+Lp.Overlap.Manuscript.enhanced_at\t+Lp.Overlap.Manuscript.enhanced_deriv\t+Lp.Overlap.Manuscript.enhanced_log_chain\t+Lp.Overlap.Manuscript.enhanced_log_deriv\t+Lp.Overlap.Manuscript.enhanced_lt\t+Lp.Overlap.Manuscript.forward_inside\t+Lp.Overlap.Manuscript.fourth_moment\t+Lp.Overlap.Manuscript.fullLoss_normalize\t+Lp.Overlap.Manuscript.gamma_evaluation\t+Lp.Overlap.Manuscript.h_gamma\t+Lp.Overlap.Manuscript.h_prime\t+Lp.Overlap.Manuscript.h_second\t+Lp.Overlap.Manuscript.h_second_zero\t+Lp.Overlap.Manuscript.harmonic_mean\t+Lp.Overlap.Manuscript.integralK_smooth\t+Lp.Overlap.Manuscript.k_integrable\t+Lp.Overlap.Manuscript.kernel_convex\t+Lp.Overlap.Manuscript.lambda_density\t+Lp.Overlap.Manuscript.lambda_h\t+Lp.Overlap.Manuscript.leftExtension_one\t+Lp.Overlap.Manuscript.logM\t+Lp.Overlap.Manuscript.log_dilation\t+Lp.Overlap.Manuscript.log_dilation_incr\t+Lp.Overlap.Manuscript.log_dilation_sign\t+Lp.Overlap.Manuscript.log_reciprocal_decr\t+Lp.Overlap.Manuscript.log_reciprocal_sign\t+Lp.Overlap.Manuscript.loss_int_deriv\t+Lp.Overlap.Manuscript.mean_gap\t+Lp.Overlap.Manuscript.minus_series_order\t+Lp.Overlap.Manuscript.moment_strict\t+Lp.Overlap.Manuscript.negAverage_parts\t+Lp.Overlap.Manuscript.negNSlope_integrable\t+Lp.Overlap.Manuscript.negNSlope_scale\t+Lp.Overlap.Manuscript.num_mass\t+Lp.Overlap.Manuscript.num_pos\t+Lp.Overlap.Manuscript.oddL\t+Lp.Overlap.Manuscript.overlap_curvature\t+Lp.Overlap.Manuscript.phi_Y\t+Lp.Overlap.Manuscript.phi_deriv_strict\t+Lp.Overlap.Manuscript.phi_from_delta\t+Lp.Overlap.Manuscript.phi_full_exact\t+Lp.Overlap.Manuscript.phi_mono\t+Lp.Overlap.Manuscript.phi_slope_from_Y\t+Lp.Overlap.Manuscript.phi_sub_anti\t+Lp.Overlap.Manuscript.phi_tangent\t+Lp.Overlap.Manuscript.psi_convex\t+Lp.Overlap.Manuscript.psi_integral\t+Lp.Overlap.Manuscript.ratio\t+Lp.Overlap.Manuscript.ratio_ends\t+Lp.Overlap.Manuscript.ratio_monotone\t+Lp.Overlap.Manuscript.raw_absolute\t+Lp.Overlap.Manuscript.raw_bounds\t+Lp.Overlap.Manuscript.raw_parts\t+Lp.Overlap.Manuscript.reference_moments\t+Lp.Overlap.Manuscript.reference_psi\t+Lp.Overlap.Manuscript.regularSlope_cont\t+Lp.Overlap.Manuscript.right_strict\t+Lp.Overlap.Manuscript.scaleDerivative\t+Lp.Overlap.Manuscript.scaled_L_derivative\t+Lp.Overlap.Manuscript.scaled_bounds\t+Lp.Overlap.Manuscript.second_moment_direct\t+Lp.Overlap.Manuscript.signed_moments\t+Lp.Overlap.Manuscript.signed_psi\t+Lp.Overlap.Manuscript.star_Y\t+Lp.Overlap.Manuscript.stretch_series_order\t+Lp.Overlap.Manuscript.strict_gap\t+Lp.Overlap.Manuscript.trunc_ratio_deriv\t+Lp.Overlap.Manuscript.trunc_ratio_uniform\t+Lp.Overlap.Manuscript.twice_differentiable\t+Lp.Overlap.Manuscript.u_from_absolute\t+Lp.Overlap.Manuscript.unconditionalOverlapData\t+Lp.Overlap.Manuscript.wStar_strict_lower\t+Lp.Overlap.Manuscript.wStar_strict_sharp\t+Lp.Overlap.Manuscript.w_decreasing\t+Lp.Overlap.Manuscript.w_positive\t+Lp.Overlap.Manuscript.weight_decr_strict\t+Lp.Overlap.Manuscript.weighted\t+Lp.Overlap.Manuscript.weighted_cauchy_schwarz\t+Lp.Overlap.Manuscript.wtwo_curvature\t+Lp.Overlap.Manuscript.xi_fifth\t+Lp.Overlap.Manuscript.xi_radial\t+Lp.Overlap.NM_decr\t+Lp.Overlap.NM_identity\t+Lp.Overlap.Phi\t+Lp.Overlap.QIdentities.estimate\t+Lp.Overlap.Q_estimate\t+Lp.Overlap.U\t+Lp.Overlap.U_cont\t+Lp.Overlap.U_pos\t+Lp.Overlap.U_vanish\t+Lp.Overlap.V\t-Lp.Overlap.V_cont\t+Lp.Overlap.V_continuous\t+Lp.Overlap.V_pos\t+Lp.Overlap.V_positive\t+Lp.Overlap.V_weight_integrable\t+Lp.Overlap.W_bounds\t+Lp.Overlap.analytic_inverse_exists\t+Lp.Overlap.analytic_odd_factor\t+Lp.Overlap.average_M\t+Lp.Overlap.average_N\t+Lp.Overlap.avg_deriv\t+Lp.Overlap.avg_parts\t+Lp.Overlap.beta_averages\t+Lp.Overlap.beta_drop_bound\t+Lp.Overlap.beta_first\t+Lp.Overlap.beta_gap\t+Lp.Overlap.beta_mass\t+Lp.Overlap.beta_rec\t+Lp.Overlap.cCoef_id\t+Lp.Overlap.chord_pow\t+Lp.Overlap.coef_range\t+Lp.Overlap.combine_terms\t+Lp.Overlap.common_bounded\t+Lp.Overlap.condition_third\t+Lp.Overlap.delta_deriv\t+Lp.Overlap.delta_one\t+Lp.Overlap.delta_range\t+Lp.Overlap.diff_convex\t+Lp.Overlap.diff_identity\t+Lp.Overlap.diff_slope\t+Lp.Overlap.edge_bound\t+Lp.Overlap.exp_moment\t+Lp.Overlap.first_moment_coeff\t+Lp.Overlap.fold_U\t+Lp.Overlap.fold_V\t+Lp.Overlap.fullLoss\t+Lp.Overlap.gain_lower\t+Lp.Overlap.gap_gt\t+Lp.Overlap.h_bound\t+Lp.Overlap.h_deriv_bound\t+Lp.Overlap.h_pair\t+Lp.Overlap.h_zero\t+Lp.Overlap.j\t+Lp.Overlap.lower\t+Lp.Overlap.middle_facts\t+Lp.Overlap.minus_at_zero\t+Lp.Overlap.minus_ode\t+Lp.Overlap.mixedSlope_anti\t+Lp.Overlap.moment_endpoint\t+Lp.Overlap.moment_trend\t+Lp.Overlap.normalized_avg\t+Lp.Overlap.numerator_eq\t+Lp.Overlap.phi0_lower\t+Lp.Overlap.phi_delta_identity\t+Lp.Overlap.power_drop\t+Lp.Overlap.prefactor\t+Lp.Overlap.prefactor_smooth\t+Lp.Overlap.primitiveQ_deriv\t+Lp.Overlap.qTerm_bound\t+Lp.Overlap.ratio_common\t+Lp.Overlap.ratio_sub\t+Lp.Overlap.raw_to_U\t+Lp.Overlap.raw_to_V\t+Lp.Overlap.residue_integral\t+Lp.Overlap.response_strict\t+Lp.Overlap.scaled_delta\t+Lp.Overlap.slope0_id\t+Lp.Overlap.slope_identity\t+Lp.Overlap.slope_nonpos\t+Lp.Overlap.slope_pos\t+Lp.Overlap.star_mono\t+Lp.Overlap.stretch_deriv\t+Lp.Overlap.stretch_transform\t+Lp.Overlap.tangent_L\t+Lp.Overlap.tangent_parts\t+Lp.Overlap.three_formula\t+Lp.Overlap.three_raw\t+Lp.Overlap.threshold_range\t+Lp.Overlap.truncArg\t+Lp.Overlap.truncRatio\t+Lp.Overlap.trunc_bounds\t+Lp.Overlap.trunc_delta\t+Lp.Overlap.trunc_delta_fraction\t+Lp.Overlap.trunc_phi_comparison\t+Lp.Overlap.upper\t+Lp.Overlap.vTerm_deriv\t+Lp.Overlap.vanish\t+Lp.Overlap.w\t+Lp.Overlap.wStar_formula\t+Lp.PairKernel.Profile.on_segment\t+Lp.PairKernel.Profile.ordered\t+Lp.PairKernel.Profile.strict\t-Lp.PairKernel.Profile.weak\t+Lp.PairKernel.StrictProfile.compare\t+Lp.PairKernel.gain\t+Lp.PairOverlap.endpoint_sums\t+Lp.PairOverlap.energy_edge\t+Lp.PairOverlap.energy_min\t+Lp.PairOverlap.energy_value\t+Lp.PairOverlap.geometric_integrals\t+Lp.PairOverlap.hi_spec\t+Lp.PairOverlap.layer_branches\t+Lp.PairOverlap.layer_coords\t+Lp.PairOverlap.layer_empty\t+Lp.PairOverlap.layer_eq\t+Lp.PairOverlap.layer_identification\t+Lp.PairOverlap.layer_integrals\t+Lp.PairOverlap.layer_out\t+Lp.PairOverlap.layer_scale\t+Lp.PairOverlap.layer_unit\t+Lp.PairOverlap.lo_sign\t+Lp.PairOverlap.pair\t+Lp.PairOverlap.pair_deriv\t+Lp.PairOverlap.pair_deriv_layers\t+Lp.PairOverlap.pair_layers\t+Lp.PairOverlap.pair_spec\t+Lp.Planar.diag_length\t+Lp.Planar.gauge_strict\t+Lp.Planar.length\t+Lp.Planar.planar_iff\t+Lp.Planar.sharp_length\t+Lp.Planar.unit_line_volume\t+Lp.RadialData.positive\t+Lp.SavedComparison.toCrossing\t+Lp.Space.Joint.absorb\t+Lp.Space.Joint.joint_analytic\t+Lp.Space.Joint.origin_profile\t+Lp.Space.Joint.pair_eq_integral\t+Lp.Space.Joint.pair_int\t+Lp.Space.Joint.pair_origin_pos\t+Lp.Space.Joint.pair_ray_analytic\t+Lp.Space.Joint.pair_transform\t+Lp.Space.Joint.strict_from_joint\t+Lp.Space.RadialRemainder\t+Lp.Space.RadialRemainder.rotational\t+Lp.Space.RotationInvariant.spherical\t+Lp.Space.average_list_marginal\t+Lp.Space.balanced_physical\t+Lp.Space.ball_average_tendsto\t+Lp.Space.ball_shrink\t+Lp.Space.ball_weak\t+Lp.Space.block_law\t+Lp.Space.blocks\t+Lp.Space.blocks_permuted\t+Lp.Space.derivative_by_radius\t+Lp.Space.diagonal_test_convex\t+Lp.Space.displaced_partial\t+Lp.Space.displaced_tail\t+Lp.Space.eq_of_densityLaw\t+Lp.Space.erase_spatial_zeros\t+Lp.Space.etaDensity\t+Lp.Space.eta_average\t+Lp.Space.eta_bound\t+Lp.Space.eta_law\t+Lp.Space.eta_valid\t+Lp.Space.exact_diagonal\t+Lp.Space.exact_radial\t+Lp.Space.falling_append\t+Lp.Space.fixed_product\t+Lp.Space.fixed_profile\t+Lp.Space.groupLaw\t+Lp.Space.groupLaw_eq\t+Lp.Space.integral_average\t+Lp.Space.law_beta\t+Lp.Space.listLaw_append\t+Lp.Space.listLaw_perm\t+Lp.Space.marginalConstant\t+Lp.Space.marginal_second\t+Lp.Space.normalized_scale\t+Lp.Space.pair_as_eta\t+Lp.Space.pair_origin_bound\t+Lp.Space.pair_origin_decay\t+Lp.Space.path_density_chain\t+Lp.Space.path_normalized\t+Lp.Space.physical_comparison\t+Lp.Space.physical_width_derivative\t+Lp.Space.physical_width_lower\t+Lp.Space.physical_width_path\t+Lp.Space.physical_width_value\t+Lp.Space.plane_mass\t+Lp.Space.prim_diff\t+Lp.Space.projection_radius\t+Lp.Space.radius_average\t+Lp.Space.radius_beta\t+Lp.Space.radius_derivative\t+Lp.Space.radius_gamma\t+Lp.Space.reflection_conv\t+Lp.Space.root_marginal_from_radial\t+Lp.Space.rotation_transitive\t+Lp.Space.secondMoment_integrable\t+Lp.Space.second_from_radial\t+Lp.Space.smooth_density_profile\t+Lp.Space.smooth_to_uniform\t+Lp.Space.spatial_mass_pos\t+Lp.Space.spatial_probability\t+Lp.Space.spatial_weak\t+Lp.Space.spatial_weak_limit\t+Lp.Space.split_spatial\t+Lp.Space.split_tail\t+Lp.Space.square_test\t+Lp.Space.strict_marginal_of_radial\t+Lp.Space.sumDensity_law\t+Lp.Space.sumDensity_law_any\t+Lp.Space.sumDensity_marginal\t+Lp.Space.sumDensity_origin\t+Lp.Space.sumDensity_valid\t+Lp.Space.superlevel_compare\t+Lp.Space.vector_formula\t+Lp.Split\t+Lp.Triangle\t+Lp.Triangle.of_equal\t+Lp.Triple.block_minimum\t+Lp.Triple.box_curvature\t+Lp.Triple.box_tail\t+Lp.Triple.box_to_slice\t+Lp.Triple.capped_simplex\t+Lp.Triple.capped_slice\t+Lp.Triple.closed_pair\t+Lp.Triple.closed_width_tail\t+Lp.Triple.kd_deriv\t+Lp.Triple.kd_lip\t+Lp.Triple.kd_zero\t+Lp.Triple.pair_boxes\t+Lp.Triple.phase\t+Lp.Triple.phase_minimum\t+Lp.Triple.phase_minimum_exact\t+Lp.Triple.phase_ratio\t+Lp.Triple.phase_ratio_strict\t+Lp.Triple.point_half_integral\t+Lp.Triple.point_pos\t+Lp.Triple.positive_variation\t+Lp.Triple.primitive\t+Lp.Triple.ratioCoeff\t+Lp.Triple.ratio_deriv\t+Lp.Triple.slice_inclusion_exclusion\t+Lp.Triple.sumDensity\t+Lp.Triple.sum_density\t+Lp.Triple.sum_strict\t+Lp.Triple.tested_sum\t+Lp.Triple.three_curvature\t+Lp.Triple.tripleBox_integral\t+Lp.Triple.tripleBox_slope\t+Lp.Triple.triple_formula\t+Lp.Triple.triple_formula_all\t+Lp.Triple.velocity_by_layers\t+Lp.Triple.velocity_strict\t+Lp.Triple.weighted_phi\t+Lp.Triple.weighted_phi_chain\t+Lp.TwoClasses.A\t+Lp.TwoClasses.arc_inc_normalized\t+Lp.TwoClasses.arc_inc_onset\t+Lp.TwoClasses.average_right\t+Lp.TwoClasses.increasing_many\t+Lp.TwoClasses.normal_unit\t+Lp.TwoClasses.positive_many\t+Lp.TwoClasses.speed\t+Lp.TwoClasses.speed_positive\t+Lp.TwoClasses.speed_right\t+Lp.TwoClasses.two_arc\t+Lp.TwoClasses.velocity\t+Lp.TwoClasses.velocity_sum\t+Lp.W\t+Lp.W_two_eq\t+Lp.Width.BoundedShape.boundW\t+Lp.Width.BoundedShape.boundZ\t+Lp.Width.BoundedShape.expMotion_bound\t+Lp.Width.BoundedShape.expWidths_deriv\t+Lp.Width.BoundedShape.sharpW\t+Lp.Width.BoundedShape.sharpZ\t+Lp.Width.BoundedShape.slopeNorm\t+Lp.Width.BoundedShape.varies\t+Lp.Width.BoundedShape.widthPath_deriv\t+Lp.Width.BoundedShape.widthPath_scaled\t+Lp.Width.ConditionalCoordinate.density\t+Lp.Width.ConditionalCoordinate.independent\t+Lp.Width.ConditionalCoordinate.joint\t+Lp.Width.ConditionalCoordinate.mean\t+Lp.Width.H\t+Lp.Width.OrderedKernel.box_derivative_closed\t+Lp.Width.OrderedKernel.box_inside\t+Lp.Width.OrderedKernel.box_outside\t+Lp.Width.OrderedKernel.initial\t+Lp.Width.OrderedKernel.positive_to_width\t+Lp.Width.QOrder\t+Lp.Width.Smooth2.q_box\t+Lp.Width.area_derivative\t+Lp.Width.area_preserving\t+Lp.Width.bar\t+Lp.Width.barExt_anti\t+Lp.Width.barExt_cont\t+Lp.Width.barExt_left\t+Lp.Width.barExt_mass\t+Lp.Width.barExt_separation\t+Lp.Width.bar_anti\t+Lp.Width.bar_left_limit\t+Lp.Width.bar_plateau\t+Lp.Width.bar_right_limit\t+Lp.Width.bar_root\t+Lp.Width.commonWidths\t+Lp.Width.conditionalMean\t+Lp.Width.conditionalMean_nonnegative\t+Lp.Width.conditionalMean_ratio\t+Lp.Width.contribution_bound\t+Lp.Width.coord_expectation\t+Lp.Width.coord_joint\t+Lp.Width.densityMean_ratio\t+Lp.Width.density_coordinate_nonneg\t+Lp.Width.double_integral_barExt\t+Lp.Width.exchange_preserves\t+Lp.Width.exchanged\t+Lp.Width.exchanged_bound\t+Lp.Width.exchanged_eq\t+Lp.Width.extra_widthMean\t+Lp.Width.factorMass\t+Lp.Width.factor_anti\t+Lp.Width.factor_strict\t+Lp.Width.folded_halfline\t+Lp.Width.hasDeriv_box\t+Lp.Width.hasDeriv_originH\t+Lp.Width.initial_order\t+Lp.Width.intervalKernel_eq\t+Lp.Width.interval_sum_kernel\t+Lp.Width.kernel_of_base\t+Lp.Width.law_change\t+Lp.Width.law_moment\t+Lp.Width.law_moments\t+Lp.Width.law_scale\t+Lp.Width.loss_exchange\t+Lp.Width.marginalPsi_value\t+Lp.Width.marginal_eq\t+Lp.Width.mass_pos\t+Lp.Width.motion\t+Lp.Width.numerator_nonnegative\t+Lp.Width.originH\t+Lp.Width.originH_one\t+Lp.Width.originH_pair\t+Lp.Width.originH_perm\t+Lp.Width.originH_rectangle\t+Lp.Width.pair_motion\t+Lp.Width.partW_neg_dominates\t+Lp.Width.plain_integral\t+Lp.Width.psi_compare\t+Lp.Width.psi_zero\t+Lp.Width.q_factor\t+Lp.Width.q_identities\t+Lp.Width.q_translated\t+Lp.Width.radialMarginal_integrable\t+Lp.Width.radial_bounded\t+Lp.Width.radial_largest\t+Lp.Width.radial_order\t+Lp.Width.radial_partial_nonneg\t+Lp.Width.radial_partial_pos\t+Lp.Width.radial_recur\t+Lp.Width.ratio_anti\t+Lp.Width.regular_coordinate\t+Lp.Width.residual_nonnegative\t+Lp.Width.separation_choice\t+Lp.Width.signedWidth_eq\t+Lp.Width.signedWidth_mean_difference\t+Lp.Width.signed_integral\t+Lp.Width.strip_geometry\t+Lp.Width.sum_all_conditionalMeans\t+Lp.Width.sum_conditionalMean_eq\t+Lp.Width.sum_trial_mass\t+Lp.Width.sum_widthMean_le\t+Lp.Width.sum_widthMean_mul_le\t+Lp.Width.tail_ratio\t+Lp.Width.totalWidth_box\t+Lp.Width.totalWidth_pos\t+Lp.Width.translated_eq\t+Lp.Width.trap\t+Lp.Width.trap_log_concave\t+Lp.Width.trap_ratio\t+Lp.Width.trapezoid_fold\t+Lp.Width.trapezoid_weighted\t+Lp.Width.trial_joint\t+Lp.Width.trial_sum\t+Lp.Width.two_width_inequality\t+Lp.Width.two_width_integral\t+Lp.Width.two_widths\t+Lp.Width.two_widths_psi\t+Lp.Width.two_widths_transfer\t+Lp.Width.widthLambda\t+Lp.Width.widthMean\t+Lp.Width.width_density_unit\t+Lp.Width.width_derivatives\t+Lp.Width.width_integral_bound\t+Lp.Width.width_transfer\t+Lp.Width.widthintegral\t+Lp.Width.widthintegral_lower\t+Lp.all_bounded\t+Lp.arc\t+Lp.arcM_inj\t+Lp.arcParameter_cont\t+Lp.arc_bound_exact\t+Lp.arc_by_dimension\t+Lp.arc_height\t+Lp.average_normalized\t+Lp.balance\t+Lp.balance_level\t+Lp.balance_norm\t+Lp.ballP\t+Lp.classification\t+Lp.coordinate_balancing\t+Lp.diag\t+Lp.diagonal_normalized\t+Lp.diagonal_sign\t+Lp.endpoint_only\t+Lp.exists_thresholds\t+Lp.first_lobe_fourier\t+Lp.fourier_tail_limit\t+Lp.level\t+Lp.level_compact\t+Lp.level_lower\t+Lp.levels_from_equal\t+Lp.local_area_iff\t+Lp.local_equal\t+Lp.local_on_arc\t+Lp.log_deriv_proved\t+Lp.manuscript_crossing\t+Lp.maxPair\t+Lp.maxPair_level\t+Lp.maximum_among_local\t+Lp.normalized_diagonal_value\t+Lp.original_with_bounds\t+Lp.padding\t+Lp.pair_explicit\t+Lp.pair_origin_exact\t-Lp.pair_volume\t+Lp.parameter_unique\t+Lp.planar_pair\t+Lp.plane\t+Lp.projection_dominates\t-Lp.projection_equal_iff\t+Lp.rest\t+Lp.sectionVol\t-Lp.shape_global\t+Lp.shape_on_level\t+Lp.shape_on_level_normalized\t-Lp.shape_on_level_proved\t-Lp.signcondition\t+Lp.sphere_global_iff\t+Lp.sphere_local_iff\t+Lp.split_prefix\t+Lp.thresholds_proved\t+Lp.wn\t+Lp.wtwo\t+_private.ArcLaplace.0.Lp.Arc.Fourier.A_estimate\t+_private.ArcLaplace.0.Lp.Arc.Fourier.J_estimate\t+_private.ArcLaplace.0.Lp.Arc.Fourier.coeff_estimate\t+_private.ArcMain.0.Lp.Arc.Fourier.pot_le\t+_private.ArcTail.0.Lp.Arc.Fourier.comparison_error\t+_private.ArcTail.0.Lp.Arc.Fourier.decay_step\t+_private.ArcTail.0.Lp.Arc.Fourier.envelope_pow\t+_private.ArcTail.0.Lp.Arc.Fourier.first_error\t+_private.ArcTail.0.Lp.Arc.Fourier.invWeight_bound\t+_private.ArcTail.0.Lp.Arc.Fourier.second_error\t+_private.ArcTail.0.Lp.Arc.Fourier.two_error\t+_private.ArcTail.0.Lp.Arc.Fourier.two_estimate\t+_private.ArcTail.0.Lp.Arc.Fourier.two_residual\t+_private.ArcTail.0.Lp.Arc.Fourier.two_weight\t+_private.BoundaryLaw.0.Lp.Arc.Fourier.compare_exp\t+_private.BoundaryLaw.0.Lp.Arc.Fourier.cross_log\t+_private.DiagonalExpansion.0.Lp.Appendix.tail_error\t+_private.DiagonalHazard.0.Lp.Arc.Fourier.mix_centered\t+_private.DiagonalHazard.0.Lp.Arc.Fourier.poly_compare\t+_private.DiagonalLayer.0.Lp.Arc.Fourier.cubic_algebra\t+_private.DiagonalLayer.0.Lp.Arc.Fourier.rat_bound\t+_private.DiagonalLayer.0.Lp.Arc.Fourier.rat_estimate\t+_private.DiagonalLayer.0.Lp.Arc.Fourier.rat_speed\t+_private.ExactMeans.0.Lp.Arc.Fourier.Scale.convex_power_neg\t+_private.ExactSign.0.Lp.Arc.least_of_critical\t+_private.ExactSign.0.Lp.Arc.strict_minimum_excludes_max\t+_private.ExponentialLaw.0.Lp.Arc.Fourier.decay_gap\t+_private.ExponentialLaw.0.Lp.Arc.Fourier.exp_aux\t+_private.FirstZero.0.Lp.Arc.Fourier.LobeFamily.FirstContact.nonpositive\t+_private.Introduction.0.Lp.Introduction.zero_excludes_diagonal\t+_private.LobeFoundation.0.Lp.Arc.Fourier.LobeFamily.FirstContact.first_positive\t+_private.LobeFoundation.0.Lp.Arc.Fourier.LobeFamily.FirstContact.h₁_zero\t+_private.ManuscriptEnvelope.0.Lp.Arc.Fourier.chi_envelope\t+_private.MaximalSections.0.Lp.single_crossing\t+_private.MomentWindow.0.Lp.Arc.Fourier.energy_order\t+_private.QOrder.0.Lp.Width.sort_widths\t+_private.QuadraticLobe.0.Lp.Arc.Fourier.Quadratic.sqplus_deriv\t+_private.QuadraticRates.0.Lp.Arc.Fourier.Quadratic.curvature_tangent\t+_private.RadialBeta.0.Lp.Mixing.joint_slice\t+_private.Restore4Log.0.Lp.Arc.Fourier.TailFactor.factorial_sinh\t+_private.Restore4Log.0.Lp.Arc.Fourier.TailFactor.fourth_lt_exp\t+_private.Restore4Mirror.0.Lp.Arc.Fourier.jet_nonnegative\t+_private.Restore4Mirror.0.Lp.Arc.Fourier.mid_taylor\t+_private.Restore4Peak.0.Lp.Arc.Fourier.D_ge_min\t+_private.Restore4Peak.0.Lp.Arc.Fourier.H_strict_anti\t+_private.Restore4Peak.0.Lp.Arc.Fourier.after_min\t+_private.Restore4Peak.0.Lp.Arc.Fourier.cap\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.Scale.Equation.tangent\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.Wronskian_deriv\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.first_eq\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.residual_nonneg\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.second_eq\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.slopeResidual_nonneg\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.slopeW_deriv\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.wronskian_mono\t+_private.Restore5Parts.0.Lp.Overlap.Manuscript.parts_limit\t+_private.S4Products.0.Lp.Arc.Fourier.LobeFamily.H₀_dilate\t+_private.ScaleEdge.0.Lp.Arc.Fourier.Scale.edge_zero\t+_private.TailPair.0.Lp.Arc.Fourier.PairWindow.integral\t+_private.TailPair.0.Lp.Arc.Fourier.PairWindow.lower\t+_private.TailPair.0.Lp.Arc.Fourier.PairWindow.pair\t+_private.TailPair.0.Lp.Arc.Fourier.flux_bound\t+_private.TailPair.0.Lp.Arc.Fourier.pair_exponential\t+_private.TripleConvex.0.Lp.Triple.curvature_DCT\t+_private.TripleConvex.0.Lp.Triple.three_layers\t+_private.TripleConvex.0.Lp.Triple.widths_regular\t+_private.UniformEnvelope.0.Lp.Arc.Fourier.split_integral\t+_private.WidthIntegral.0.Lp.Width.strip_affine\t+_private.ZeroMoments.0.Lp.Diagonal.dg_from_log\nLp.original_main\t-Lp.AnalyticInputs.balancing\t+Lp.AppendZero.diag_padding\t+Lp.AppendZero.normalized\t+Lp.AppendZero.pad_unit\t-Lp.Appendix.Bn_uniform\t-Lp.Appendix.Bn_uniform_eventually\t-Lp.Appendix.lower_error\t+Lp.Arc.Estimates.physical\t-Lp.Arc.Fourier.BE_proposition_nine\t+Lp.Arc.Fourier.C\t+Lp.Arc.Fourier.ClosedLayer.I_deriv\t+Lp.Arc.Fourier.ClosedLayer.M_inner\t+Lp.Arc.Fourier.ClosedLayer.M_right\t+Lp.Arc.Fourier.ClosedLayer.N_bound\t+Lp.Arc.Fourier.ClosedLayer.N_deriv\t+Lp.Arc.Fourier.ClosedLayer.N_differentiation\t+Lp.Arc.Fourier.ClosedLayer.N_layer\t+Lp.Arc.Fourier.ClosedLayer.N_right\t+Lp.Arc.Fourier.ClosedLayer.N_zero\t+Lp.Arc.Fourier.ClosedLayer.chart_deriv\t+Lp.Arc.Fourier.ClosedLayer.chord_deriv\t+Lp.Arc.Fourier.ClosedLayer.chord_deriv_within\t+Lp.Arc.Fourier.ClosedLayer.closed_layer\t+Lp.Arc.Fourier.ClosedLayer.comparison_strict\t+Lp.Arc.Fourier.ClosedLayer.dCone_inner\t+Lp.Arc.Fourier.ClosedLayer.dCone_integrable\t+Lp.Arc.Fourier.ClosedLayer.dCone_outer\t+Lp.Arc.Fourier.ClosedLayer.inner_rescaled\t+Lp.Arc.Fourier.ClosedLayer.interchange_derivative\t+Lp.Arc.Fourier.ClosedLayer.kernelJ_strict\t+Lp.Arc.Fourier.ClosedLayer.layer_deriv\t+Lp.Arc.Fourier.ClosedLayer.minor_before_swap\t+Lp.Arc.Fourier.ClosedLayer.phi_right\t+Lp.Arc.Fourier.ClosedLayer.phi_zero\t+Lp.Arc.Fourier.ClosedLayer.rescale_formula\t+Lp.Arc.Fourier.ClosedLayer.rescaled_strict_anti\t+Lp.Arc.Fourier.ClosedLayer.slopeM_bound\t+Lp.Arc.Fourier.ClosedLayer.supportI_deriv\t+Lp.Arc.Fourier.ClosedLayer.support_closed\t+Lp.Arc.Fourier.ClosedLayer.support_deriv_double\t+Lp.Arc.Fourier.ClosedLayer.support_deriv_right\t+Lp.Arc.Fourier.ClosedLayer.support_deriv_strict\t+Lp.Arc.Fourier.ClosedLayer.support_exact\t+Lp.Arc.Fourier.ClosedLayer.support_le\t+Lp.Arc.Fourier.ClosedLayer.support_rep\t+Lp.Arc.Fourier.ClosedLayer.support_strict\t+Lp.Arc.Fourier.ClosedLayer.ψ_anti\t+Lp.Arc.Fourier.F\t+Lp.Arc.Fourier.H_odd_series\t+Lp.Arc.Fourier.H_through_min\t+Lp.Arc.Fourier.J\t+Lp.Arc.Fourier.LobeFamily.D\t+Lp.Arc.Fourier.LobeFamily.D_alternating\t+Lp.Arc.Fourier.LobeFamily.D_deriv\t+Lp.Arc.Fourier.LobeFamily.D_expectation\t+Lp.Arc.Fourier.LobeFamily.F5\t+Lp.Arc.Fourier.LobeFamily.F5_first\t+Lp.Arc.Fourier.LobeFamily.F5_second\t+Lp.Arc.Fourier.LobeFamily.F5_signs\t+Lp.Arc.Fourier.LobeFamily.FirstContact.F5_log_expectation\t+Lp.Arc.Fourier.LobeFamily.FirstContact.G_dominated\t+Lp.Arc.Fourier.LobeFamily.FirstContact.h_expectation\t+Lp.Arc.Fourier.LobeFamily.FirstContact.h_expectation_ode\t+Lp.Arc.Fourier.LobeFamily.FirstContact.h₂_integral\t+Lp.Arc.Fourier.LobeFamily.FirstContact.h₂_positive\t+Lp.Arc.Fourier.LobeFamily.FirstContact.logG_first\t+Lp.Arc.Fourier.LobeFamily.FirstContact.logG_second\t+Lp.Arc.Fourier.LobeFamily.FirstContact.numerator_int\t+Lp.Arc.Fourier.LobeFamily.FirstContact.on_first_lobe\t+Lp.Arc.Fourier.LobeFamily.FirstContact.positive_integrand\t+Lp.Arc.Fourier.LobeFamily.FirstContact.scale_loss\t+Lp.Arc.Fourier.LobeFamily.FirstContact.scaled_origin\t+Lp.Arc.Fourier.LobeFamily.FirstContact.weightedG_derivatives\t+Lp.Arc.Fourier.LobeFamily.H\t+Lp.Arc.Fourier.LobeFamily.H_deriv\t+Lp.Arc.Fourier.LobeFamily.H₀\t+Lp.Arc.Fourier.LobeFamily.P_product\t+Lp.Arc.Fourier.LobeFamily.Shape.doubled_bound\t+Lp.Arc.Fourier.LobeFamily.arc_fourth\t+Lp.Arc.Fourier.LobeFamily.chi_deriv_D\t+Lp.Arc.Fourier.LobeFamily.chi_from_H\t+Lp.Arc.Fourier.LobeFamily.entireH_diff\t+Lp.Arc.Fourier.LobeFamily.entireH_square\t+Lp.Arc.Fourier.LobeFamily.eta\t+Lp.Arc.Fourier.LobeFamily.eta_bounds\t+Lp.Arc.Fourier.LobeFamily.eta_moments\t+Lp.Arc.Fourier.LobeFamily.family5_ode\t+Lp.Arc.Fourier.LobeFamily.first_minimum\t+Lp.Arc.Fourier.LobeFamily.fourshape\t+Lp.Arc.Fourier.LobeFamily.hazard_origin\t+Lp.Arc.Fourier.LobeFamily.jet_deriv\t+Lp.Arc.Fourier.LobeFamily.jet_iterated\t+Lp.Arc.Fourier.LobeFamily.jet_strict\t+Lp.Arc.Fourier.LobeFamily.jet_top_strict\t+Lp.Arc.Fourier.LobeFamily.law_density\t+Lp.Arc.Fourier.LobeFamily.law_eta\t+Lp.Arc.Fourier.LobeFamily.law_mean\t+Lp.Arc.Fourier.LobeFamily.lobeenvelope\t+Lp.Arc.Fourier.LobeFamily.manuscriptI_eq\t+Lp.Arc.Fourier.LobeFamily.manuscript_hazard\t+Lp.Arc.Fourier.LobeFamily.manuscript_potential\t+Lp.Arc.Fourier.LobeFamily.mean_origin\t+Lp.Arc.Fourier.LobeFamily.next_bound\t+Lp.Arc.Fourier.LobeFamily.origin_moment\t+Lp.Arc.Fourier.LobeFamily.poly_limit\t+Lp.Arc.Fourier.LobeFamily.power_lobe\t+Lp.Arc.Fourier.LobeFamily.probability\t+Lp.Arc.Fourier.LobeFamily.product_majorant\t+Lp.Arc.Fourier.LobeFamily.rate_reciprocal\t+Lp.Arc.Fourier.LobeFamily.shape_statement\t+Lp.Arc.Fourier.LobeFamily.slope_first\t+Lp.Arc.Fourier.LobeFamily.slope_hazard\t+Lp.Arc.Fourier.LobeFamily.slope_zero_exists\t+Lp.Arc.Fourier.LobeFamily.tail_envelope\t+Lp.Arc.Fourier.LobeFamily.weighted5_density\t+Lp.Arc.Fourier.LobeFamily.weighted5_expectation\t+Lp.Arc.Fourier.LobeFamily.weighted5_one\t+Lp.Arc.Fourier.PairWindow\t+Lp.Arc.Fourier.PairWindow.Q_formula\t+Lp.Arc.Fourier.PairWindow.ordered\t+Lp.Arc.Fourier.PairWindow.substitution\t+Lp.Arc.Fourier.PairWindow.t_density\t+Lp.Arc.Fourier.PairWindow.t_law\t+Lp.Arc.Fourier.PairWindow.weight_formula\t-Lp.Arc.Fourier.Quadratic.K_at_zero\t-Lp.Arc.Fourier.Quadratic.K_diff\t-Lp.Arc.Fourier.Quadratic.factor_ratios\t-Lp.Arc.Fourier.Quadratic.four_roots\t+Lp.Arc.Fourier.Root.First.before\t+Lp.Arc.Fourier.Root.First.lower\t+Lp.Arc.Fourier.Root.First.minimum\t+Lp.Arc.Fourier.Root.sinc_critical_value\t+Lp.Arc.Fourier.Scale.Equation.differential\t+Lp.Arc.Fourier.Scale.Equation.parts_identity\t+Lp.Arc.Fourier.Scale.Equation.star_bound\t+Lp.Arc.Fourier.Scale.Equation.star_bound_closed\t+Lp.Arc.Fourier.Scale.Equation.star_cont_sq\t+Lp.Arc.Fourier.Scale.Equation.star_deriv\t+Lp.Arc.Fourier.Scale.Equation.star_deriv_closed\t+Lp.Arc.Fourier.Scale.Equation.star_residual\t+Lp.Arc.Fourier.Scale.Equation.star_second\t+Lp.Arc.Fourier.Scale.Equation.star_second_closed\t+Lp.Arc.Fourier.Scale.Equation.tangent_bound\t+Lp.Arc.Fourier.Scale.Zstar\t+Lp.Arc.Fourier.Scale.boundary_bigO\t+Lp.Arc.Fourier.Scale.mix_square_lower\t+Lp.Arc.Fourier.Scale.omega_log_derivative\t+Lp.Arc.Fourier.Scale.parts\t+Lp.Arc.Fourier.Scale.parts_equal\t+Lp.Arc.Fourier.Scale.scaleGap\t+Lp.Arc.Fourier.Scale.wLaw\t+Lp.Arc.Fourier.Scale.wLaw_eq\t+Lp.Arc.Fourier.Scale.w_first\t+Lp.Arc.Fourier.Scale.w_mean_compare\t+Lp.Arc.Fourier.Scale.w_mono\t+Lp.Arc.Fourier.Scale.w_second\t+Lp.Arc.Fourier.Scale.w_strict\t+Lp.Arc.Fourier.Shape.chord\t+Lp.Arc.Fourier.Sturm.homogeneous3\t+Lp.Arc.Fourier.Sturm.homogeneous5\t+Lp.Arc.Fourier.Sturm.normalized_ratio\t+Lp.Arc.Fourier.Sturm.regular_five\t+Lp.Arc.Fourier.Sturm.regular_three\t+Lp.Arc.Fourier.Sturm.small_g\t+Lp.Arc.Fourier.Sturm.z5_at_origin\t+Lp.Arc.Fourier.Sturm.z5_sinc\t+Lp.Arc.Fourier.TailFactor.E_decreasing\t+Lp.Arc.Fourier.TailFactor.F_continuous\t+Lp.Arc.Fourier.TailFactor.F_formula\t+Lp.Arc.Fourier.TailFactor.F_half\t+Lp.Arc.Fourier.TailFactor.F_strict\t+Lp.Arc.Fourier.TailFactor.F_third\t+Lp.Arc.Fourier.TailFactor.F_zero\t+Lp.Arc.Fourier.TailFactor.T\t+Lp.Arc.Fourier.TailFactor.T_decreasing\t+Lp.Arc.Fourier.TailFactor.T_eight_ninths\t+Lp.Arc.Fourier.TailFactor.T_five_sixths\t+Lp.Arc.Fourier.TailFactor.T_one\t+Lp.Arc.Fourier.TailFactor.T_repr\t+Lp.Arc.Fourier.TailFactor.coth_bound\t+Lp.Arc.Fourier.TailFactor.fourthRoot_convex\t+Lp.Arc.Fourier.TailFactor.fourthRoot_quarter\t+Lp.Arc.Fourier.TailFactor.log_bound_exact\t+Lp.Arc.Fourier.TailFactor.sinh_exp\t+Lp.Arc.Fourier.TailFactor.two_geom\t+Lp.Arc.Fourier.U\t+Lp.Arc.Fourier.U_normalized\t+Lp.Arc.Fourier.Window.first_zero_bounds\t+Lp.Arc.Fourier.Window.gap_bounds\t+Lp.Arc.Fourier.Window.gap_precise\t+Lp.Arc.Fourier.Window.paired_window\t+Lp.Arc.Fourier.Window.r₀_slope\t+Lp.Arc.Fourier.Window.slope_strict_fraction\t+Lp.Arc.Fourier.Window.slope_strict_polynomial\t+Lp.Arc.Fourier.Y\t+Lp.Arc.Fourier.beta_centered\t+Lp.Arc.Fourier.boundary\t+Lp.Arc.Fourier.boundary_of_radius\t+Lp.Arc.Fourier.centerBound_le\t+Lp.Arc.Fourier.chi_beyond\t+Lp.Arc.Fourier.chi_cap\t+Lp.Arc.Fourier.chi_lower\t+Lp.Arc.Fourier.chi_mul_bound\t+Lp.Arc.Fourier.chi_mul_deriv\t+Lp.Arc.Fourier.chi_mul_deriv_le\t+Lp.Arc.Fourier.chi_mul_lipschitz\t+Lp.Arc.Fourier.chi_oscillation\t+Lp.Arc.Fourier.chi_sinc\t+Lp.Arc.Fourier.chordError\t+Lp.Arc.Fourier.chordError_decreasing\t+Lp.Arc.Fourier.comparisonExt_cont\t+Lp.Arc.Fourier.comparisonExt_deriv\t-Lp.Arc.Fourier.comparison_quadratic\t+Lp.Arc.Fourier.complexChi_analytic\t+Lp.Arc.Fourier.curvature_deriv\t+Lp.Arc.Fourier.curvature_deriv_closed\t+Lp.Arc.Fourier.curvature_deriv_full\t+Lp.Arc.Fourier.curvature_identity\t+Lp.Arc.Fourier.curvature_identity_closed\t+Lp.Arc.Fourier.curvature_range_exact\t+Lp.Arc.Fourier.curve_strict\t+Lp.Arc.Fourier.decay\t+Lp.Arc.Fourier.density_crossing\t+Lp.Arc.Fourier.density_tail_order\t+Lp.Arc.Fourier.direction3_uniform\t+Lp.Arc.Fourier.direction_avg\t+Lp.Arc.Fourier.ell\t+Lp.Arc.Fourier.ell_last_strict\t+Lp.Arc.Fourier.endpoint_bound\t+Lp.Arc.Fourier.endpoint_nonneg\t+Lp.Arc.Fourier.energy\t+Lp.Arc.Fourier.energy_left\t+Lp.Arc.Fourier.energy_left_strict\t+Lp.Arc.Fourier.envelope_low\t+Lp.Arc.Fourier.envelope_of_boundary\t-Lp.Arc.Fourier.even_remainder\t+Lp.Arc.Fourier.exact_shape\t+Lp.Arc.Fourier.expectation\t+Lp.Arc.Fourier.expectation_one\t+Lp.Arc.Fourier.expo_holder\t+Lp.Arc.Fourier.exponential_moment\t+Lp.Arc.Fourier.first_lobe_decay\t+Lp.Arc.Fourier.first_piece_bound\t+Lp.Arc.Fourier.first_radius_bound\t+Lp.Arc.Fourier.first_radius_epsilon\t+Lp.Arc.Fourier.first_radius_gt_one\t+Lp.Arc.Fourier.first_radius_pi\t+Lp.Arc.Fourier.first_ratio\t+Lp.Arc.Fourier.first_zero\t+Lp.Arc.Fourier.forty_nine_fortieths\t+Lp.Arc.Fourier.fourzeros\t+Lp.Arc.Fourier.full_chord\t-Lp.Arc.Fourier.gamma_moments\t+Lp.Arc.Fourier.hazard_deriv\t+Lp.Arc.Fourier.hazard_first_contact\t+Lp.Arc.Fourier.height_bound\t+Lp.Arc.Fourier.high_error\t+Lp.Arc.Fourier.iconvex\t+Lp.Arc.Fourier.iconvex_interval\t+Lp.Arc.Fourier.interpolate\t+Lp.Arc.Fourier.interpolate_area\t+Lp.Arc.Fourier.interpolate_given\t+Lp.Arc.Fourier.interpolate_section\t+Lp.Arc.Fourier.invLobe_deriv\t+Lp.Arc.Fourier.invWeight\t+Lp.Arc.Fourier.inversion\t+Lp.Arc.Fourier.k_range\t+Lp.Arc.Fourier.lam\t+Lp.Arc.Fourier.lam_strict\t+Lp.Arc.Fourier.laplace\t+Lp.Arc.Fourier.logPhi_bound\t+Lp.Arc.Fourier.logPhi_deriv\t+Lp.Arc.Fourier.logPhi_square\t+Lp.Arc.Fourier.log_tilt_concave\t+Lp.Arc.Fourier.main_error\t+Lp.Arc.Fourier.main_identity\t-Lp.Arc.Fourier.main_quadratic\t+Lp.Arc.Fourier.major_left\t+Lp.Arc.Fourier.major_right\t+Lp.Arc.Fourier.manuscriptPsi_anti\t+Lp.Arc.Fourier.manuscript_chord\t+Lp.Arc.Fourier.manuscript_estimates\t+Lp.Arc.Fourier.manuscript_mgf\t+Lp.Arc.Fourier.mgfBound\t+Lp.Arc.Fourier.mgf_of_window\t+Lp.Arc.Fourier.mix_fourth\t+Lp.Arc.Fourier.mix_order\t+Lp.Arc.Fourier.mix_ratio\t+Lp.Arc.Fourier.mixed_chi\t+Lp.Arc.Fourier.omegaS\t-Lp.Arc.Fourier.one_uncancelled\t+Lp.Arc.Fourier.paired_cosh_average\t+Lp.Arc.Fourier.paired_sinh_bound\t+Lp.Arc.Fourier.pairing_conditions\t+Lp.Arc.Fourier.pointwise_major\t+Lp.Arc.Fourier.potential_repr\t-Lp.Arc.Fourier.power_to_three\t+Lp.Arc.Fourier.precise_pair\t+Lp.Arc.Fourier.profileSlope_pos\t+Lp.Arc.Fourier.profile_decreases_to_D\t+Lp.Arc.Fourier.profile_reflect\t+Lp.Arc.Fourier.radial_beta_sinc\t+Lp.Arc.Fourier.radial_characteristic\t+Lp.Arc.Fourier.radius_width\t+Lp.Arc.Fourier.ratio\t+Lp.Arc.Fourier.reverse_chebyshev_integral\t+Lp.Arc.Fourier.right_expectation\t-Lp.Arc.Fourier.scaledInv_lt\t+Lp.Arc.Fourier.second_ratio\t+Lp.Arc.Fourier.section_interior\t+Lp.Arc.Fourier.sinc₀_lower\t+Lp.Arc.Fourier.slopeRate_strict_first\t+Lp.Arc.Fourier.slope_first_bound\t+Lp.Arc.Fourier.slope_positive_inverse\t+Lp.Arc.Fourier.slope_root_bound\t+Lp.Arc.Fourier.speed_deriv\t+Lp.Arc.Fourier.split\t+Lp.Arc.Fourier.standard_zero_C\t+Lp.Arc.Fourier.standard_zero_bound\t+Lp.Arc.Fourier.standardized_radius\t+Lp.Arc.Fourier.tailData\t+Lp.Arc.Fourier.tailFreq\t+Lp.Arc.Fourier.tailGap\t+Lp.Arc.Fourier.tailQ\t+Lp.Arc.Fourier.tailWeight\t+Lp.Arc.Fourier.tail_after_first_piece\t+Lp.Arc.Fourier.tail_ratio_integral\t+Lp.Arc.Fourier.tail_small\t+Lp.Arc.Fourier.tailsmall\t+Lp.Arc.Fourier.tailuniform\t+Lp.Arc.Fourier.theta_moment\t+Lp.Arc.Fourier.tilt_nonneg\t-Lp.Arc.Fourier.uniform_of_tail\t+Lp.Arc.Fourier.weight_inv\t+Lp.Arc.Fourier.weight_inv_quotient\t+Lp.Arc.Fourier.weight_normalized\t+Lp.Arc.Fourier.weight_unique\t+Lp.Arc.Fourier.widthD_deriv\t+Lp.Arc.OverlapData.critical\t+Lp.Arc.OverlapData.ratio\t+Lp.Arc.arc_coordinates\t+Lp.Arc.arc_split\t-Lp.Arc.area_minimum\t+Lp.Arc.budget\t+Lp.Arc.coord\t+Lp.Arc.coord_strictAnti\t+Lp.Arc.criticalMinimum\t+Lp.Arc.critical_from_sign\t-Lp.Arc.critical_iff_sqrt\t+Lp.Arc.critical_of_positive_interval\t+Lp.Arc.critical_with_open_interval\t+Lp.Arc.density\t+Lp.Arc.diagonal_stationary\t+Lp.Arc.differentiate_weighted\t+Lp.Arc.dim_three_strict\t+Lp.Arc.endpoint_after_minima\t+Lp.Arc.fourth\t+Lp.Arc.fourth_convex\t+Lp.Arc.fourth_interpolates\t+Lp.Arc.fourth_open\t+Lp.Arc.fourth_sign\t+Lp.Arc.fourth_strictAnti\t+Lp.Arc.high_dim\t+Lp.Arc.left_interval\t+Lp.Arc.moment\t-Lp.Arc.no_max\t+Lp.Arc.no_min\t+Lp.Arc.onset_lt_half\t-Lp.Arc.original_positive\t+Lp.Arc.positive_interval\t+Lp.Arc.positive_interval_exact\t+Lp.Arc.positive_nonempty_bounded\t+Lp.Arc.positive_ordConnected\t+Lp.Arc.positive_witness\t+Lp.Arc.right_interval\t-Lp.Arc.secant_factor\t+Lp.Arc.squares_diff\t+Lp.Arc.stationary\t+Lp.Arc.strict_minimum_of_second\t+Lp.Arc.tail_chord\t+Lp.Arc.tail_chord_iff\t-Lp.Arc.three_critical\t-Lp.Arc.three_excludes_endpoint_max\t+Lp.Arc.three_interior_original\t+Lp.Arc.three_signcondition\t+Lp.Arc.two_chords\t+Lp.Arc.uniform_z_derivative\t+Lp.Arc.weight\t+Lp.Arc.weight_spec\t+Lp.Arc.weighted\t+Lp.Arc.zero_moment\t-Lp.Bounds.B_strict\t-Lp.Bounds.at_most_one\t-Lp.Bounds.compare_threshold\t+Lp.Bounds.cutoff_by_series\t+Lp.Bounds.derivative_margin\t+Lp.Bounds.euler_bound_exact\t+Lp.Bounds.euler_term_lambda\t+Lp.Bounds.improve_origin_interval\t+Lp.Bounds.lambdaTerm_strict\t+Lp.Bounds.lambda_by_series\t+Lp.Bounds.lambda_margin\t+Lp.Bounds.log_rate_cutoff\t+Lp.Bounds.log_two_lower\t+Lp.Bounds.log_two_odd\t-Lp.Bounds.low_intervals\t+Lp.Bounds.neg_log_bound\t+Lp.Bounds.pair_deriv_negative\t+Lp.Bounds.series_constants\t+Lp.Bounds.series_sum\t+Lp.Bounds.strictAnti_log_rate\t+Lp.Bounds.telescope_tail\t+Lp.C_origin\t-Lp.Cited.BallCubeMaximal\t-Lp.Cited.BrazitikosEskenazisConcavity\t-Lp.Cited.CaetanoBarthe\t-Lp.Cited.CoordinateSectionsMaximal\t-Lp.Cited.Fractional.H\t-Lp.Cited.Fractional.H.eq_1\t-Lp.Cited.Fractional.H_deriv\t-Lp.Cited.Fractional.P\t-Lp.Cited.Fractional.P.eq_1\t-Lp.Cited.Fractional.P.eq_2\t-Lp.Cited.Fractional.P.match_1\t-Lp.Cited.Fractional.P_bound\t-Lp.Cited.Fractional.P_deriv\t-Lp.Cited.Fractional.P_limit\t-Lp.Cited.Fractional.P_mix\t-Lp.Cited.Fractional.P_zero\t-Lp.Cited.Fractional.h\t-Lp.Cited.Fractional.h_lim\t-Lp.Cited.Fractional.h_pos\t-Lp.Cited.Fractional.kernel\t-Lp.Cited.Fractional.offset\t-Lp.Cited.Fractional.outer_mix\t-Lp.Cited.Fractional.quotient\t-Lp.Cited.MeyerPajor\t-Lp.Cited.MeyerPajor._proof_1\t-Lp.Cited.Mix.below.casesOn\t-Lp.Cited.Mix.brecOn\t-Lp.Cited.Mix.casesOn\t-Lp.Cited.Mix.const\t-Lp.Cited.Mix.exp_of\t-Lp.Cited.Mix.mul\t-Lp.Cited.Mix.mul_base\t-Lp.Cited.Mix.pow\t-Lp.Cited.Mix.recOn\t-Lp.Cited.Mix.regular\t-Lp.Cited.MomentBlocks.approx\t-Lp.Cited.MomentBlocks.approx.eq_1\t-Lp.Cited.MomentBlocks.approx_convex\t-Lp.Cited.MomentBlocks.approx_eq\t-Lp.Cited.MomentBlocks.approx_limit\t-Lp.Cited.MomentBlocks.block\t-Lp.Cited.MomentBlocks.block.eq_1\t-Lp.Cited.MomentBlocks.block_convex\t-Lp.Cited.MomentBlocks.block_deriv\t-Lp.Cited.MomentBlocks.block_second\t-Lp.Cited.MomentBlocks.curvature\t-Lp.Cited.MomentBlocks.curvature.eq_1\t-Lp.Cited.MomentBlocks.grouped\t-Lp.Cited.MomentBlocks.grouped.eq_1\t-Lp.Cited.MomentBlocks.grouped_convex\t-Lp.Cited.MomentBlocks.grouped_step\t-Lp.Cited.MomentBlocks.index\t-Lp.Cited.MomentBlocks.ratio_convex\t-Lp.Cited.MomentBlocks.ratio_pos\t-Lp.Cited.MomentBlocks.segment\t-Lp.Cited.MomentBlocks.segment.eq_1\t-Lp.Cited.MomentBlocks.segment_step\t-Lp.Cited.MomentBlocks.slope\t-Lp.Cited.MomentBlocks.tangent\t-Lp.Cited.MomentBlocks.term\t-Lp.Cited.MomentBlocks.term.eq_1\t-Lp.Cited.MomentBlocks.term_eq\t-Lp.Cited.MomentBlocks.term_limit\t-Lp.Cited.Slab.Bound\t-Lp.Cited.Slab.Good\t-Lp.Cited.Slab.Good.eq_1\t-Lp.Cited.Slab.adjust\t-Lp.Cited.Slab.gaussian_mass\t-Lp.Cited.Slab.gi\t-Lp.Cited.Slab.good_limit\t-Lp.Cited.Slab.integrable\t-Lp.Cited.Slab.mass\t-Lp.Cited.Slab.mass.eq_1\t-Lp.Cited.Slab.mass_lim\t-Lp.Cited.Slab.products\t-Lp.Cited.Slab.section_limit\t-Lp.Cited.Slab.slabKernel\t-Lp.Cited.Slab.slabKernel.eq_1\t-Lp.Cited.Slab.slabScaled\t-Lp.Cited.Slab.slabScaled.eq_1\t-Lp.Cited.Slab.slab_at_zero\t-Lp.Cited.Slab.slab_bound\t-Lp.Cited.Slab.slab_change\t-Lp.Cited.Slab.slab_cont\t-Lp.Cited.Slab.slab_fixed\t-Lp.Cited.Slab.slab_kernel_int\t-Lp.Cited.Slab.slab_norm_le\t-Lp.Cited.Slab.slab_radial\t-Lp.Cited.Slab.weight\t-Lp.Cited.Slab.weight.eq_1\t-Lp.Cited.Slab.weight_bound\t-Lp.Cited.ball_cube_maximal\t-Lp.Cited.brazitikos_eskenazis_concavity\t-Lp.Cited.caetano_barthe\t-Lp.Cited.coordinate_comparison\t-Lp.Cited.coordinate_maximal\t-Lp.Cited.coordinate_plane_iff\t-Lp.Cited.coordinate_slab\t-Lp.Cited.cube\t-Lp.Cited.cubeSectionVol\t-Lp.Cited.cubeSectionVol._proof_1\t-Lp.Cited.cubeSectionVol._proof_2\t-Lp.Cited.euclidean_section_volume_eq\t-Lp.Cited.euclidean_sections_congruent\t-Lp.Cited.gauss_compare\t-Lp.Cited.mem_slice_two\t-Lp.Cited.meyer_pajor\t-Lp.Cited.theta_decreasing\t+Lp.CrossingHyp.lt_one\t+Lp.Curv.wt_int\t+Lp.Density.W_convolution_deriv\t+Lp.Density.W_normalized_deriv\t-Lp.Density.W_sum_deriv\t-Lp.Density.Z.eq_1\t+Lp.Density.Z_section\t+Lp.Density.Z_volume\t+Lp.Density.convD\t+Lp.Density.convD_shift\t+Lp.Density.diag_prefix_plane\t-Lp.Density.dotG_test\t+Lp.Density.profile_hasDerivAt\t+Lp.Density.profile_succ\t+Lp.Density.profile_zero\t+Lp.Density.test_positive\t+Lp.Diagonal.MomentData.positive\t+Lp.Diagonal.convex_sign\t+Lp.Diagonal.dg_formula\t+Lp.Diagonal.dg_zero_moment\t+Lp.Diagonal.local_gaussian\t+Lp.Diagonal.log_density_identity\t+Lp.Eligible.split\t+Lp.FourierTail.W_convolution\t+Lp.FourierTail.chi_L1\t+Lp.FourierTail.chi_expectation\t+Lp.FourierTail.chi_second_bound\t+Lp.FourierTail.chi_second_formula\t+Lp.FourierTail.convolution_inversion\t+Lp.FourierTail.density_scaled\t+Lp.FourierTail.dg2\t+Lp.FourierTail.diagonal_inversion\t+Lp.FourierTail.diagonal_marginal\t+Lp.FourierTail.int_g2\t+Lp.FourierTail.inversion_unit\t+Lp.FourierTail.marginal_scaled\t+Lp.FourierTail.normalized_by_density\t+Lp.FourierTail.origin_density\t+Lp.FourierTail.real_inversion_all\t+Lp.FourierTail.second_derivative_integrable\t+Lp.FourierTail.standard_density\t+Lp.FourierTail.standard_law\t+Lp.FourierTail.standard_moment\t+Lp.FourierTail.standard_scale\t+Lp.FourierTail.variance_formula\t+Lp.Introduction.A_C1_squared\t-Lp.Introduction.arc_bound_area\t+Lp.Introduction.arc_bound_from\t-Lp.Introduction.arc_local_area\t-Lp.Introduction.comparison_except_one\t-Lp.Introduction.comparison_except_one_of\t-Lp.Introduction.consequences_of\t-Lp.Introduction.diagonal_asymptotic\t-Lp.Introduction.diagonal_limit\t-Lp.Introduction.diagonal_threshold\t-Lp.Introduction.dimension_free\t-Lp.Introduction.dimension_free_le\t-Lp.Introduction.eventual_strict_improvement\t-Lp.Introduction.eventual_unique\t-Lp.Introduction.finite_attained_limit\t-Lp.Introduction.finite_maximum\t-Lp.Introduction.konig\t-Lp.Introduction.maximalVolume\t-Lp.Introduction.normalized_pair_value\t-Lp.Introduction.padding_exists\t-Lp.Introduction.planar_formula\t-Lp.Introduction.sharp\t-Lp.Introduction.universal_pair_threshold\t+Lp.Layers.LocalArea.A_joint\t+Lp.Layers.LocalArea.DF_bound\t+Lp.Layers.LocalArea.J_C1\t+Lp.Layers.LocalArea.J_deriv\t+Lp.Layers.LocalArea.J_joint\t+Lp.Layers.LocalArea.gaussian_control\t+Lp.Layers.LocalArea.has_pivot\t+Lp.Layers.LocalArea.section_C1\t+Lp.Layers.LocalArea.sphere_continuous\t+Lp.Layers.LocalArea.weighted_int\t+Lp.Layers.axis_density\t+Lp.Layers.axis_volume\t+Lp.Layers.c\t+Lp.Layers.chart_integral\t+Lp.Layers.density_identity\t+Lp.Layers.density_scale\t+Lp.Layers.event_density\t+Lp.Layers.f\t+Lp.Layers.f_deriv\t+Lp.Layers.offset_remainder\t+Lp.Layers.pair_kernel\t+Lp.Layers.prelim_density\t+Lp.Layers.remainder_cons_density\t+Lp.Layers.section_density\t+Lp.Layers.triple_kernel\t-Lp.Low.AllDim.D_normalized\t-Lp.Low.AllDim.F_binomial\t-Lp.Low.AllDim.F_step\t-Lp.Low.AllDim.L_integral\t-Lp.Low.AllDim.L_jensen\t-Lp.Low.AllDim.L_one_exact\t-Lp.Low.AllDim.L_ratio\t-Lp.Low.AllDim.U\t-Lp.Low.AllDim.binomial_expectation\t-Lp.Low.AllDim.box_ray_expansion\t-Lp.Low.AllDim.collapse\t-Lp.Low.AllDim.finite_jensen\t-Lp.Low.AllDim.finite_simplex\t-Lp.Low.AllDim.jensen_shifted\t-Lp.Low.AllDim.joint_integrable\t-Lp.Low.AllDim.joint_slice\t-Lp.Low.AllDim.nested_simplex\t-Lp.Low.AllDim.normalized_cut\t-Lp.Low.AllDim.normalized_ratio\t-Lp.Low.AllDim.original_ratio\t-Lp.Low.AllDim.pref_product\t-Lp.Low.AllDim.radius_ratio\t-Lp.Low.AllDim.ratio_det\t-Lp.Low.AllDim.ratio_differential\t-Lp.Low.AllDim.ratio_image\t-Lp.Low.AllDim.ratio_injective\t-Lp.Low.AllDim.ratio_substitution\t-Lp.Low.AllDim.ratios_after_time\t-Lp.Low.AllDim.raw_formula\t-Lp.Low.AllDim.ray_box\t-Lp.Low.AllDim.ray_convolution\t-Lp.Low.AllDim.sample_density\t-Lp.Low.AllDim.sample_formula\t-Lp.Low.AllDim.sample_integral\t-Lp.Low.AllDim.scaledSum\t-Lp.Low.AllDim.time_moment\t-Lp.Low.AllDim.translated_closed\t-Lp.Low.D_raw\t-Lp.Low.F_left4\t-Lp.Low.F_left5\t-Lp.Low.F_right5\t-Lp.Low.L\t-Lp.Low.L4_dirichlet\t-Lp.Low.L5_dirichlet\t-Lp.Low.L_expectation\t-Lp.Low.L_nonneg\t-Lp.Low.L_order\t-Lp.Low.R_centered\t-Lp.Low.R_moment\t-Lp.Low.R_poly\t-Lp.Low.Sample.Y_centered\t-Lp.Low.Sample.coordinate_moment\t-Lp.Low.Sample.sample_mean\t-Lp.Low.U_step\t-Lp.Low.box_mixture\t-Lp.Low.correction_interval\t-Lp.Low.corrections_lower\t-Lp.Low.corrections_upper\t-Lp.Low.d_moment\t-Lp.Low.exp_power_map\t-Lp.Low.exponential\t-Lp.Low.m\t-Lp.Low.moment\t-Lp.Low.negative_cut_int\t-Lp.Low.pair_jensen\t-Lp.Low.product_simplex\t-Lp.Low.radii\t-Lp.Low.radius_probability\t-Lp.Low.ratio_deriv\t-Lp.Low.ratio_jacobian\t-Lp.Low.ratio_sub\t-Lp.Low.scaled_density\t-Lp.Low.simplex_dirichlet\t-Lp.Low.tetra_bound\t-Lp.Low.tetra_factorial\t-Lp.Low.tetra_factorial_lt\t-Lp.Low.tetra_moment\t+Lp.Maximizes\t+Lp.Mixing.abs_power_gamma_pos\t+Lp.Mixing.betaAvg_one\t+Lp.Mixing.betaWeight\t+Lp.Mixing.beta_gamma\t+Lp.Mixing.beta_gamma_avg\t+Lp.Mixing.density_moment\t+Lp.Mixing.gammaWeight\t+Lp.Mixing.joint_beta_gamma\t+Lp.Mixing.joint_beta_gamma_integrable\t+Lp.Mixing.radial_beta\t+Lp.Mixing.raw_moment\t+Lp.Moments.C_eq\t+Lp.Moments.C_strict\t+Lp.Moments.Euler.first_product\t+Lp.Moments.Euler.gamma_limit_open\t+Lp.Moments.Euler.log_derivative\t+Lp.Moments.Euler.ratio_strict\t+Lp.Moments.Euler.second_product\t+Lp.Moments.Euler.second_strict\t+Lp.Moments.Euler.series_closed\t+Lp.Moments.Euler.uniform_open\t+Lp.Moments.endpoints\t+Lp.Moments.log_rate_strict\t+Lp.Moments.log_strict\t-Lp.Numerical.D_step\t-Lp.Numerical.H_slope\t-Lp.Numerical.R_logGamma_second\t-Lp.Numerical.R_second_step\t-Lp.Numerical.T\t-Lp.Numerical.T_U\t+Lp.Numerical.artanh_log\t+Lp.Numerical.artanh_one_third\t-Lp.Numerical.cor_bounds\t-Lp.Numerical.delta_bounds_convex\t-Lp.Numerical.delta_nonneg\t-Lp.Numerical.delta_pos_of_convex\t-Lp.Numerical.delta_square\t-Lp.Numerical.delta_upper\t-Lp.Numerical.euler_psi\t-Lp.Numerical.euler_second\t-Lp.Numerical.gapD_pair\t-Lp.Numerical.locate_dimension\t-Lp.Numerical.locate_dimension_four\t-Lp.Numerical.lowdiag\t-Lp.Numerical.numerical_log_range\t-Lp.Numerical.second_telescope\t-Lp.Numerical.sharpComparison_of\t-Lp.Numerical.telescopeU\t+Lp.Orbit\t+Lp.Orbit.volume_eq\t+Lp.Overlap.Dplus_identity\t+Lp.Overlap.J\t+Lp.Overlap.K_pos\t+Lp.Overlap.LStar\t+Lp.Overlap.L_decr\t+Lp.Overlap.L_strict_left\t-Lp.Overlap.LocalPhi.coord_inverse\t+Lp.Overlap.LocalPhi.factor_origin\t+Lp.Overlap.M\t+Lp.Overlap.M_strict\t+Lp.Overlap.M_unit_deriv\t+Lp.Overlap.M_unit_identity\t+Lp.Overlap.M_unit_log\t+Lp.Overlap.Manuscript.K_deriv\t+Lp.Overlap.Manuscript.L_absolute\t+Lp.Overlap.Manuscript.L_hasDerivAt_one\t+Lp.Overlap.Manuscript.L_odd_factor\t+Lp.Overlap.Manuscript.L_odd_inverse\t+Lp.Overlap.Manuscript.M_extension\t+Lp.Overlap.Manuscript.N_AC\t+Lp.Overlap.Manuscript.N_absolute\t+Lp.Overlap.Manuscript.N_deriv\t+Lp.Overlap.Manuscript.Q_density\t+Lp.Overlap.Manuscript.Q_density_scaled\t+Lp.Overlap.Manuscript.Q_log_derivative\t+Lp.Overlap.Manuscript.Q_lt_W\t+Lp.Overlap.Manuscript.Q_lt_middle\t+Lp.Overlap.Manuscript.Q_negative_of_T_le\t+Lp.Overlap.Manuscript.Q_parts\t+Lp.Overlap.Manuscript.Q_pos_unit\t+Lp.Overlap.Manuscript.Q_upper\t+Lp.Overlap.Manuscript.U_absolute\t+Lp.Overlap.Manuscript.U_compare\t+Lp.Overlap.Manuscript.U_cont_pos\t+Lp.Overlap.Manuscript.U_deriv\t+Lp.Overlap.Manuscript.U_deriv_ae_Ioc\t+Lp.Overlap.Manuscript.U_expectations_ae\t+Lp.Overlap.Manuscript.U_global\t+Lp.Overlap.Manuscript.U_recovers\t+Lp.Overlap.Manuscript.U_tonelli\t+Lp.Overlap.Manuscript.V_calculus\t+Lp.Overlap.Manuscript.V_compare\t+Lp.Overlap.Manuscript.V_deriv\t+Lp.Overlap.Manuscript.WQ_positive\t+Lp.Overlap.Manuscript.WQ_positive_unit\t+Lp.Overlap.Manuscript.W_deriv\t+Lp.Overlap.Manuscript.W_expansion\t+Lp.Overlap.Manuscript.W_untruncated\t+Lp.Overlap.Manuscript.X_derivative\t+Lp.Overlap.Manuscript.Y_analytic\t+Lp.Overlap.Manuscript.Y_equation\t+Lp.Overlap.Manuscript.Y_lt\t+Lp.Overlap.Manuscript.Y_pos\t+Lp.Overlap.Manuscript.Y_series\t+Lp.Overlap.Manuscript.Y_zero\t+Lp.Overlap.Manuscript.Yflow\t+Lp.Overlap.Manuscript.ac_parts_interval\t+Lp.Overlap.Manuscript.arcThree_second_h\t+Lp.Overlap.Manuscript.assemble\t+Lp.Overlap.Manuscript.beta_comparison\t-Lp.Overlap.Manuscript.boundary_deriv\t+Lp.Overlap.Manuscript.boundary_zero\t+Lp.Overlap.Manuscript.branches_C1\t+Lp.Overlap.Manuscript.branches_absolute\t+Lp.Overlap.Manuscript.contact\t+Lp.Overlap.Manuscript.critical\t+Lp.Overlap.Manuscript.criticalInputs\t+Lp.Overlap.Manuscript.critical_difference\t+Lp.Overlap.Manuscript.crossings\t+Lp.Overlap.Manuscript.curvature_proved\t+Lp.Overlap.Manuscript.delta_between_limits\t+Lp.Overlap.Manuscript.delta_coefficient\t+Lp.Overlap.Manuscript.delta_endpoints\t+Lp.Overlap.Manuscript.delta_even_series\t+Lp.Overlap.Manuscript.delta_limit_exact\t+Lp.Overlap.Manuscript.delta_local_increment\t+Lp.Overlap.Manuscript.delta_strictMono\t+Lp.Overlap.Manuscript.density_moments\t+Lp.Overlap.Manuscript.density_psi\t+Lp.Overlap.Manuscript.dilate_M\t+Lp.Overlap.Manuscript.dilate_N\t+Lp.Overlap.Manuscript.dilate_N_before\t+Lp.Overlap.Manuscript.dot_Y_raw\t+Lp.Overlap.Manuscript.dot_coordinates\t+Lp.Overlap.Manuscript.dot_stretch\t+Lp.Overlap.Manuscript.endpoint_slopes\t+Lp.Overlap.Manuscript.energy_identity\t+Lp.Overlap.Manuscript.energy_scale\t+Lp.Overlap.Manuscript.enhanced_at\t+Lp.Overlap.Manuscript.enhanced_deriv\t+Lp.Overlap.Manuscript.enhanced_log_chain\t+Lp.Overlap.Manuscript.enhanced_log_deriv\t+Lp.Overlap.Manuscript.enhanced_lt\t+Lp.Overlap.Manuscript.forward_inside\t+Lp.Overlap.Manuscript.fourth_moment\t+Lp.Overlap.Manuscript.fullLoss_normalize\t+Lp.Overlap.Manuscript.gamma_evaluation\t+Lp.Overlap.Manuscript.h_gamma\t+Lp.Overlap.Manuscript.h_prime\t+Lp.Overlap.Manuscript.h_second\t+Lp.Overlap.Manuscript.h_second_zero\t+Lp.Overlap.Manuscript.harmonic_mean\t+Lp.Overlap.Manuscript.integralK_smooth\t+Lp.Overlap.Manuscript.k_integrable\t+Lp.Overlap.Manuscript.kernel_convex\t+Lp.Overlap.Manuscript.lambda_density\t+Lp.Overlap.Manuscript.lambda_h\t+Lp.Overlap.Manuscript.leftExtension_one\t+Lp.Overlap.Manuscript.logM\t+Lp.Overlap.Manuscript.log_dilation\t+Lp.Overlap.Manuscript.log_dilation_incr\t+Lp.Overlap.Manuscript.log_dilation_sign\t+Lp.Overlap.Manuscript.log_reciprocal_decr\t+Lp.Overlap.Manuscript.log_reciprocal_sign\t+Lp.Overlap.Manuscript.loss_int_deriv\t+Lp.Overlap.Manuscript.mean_gap\t+Lp.Overlap.Manuscript.minus_series_order\t+Lp.Overlap.Manuscript.moment_strict\t+Lp.Overlap.Manuscript.negAverage_parts\t+Lp.Overlap.Manuscript.negNSlope_integrable\t+Lp.Overlap.Manuscript.negNSlope_scale\t+Lp.Overlap.Manuscript.num_mass\t+Lp.Overlap.Manuscript.num_pos\t+Lp.Overlap.Manuscript.oddL\t+Lp.Overlap.Manuscript.overlap_curvature\t+Lp.Overlap.Manuscript.phi_Y\t+Lp.Overlap.Manuscript.phi_deriv_strict\t+Lp.Overlap.Manuscript.phi_from_delta\t+Lp.Overlap.Manuscript.phi_full_exact\t+Lp.Overlap.Manuscript.phi_mono\t+Lp.Overlap.Manuscript.phi_slope_from_Y\t+Lp.Overlap.Manuscript.phi_sub_anti\t+Lp.Overlap.Manuscript.phi_tangent\t+Lp.Overlap.Manuscript.psi_convex\t+Lp.Overlap.Manuscript.psi_integral\t+Lp.Overlap.Manuscript.ratio\t+Lp.Overlap.Manuscript.ratio_ends\t+Lp.Overlap.Manuscript.ratio_monotone\t+Lp.Overlap.Manuscript.raw_absolute\t+Lp.Overlap.Manuscript.raw_bounds\t+Lp.Overlap.Manuscript.raw_parts\t+Lp.Overlap.Manuscript.reference_moments\t+Lp.Overlap.Manuscript.reference_psi\t+Lp.Overlap.Manuscript.regularSlope_cont\t+Lp.Overlap.Manuscript.right_strict\t+Lp.Overlap.Manuscript.scaleDerivative\t+Lp.Overlap.Manuscript.scaled_L_derivative\t+Lp.Overlap.Manuscript.scaled_bounds\t+Lp.Overlap.Manuscript.second_moment_direct\t+Lp.Overlap.Manuscript.signed_moments\t+Lp.Overlap.Manuscript.signed_psi\t+Lp.Overlap.Manuscript.star_Y\t+Lp.Overlap.Manuscript.stretch_series_order\t+Lp.Overlap.Manuscript.strict_gap\t+Lp.Overlap.Manuscript.trunc_ratio_deriv\t+Lp.Overlap.Manuscript.trunc_ratio_uniform\t+Lp.Overlap.Manuscript.twice_differentiable\t+Lp.Overlap.Manuscript.u_from_absolute\t+Lp.Overlap.Manuscript.unconditionalOverlapData\t+Lp.Overlap.Manuscript.wStar_strict_lower\t+Lp.Overlap.Manuscript.wStar_strict_sharp\t+Lp.Overlap.Manuscript.w_decreasing\t+Lp.Overlap.Manuscript.w_positive\t+Lp.Overlap.Manuscript.weight_decr_strict\t+Lp.Overlap.Manuscript.weighted\t+Lp.Overlap.Manuscript.weighted_cauchy_schwarz\t+Lp.Overlap.Manuscript.wtwo_curvature\t+Lp.Overlap.Manuscript.xi_fifth\t+Lp.Overlap.Manuscript.xi_radial\t+Lp.Overlap.NM_decr\t+Lp.Overlap.NM_identity\t+Lp.Overlap.Phi\t+Lp.Overlap.QIdentities.estimate\t+Lp.Overlap.Q_estimate\t+Lp.Overlap.U\t+Lp.Overlap.U_cont\t+Lp.Overlap.U_pos\t+Lp.Overlap.U_vanish\t+Lp.Overlap.V\t-Lp.Overlap.V_cont\t+Lp.Overlap.V_continuous\t+Lp.Overlap.V_pos\t+Lp.Overlap.V_positive\t+Lp.Overlap.V_weight_integrable\t+Lp.Overlap.W_bounds\t+Lp.Overlap.analytic_inverse_exists\t+Lp.Overlap.analytic_odd_factor\t+Lp.Overlap.average_M\t+Lp.Overlap.average_N\t+Lp.Overlap.avg_deriv\t+Lp.Overlap.avg_parts\t+Lp.Overlap.beta_averages\t+Lp.Overlap.beta_drop_bound\t+Lp.Overlap.beta_first\t+Lp.Overlap.beta_gap\t+Lp.Overlap.beta_mass\t+Lp.Overlap.beta_rec\t+Lp.Overlap.cCoef_id\t+Lp.Overlap.chord_pow\t+Lp.Overlap.coef_range\t+Lp.Overlap.combine_terms\t+Lp.Overlap.common_bounded\t+Lp.Overlap.condition_third\t+Lp.Overlap.delta_deriv\t+Lp.Overlap.delta_one\t+Lp.Overlap.delta_range\t+Lp.Overlap.diff_convex\t+Lp.Overlap.diff_identity\t+Lp.Overlap.diff_slope\t+Lp.Overlap.edge_bound\t+Lp.Overlap.exp_moment\t+Lp.Overlap.first_moment_coeff\t+Lp.Overlap.fold_U\t+Lp.Overlap.fold_V\t+Lp.Overlap.fullLoss\t+Lp.Overlap.gain_lower\t+Lp.Overlap.gap_gt\t+Lp.Overlap.h_bound\t+Lp.Overlap.h_deriv_bound\t+Lp.Overlap.h_pair\t+Lp.Overlap.h_zero\t+Lp.Overlap.j\t+Lp.Overlap.lower\t+Lp.Overlap.middle_facts\t+Lp.Overlap.minus_at_zero\t+Lp.Overlap.minus_ode\t+Lp.Overlap.mixedSlope_anti\t+Lp.Overlap.moment_endpoint\t+Lp.Overlap.moment_trend\t+Lp.Overlap.normalized_avg\t+Lp.Overlap.numerator_eq\t+Lp.Overlap.phi0_lower\t+Lp.Overlap.phi_delta_identity\t+Lp.Overlap.power_drop\t+Lp.Overlap.prefactor\t+Lp.Overlap.prefactor_smooth\t+Lp.Overlap.primitiveQ_deriv\t+Lp.Overlap.qTerm_bound\t+Lp.Overlap.ratio_common\t+Lp.Overlap.ratio_sub\t+Lp.Overlap.raw_to_U\t+Lp.Overlap.raw_to_V\t+Lp.Overlap.residue_integral\t+Lp.Overlap.response_strict\t+Lp.Overlap.scaled_delta\t+Lp.Overlap.slope0_id\t+Lp.Overlap.slope_identity\t+Lp.Overlap.slope_nonpos\t+Lp.Overlap.slope_pos\t+Lp.Overlap.star_mono\t+Lp.Overlap.stretch_deriv\t+Lp.Overlap.stretch_transform\t+Lp.Overlap.tangent_L\t+Lp.Overlap.tangent_parts\t+Lp.Overlap.three_formula\t+Lp.Overlap.three_raw\t+Lp.Overlap.threshold_range\t+Lp.Overlap.truncArg\t+Lp.Overlap.truncRatio\t+Lp.Overlap.trunc_bounds\t+Lp.Overlap.trunc_delta\t+Lp.Overlap.trunc_delta_fraction\t+Lp.Overlap.trunc_phi_comparison\t+Lp.Overlap.upper\t+Lp.Overlap.vTerm_deriv\t+Lp.Overlap.vanish\t+Lp.Overlap.w\t+Lp.Overlap.wStar_formula\t+Lp.PairKernel.Profile.on_segment\t+Lp.PairKernel.Profile.ordered\t+Lp.PairKernel.Profile.strict\t-Lp.PairKernel.Profile.weak\t+Lp.PairKernel.StrictProfile.compare\t+Lp.PairKernel.StrictProfile.integral_pos\t+Lp.PairKernel.gain\t+Lp.PairOverlap.endpoint_sums\t+Lp.PairOverlap.energy_edge\t+Lp.PairOverlap.energy_min\t+Lp.PairOverlap.energy_value\t+Lp.PairOverlap.geometric_integrals\t+Lp.PairOverlap.hi_spec\t+Lp.PairOverlap.layer_branches\t+Lp.PairOverlap.layer_coords\t+Lp.PairOverlap.layer_empty\t+Lp.PairOverlap.layer_eq\t+Lp.PairOverlap.layer_identification\t+Lp.PairOverlap.layer_integrals\t+Lp.PairOverlap.layer_out\t+Lp.PairOverlap.layer_scale\t+Lp.PairOverlap.layer_unit\t+Lp.PairOverlap.lo_sign\t+Lp.PairOverlap.pair\t+Lp.PairOverlap.pair_deriv\t+Lp.PairOverlap.pair_deriv_layers\t+Lp.PairOverlap.pair_layers\t+Lp.PairOverlap.pair_spec\t+Lp.Planar.diag_length\t+Lp.Planar.gauge_strict\t+Lp.Planar.length\t+Lp.Planar.planar_iff\t+Lp.Planar.sharp_length\t+Lp.Planar.unit_line_volume\t+Lp.RadialData.positive\t+Lp.SavedComparison.toCrossing\t+Lp.Space.Joint.absorb\t+Lp.Space.Joint.joint_analytic\t+Lp.Space.Joint.origin_profile\t+Lp.Space.Joint.pair_eq_integral\t+Lp.Space.Joint.pair_int\t+Lp.Space.Joint.pair_origin_pos\t+Lp.Space.Joint.pair_ray_analytic\t+Lp.Space.Joint.pair_transform\t+Lp.Space.Joint.strict_from_joint\t+Lp.Space.RadialRemainder\t+Lp.Space.RadialRemainder.rotational\t+Lp.Space.RotationInvariant.spherical\t+Lp.Space.average_list_marginal\t+Lp.Space.balanced_physical\t+Lp.Space.ball_average_tendsto\t+Lp.Space.ball_shrink\t+Lp.Space.ball_weak\t+Lp.Space.block_law\t+Lp.Space.blocks\t+Lp.Space.blocks_permuted\t+Lp.Space.bundle_falling\t+Lp.Space.derivative_by_radius\t+Lp.Space.diagonal_block\t+Lp.Space.diagonal_test_convex\t+Lp.Space.displaced_partial\t+Lp.Space.displaced_tail\t+Lp.Space.eq_of_densityLaw\t+Lp.Space.erase_spatial_zeros\t+Lp.Space.etaDensity\t+Lp.Space.eta_average\t+Lp.Space.eta_bound\t+Lp.Space.eta_law\t+Lp.Space.eta_valid\t+Lp.Space.exact_diagonal\t+Lp.Space.exact_radial\t+Lp.Space.falling_append\t+Lp.Space.fixed_product\t+Lp.Space.fixed_profile\t+Lp.Space.groupLaw\t+Lp.Space.groupLaw_eq\t+Lp.Space.integral_average\t+Lp.Space.law_beta\t+Lp.Space.listLaw_append\t+Lp.Space.listLaw_perm\t+Lp.Space.marginalConstant\t+Lp.Space.marginal_second\t+Lp.Space.normalized_scale\t+Lp.Space.pair_as_eta\t+Lp.Space.pair_origin_bound\t+Lp.Space.pair_origin_decay\t+Lp.Space.path_density_chain\t+Lp.Space.path_normalized\t+Lp.Space.physical_comparison\t+Lp.Space.physical_width_derivative\t+Lp.Space.physical_width_lower\t+Lp.Space.physical_width_path\t+Lp.Space.physical_width_value\t+Lp.Space.plane_mass\t+Lp.Space.prim_diff\t+Lp.Space.projection_radius\t+Lp.Space.radius_average\t+Lp.Space.radius_beta\t+Lp.Space.radius_derivative\t+Lp.Space.radius_gamma\t+Lp.Space.reflection_conv\t+Lp.Space.root_marginal_from_radial\t+Lp.Space.rotation_transitive\t+Lp.Space.secondMoment_integrable\t+Lp.Space.second_from_radial\t+Lp.Space.smooth_density_profile\t+Lp.Space.smooth_to_uniform\t+Lp.Space.spatial_mass_pos\t+Lp.Space.spatial_probability\t+Lp.Space.spatial_weak\t+Lp.Space.spatial_weak_limit\t+Lp.Space.split_spatial\t+Lp.Space.split_tail\t+Lp.Space.square_test\t+Lp.Space.strict_marginal_of_radial\t+Lp.Space.sumDensity_law\t+Lp.Space.sumDensity_law_any\t+Lp.Space.sumDensity_marginal\t+Lp.Space.sumDensity_origin\t+Lp.Space.sumDensity_valid\t+Lp.Space.superlevel_compare\t+Lp.Space.vector_formula\t+Lp.Split\t+Lp.Triangle\t+Lp.Triangle.of_equal\t+Lp.Triple.block_minimum\t+Lp.Triple.box_curvature\t+Lp.Triple.box_tail\t+Lp.Triple.box_to_slice\t+Lp.Triple.capped_simplex\t+Lp.Triple.capped_slice\t+Lp.Triple.closed_pair\t+Lp.Triple.closed_width_tail\t+Lp.Triple.kd_deriv\t+Lp.Triple.kd_lip\t+Lp.Triple.kd_zero\t+Lp.Triple.pair_boxes\t+Lp.Triple.phase\t+Lp.Triple.phase_minimum\t+Lp.Triple.phase_minimum_exact\t+Lp.Triple.phase_ratio\t+Lp.Triple.phase_ratio_strict\t+Lp.Triple.point_half_integral\t+Lp.Triple.point_pos\t+Lp.Triple.positive_variation\t+Lp.Triple.primitive\t+Lp.Triple.ratioCoeff\t+Lp.Triple.ratio_deriv\t+Lp.Triple.slice_inclusion_exclusion\t+Lp.Triple.sumDensity\t+Lp.Triple.sum_density\t+Lp.Triple.sum_strict\t+Lp.Triple.tested_sum\t+Lp.Triple.three_curvature\t+Lp.Triple.tripleBox_integral\t+Lp.Triple.tripleBox_slope\t+Lp.Triple.triple_formula\t+Lp.Triple.triple_formula_all\t+Lp.Triple.velocity_by_layers\t+Lp.Triple.velocity_strict\t+Lp.Triple.weighted_phi\t+Lp.Triple.weighted_phi_chain\t+Lp.TwoClasses.A\t+Lp.TwoClasses.arc_inc_normalized\t+Lp.TwoClasses.arc_inc_onset\t+Lp.TwoClasses.average_right\t+Lp.TwoClasses.increasing_many\t+Lp.TwoClasses.normal_unit\t+Lp.TwoClasses.positive_many\t+Lp.TwoClasses.speed\t+Lp.TwoClasses.speed_positive\t+Lp.TwoClasses.speed_right\t+Lp.TwoClasses.two_arc\t+Lp.TwoClasses.velocity\t+Lp.TwoClasses.velocity_sum\t+Lp.W\t+Lp.W_two_eq\t+Lp.Width.BoundedShape.boundW\t+Lp.Width.BoundedShape.boundZ\t+Lp.Width.BoundedShape.expMotion_bound\t+Lp.Width.BoundedShape.expWidths_deriv\t+Lp.Width.BoundedShape.sharpW\t+Lp.Width.BoundedShape.sharpZ\t+Lp.Width.BoundedShape.slopeNorm\t+Lp.Width.BoundedShape.varies\t+Lp.Width.BoundedShape.widthPath_deriv\t+Lp.Width.BoundedShape.widthPath_scaled\t+Lp.Width.ConditionalCoordinate.density\t+Lp.Width.ConditionalCoordinate.independent\t+Lp.Width.ConditionalCoordinate.joint\t+Lp.Width.ConditionalCoordinate.mean\t+Lp.Width.H\t+Lp.Width.OrderedKernel.box_derivative_closed\t+Lp.Width.OrderedKernel.box_inside\t+Lp.Width.OrderedKernel.box_outside\t+Lp.Width.OrderedKernel.initial\t+Lp.Width.OrderedKernel.positive_to_width\t+Lp.Width.QOrder\t+Lp.Width.Smooth2.q_box\t+Lp.Width.area_derivative\t+Lp.Width.area_preserving\t+Lp.Width.assembled_motion\t+Lp.Width.bar\t+Lp.Width.barExt_anti\t+Lp.Width.barExt_cont\t+Lp.Width.barExt_left\t+Lp.Width.barExt_mass\t+Lp.Width.barExt_separation\t+Lp.Width.bar_anti\t+Lp.Width.bar_left_limit\t+Lp.Width.bar_plateau\t+Lp.Width.bar_right_limit\t+Lp.Width.bar_root\t+Lp.Width.commonWidths\t+Lp.Width.conditionalMean\t+Lp.Width.conditionalMean_nonnegative\t+Lp.Width.conditionalMean_ratio\t+Lp.Width.contribution_bound\t+Lp.Width.coord_expectation\t+Lp.Width.coord_joint\t+Lp.Width.densityMean_ratio\t+Lp.Width.density_coordinate_nonneg\t+Lp.Width.double_integral_barExt\t+Lp.Width.exchange_preserves\t+Lp.Width.exchanged\t+Lp.Width.exchanged_bound\t+Lp.Width.exchanged_eq\t+Lp.Width.extra_widthMean\t+Lp.Width.factorMass\t+Lp.Width.factor_anti\t+Lp.Width.factor_strict\t+Lp.Width.fold_zero\t+Lp.Width.folded_halfline\t+Lp.Width.hasDeriv_box\t+Lp.Width.hasDeriv_originH\t+Lp.Width.initial_order\t+Lp.Width.intervalKernel_eq\t+Lp.Width.interval_sum_kernel\t+Lp.Width.kernel_of_base\t+Lp.Width.law_change\t+Lp.Width.law_moment\t+Lp.Width.law_moments\t+Lp.Width.law_scale\t+Lp.Width.loss_exchange\t+Lp.Width.marginalPsi_value\t+Lp.Width.marginal_eq\t+Lp.Width.mass_pos\t+Lp.Width.motion\t+Lp.Width.numerator_nonnegative\t+Lp.Width.originH\t+Lp.Width.originH_one\t+Lp.Width.originH_pair\t+Lp.Width.originH_perm\t+Lp.Width.originH_rectangle\t+Lp.Width.pair_motion\t+Lp.Width.partW_neg_dominates\t+Lp.Width.plain_integral\t+Lp.Width.psi_compare\t+Lp.Width.psi_zero\t+Lp.Width.q_factor\t+Lp.Width.q_identities\t+Lp.Width.q_translated\t+Lp.Width.radialMarginal_integrable\t+Lp.Width.radial_bounded\t+Lp.Width.radial_largest\t+Lp.Width.radial_order\t+Lp.Width.radial_partial_nonneg\t+Lp.Width.radial_partial_pos\t+Lp.Width.radial_recur\t+Lp.Width.radial_transfer\t+Lp.Width.ratio_anti\t+Lp.Width.regular_coordinate\t+Lp.Width.residual_nonnegative\t+Lp.Width.separation_choice\t+Lp.Width.signedWidth_eq\t+Lp.Width.signedWidth_mean_difference\t+Lp.Width.signed_integral\t+Lp.Width.strip_geometry\t+Lp.Width.sum_all_conditionalMeans\t+Lp.Width.sum_conditionalMean_eq\t+Lp.Width.sum_trial_mass\t+Lp.Width.sum_widthMean_le\t+Lp.Width.sum_widthMean_mul_le\t+Lp.Width.tail_ratio\t+Lp.Width.totalWidth_box\t+Lp.Width.totalWidth_pos\t+Lp.Width.translated_eq\t+Lp.Width.trap\t+Lp.Width.trap_log_concave\t+Lp.Width.trap_ratio\t+Lp.Width.trapezoid_fold\t+Lp.Width.trapezoid_weighted\t+Lp.Width.trial_joint\t+Lp.Width.trial_sum\t+Lp.Width.two_width_inequality\t+Lp.Width.two_width_integral\t+Lp.Width.two_widths\t+Lp.Width.two_widths_psi\t+Lp.Width.two_widths_transfer\t+Lp.Width.widthLambda\t+Lp.Width.widthMean\t+Lp.Width.widthPath_to_ray\t+Lp.Width.width_density_unit\t+Lp.Width.width_derivatives\t+Lp.Width.width_integral_bound\t+Lp.Width.width_transfer\t+Lp.Width.widthintegral\t+Lp.Width.widthintegral_lower\t+Lp.all_bounded\t+Lp.arc\t+Lp.arcM_inj\t+Lp.arcParameter_cont\t+Lp.arc_bound_exact\t+Lp.arc_by_dimension\t+Lp.arc_height\t+Lp.average_normalized\t+Lp.balance\t+Lp.balance_level\t+Lp.balance_norm\t+Lp.ballP\t+Lp.classification\t+Lp.classification_with_thresholds\t+Lp.coordinate_balancing\t+Lp.diag\t+Lp.diagonal_normalized\t+Lp.diagonal_sign\t+Lp.endpoint_only\t+Lp.exists_thresholds\t+Lp.first_lobe_fourier\t+Lp.fourier_tail_limit\t+Lp.level\t+Lp.level_compact\t+Lp.level_lower\t+Lp.levels_from_equal\t+Lp.local_area_iff\t+Lp.local_equal\t+Lp.local_on_arc\t+Lp.log_deriv_proved\t+Lp.manuscript_crossing\t+Lp.maxPair\t+Lp.maxPair_level\t+Lp.maximum_among_local\t+Lp.maximum_attained\t+Lp.normalized_diagonal_value\t-Lp.normalized_pair\t-Lp.original_complete\t-Lp.original_with_bounds\t+Lp.padding\t+Lp.pair_explicit\t+Lp.pair_origin_exact\t-Lp.pair_volume\t+Lp.parameter_unique\t+Lp.planar_pair\t+Lp.plane\t+Lp.projection_dominates\t-Lp.projection_equal_iff\t+Lp.rest\t+Lp.sectionVol\t-Lp.shape_global\t+Lp.shape_on_level\t+Lp.shape_on_level_normalized\t-Lp.shape_on_level_proved\t-Lp.signcondition\t+Lp.sphere_global_iff\t+Lp.sphere_local_iff\t+Lp.split_prefix\t+Lp.thresholds_proved\t+Lp.wn\t+Lp.wtwo\t+_private.ArcLaplace.0.Lp.Arc.Fourier.A_estimate\t+_private.ArcLaplace.0.Lp.Arc.Fourier.J_estimate\t+_private.ArcLaplace.0.Lp.Arc.Fourier.coeff_estimate\t+_private.ArcMain.0.Lp.Arc.Fourier.pot_le\t+_private.ArcTail.0.Lp.Arc.Fourier.comparison_error\t+_private.ArcTail.0.Lp.Arc.Fourier.decay_step\t+_private.ArcTail.0.Lp.Arc.Fourier.envelope_pow\t+_private.ArcTail.0.Lp.Arc.Fourier.first_error\t+_private.ArcTail.0.Lp.Arc.Fourier.invWeight_bound\t+_private.ArcTail.0.Lp.Arc.Fourier.second_error\t+_private.ArcTail.0.Lp.Arc.Fourier.two_error\t+_private.ArcTail.0.Lp.Arc.Fourier.two_estimate\t+_private.ArcTail.0.Lp.Arc.Fourier.two_residual\t+_private.ArcTail.0.Lp.Arc.Fourier.two_weight\t+_private.BoundaryLaw.0.Lp.Arc.Fourier.compare_exp\t+_private.BoundaryLaw.0.Lp.Arc.Fourier.cross_log\t+_private.ChordCurvature.0.Lp.Arc.Fourier.slopeRate_bound_closed\t-_private.DiagonalLayer.0.Lp.Arc.Fourier.rat_bound\t-_private.DiagonalLayer.0.Lp.Arc.Fourier.rat_estimate\t-_private.DiagonalLayer.0.Lp.Arc.Fourier.rat_speed\t+_private.ExactMeans.0.Lp.Arc.Fourier.Scale.convex_power_neg\t+_private.ExactSign.0.Lp.Arc.least_of_critical\t+_private.ExactSign.0.Lp.Arc.strict_minimum_excludes_max\t+_private.ExponentialLaw.0.Lp.Arc.Fourier.decay_gap\t+_private.ExponentialLaw.0.Lp.Arc.Fourier.exp_aux\t+_private.FirstZero.0.Lp.Arc.Fourier.LobeFamily.FirstContact.nonpositive\t+_private.LobeFoundation.0.Lp.Arc.Fourier.LobeFamily.FirstContact.first_positive\t+_private.LobeFoundation.0.Lp.Arc.Fourier.LobeFamily.FirstContact.h₁_zero\t+_private.ManuscriptEnvelope.0.Lp.Arc.Fourier.chi_envelope\t+_private.MaximalSections.0.Lp.single_crossing\t+_private.MomentWindow.0.Lp.Arc.Fourier.energy_order\t+_private.QOrder.0.Lp.Width.sort_widths\t+_private.RadialBeta.0.Lp.Mixing.joint_slice\t+_private.Restore4Log.0.Lp.Arc.Fourier.TailFactor.factorial_sinh\t+_private.Restore4Log.0.Lp.Arc.Fourier.TailFactor.fourth_lt_exp\t+_private.Restore4Mirror.0.Lp.Arc.Fourier.jet_nonnegative\t+_private.Restore4Mirror.0.Lp.Arc.Fourier.mid_taylor\t+_private.Restore4Peak.0.Lp.Arc.Fourier.D_ge_min\t+_private.Restore4Peak.0.Lp.Arc.Fourier.H_strict_anti\t+_private.Restore4Peak.0.Lp.Arc.Fourier.after_min\t+_private.Restore4Peak.0.Lp.Arc.Fourier.cap\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.Scale.Equation.tangent\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.Wronskian_deriv\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.first_angle\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.first_eq\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.residual_nonneg\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.second_angle\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.second_eq\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.slopeResidual_nonneg\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.slopeW_deriv\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.wronskian_mono\t+_private.Restore5Parts.0.Lp.Overlap.Manuscript.parts_limit\t+_private.S4Products.0.Lp.Arc.Fourier.LobeFamily.H₀_dilate\t+_private.ScaleEdge.0.Lp.Arc.Fourier.Scale.edge_zero\t+_private.TailPair.0.Lp.Arc.Fourier.PairWindow.integral\t+_private.TailPair.0.Lp.Arc.Fourier.PairWindow.lower\t+_private.TailPair.0.Lp.Arc.Fourier.PairWindow.pair\t+_private.TailPair.0.Lp.Arc.Fourier.flux_bound\t+_private.TailPair.0.Lp.Arc.Fourier.pair_exponential\t+_private.TripleConvex.0.Lp.Triple.curvature_DCT\t+_private.TripleConvex.0.Lp.Triple.three_layers\t+_private.TripleConvex.0.Lp.Triple.widths_regular\t+_private.WidthIntegral.0.Lp.Width.strip_affine\t+_private.ZeroMoments.0.Lp.Diagonal.dg_from_log\nLp.original_with_bounds\t-Lp.AnalyticInputs.balancing\t+Lp.AppendZero.diag_padding\t+Lp.AppendZero.normalized\t+Lp.AppendZero.pad_unit\t-Lp.Appendix.Bn_uniform\t-Lp.Appendix.Bn_uniform_eventually\t+Lp.Appendix.crossing_expansion\t+Lp.Appendix.diagonal_uniform\t+Lp.Appendix.fourth_gap\t+Lp.Appendix.leading_eq\t+Lp.Appendix.leading_pos\t+Lp.Appendix.lower_error\t+Lp.Appendix.q_expansion\t+Lp.Appendix.q_limit\t+Lp.Appendix.q_order\t+Lp.Appendix.q_remainder\t+Lp.Appendix.reciprocal_error\t+Lp.Appendix.theta_error\t+Lp.Appendix.theta_order\t+Lp.Appendix.threshold_equivalent\t+Lp.Appendix.threshold_expansion\t+Lp.Appendix.uniform_bound\t+Lp.Appendix.upper_error\t+Lp.Arc.Estimates.physical\t-Lp.Arc.Fourier.BE_proposition_nine\t+Lp.Arc.Fourier.C\t+Lp.Arc.Fourier.ClosedLayer.I_deriv\t+Lp.Arc.Fourier.ClosedLayer.M_inner\t+Lp.Arc.Fourier.ClosedLayer.M_right\t+Lp.Arc.Fourier.ClosedLayer.N_bound\t+Lp.Arc.Fourier.ClosedLayer.N_deriv\t+Lp.Arc.Fourier.ClosedLayer.N_differentiation\t+Lp.Arc.Fourier.ClosedLayer.N_layer\t+Lp.Arc.Fourier.ClosedLayer.N_right\t+Lp.Arc.Fourier.ClosedLayer.N_zero\t+Lp.Arc.Fourier.ClosedLayer.chart_deriv\t+Lp.Arc.Fourier.ClosedLayer.chord_deriv\t+Lp.Arc.Fourier.ClosedLayer.chord_deriv_within\t+Lp.Arc.Fourier.ClosedLayer.closed_layer\t+Lp.Arc.Fourier.ClosedLayer.comparison_strict\t+Lp.Arc.Fourier.ClosedLayer.dCone_inner\t+Lp.Arc.Fourier.ClosedLayer.dCone_integrable\t+Lp.Arc.Fourier.ClosedLayer.dCone_outer\t+Lp.Arc.Fourier.ClosedLayer.inner_rescaled\t+Lp.Arc.Fourier.ClosedLayer.interchange_derivative\t+Lp.Arc.Fourier.ClosedLayer.kernelJ_strict\t+Lp.Arc.Fourier.ClosedLayer.layer_deriv\t+Lp.Arc.Fourier.ClosedLayer.minor_before_swap\t+Lp.Arc.Fourier.ClosedLayer.phi_right\t+Lp.Arc.Fourier.ClosedLayer.phi_zero\t+Lp.Arc.Fourier.ClosedLayer.rescale_formula\t+Lp.Arc.Fourier.ClosedLayer.rescaled_strict_anti\t+Lp.Arc.Fourier.ClosedLayer.slopeM_bound\t+Lp.Arc.Fourier.ClosedLayer.supportI_deriv\t+Lp.Arc.Fourier.ClosedLayer.support_closed\t+Lp.Arc.Fourier.ClosedLayer.support_deriv_double\t+Lp.Arc.Fourier.ClosedLayer.support_deriv_right\t+Lp.Arc.Fourier.ClosedLayer.support_deriv_strict\t+Lp.Arc.Fourier.ClosedLayer.support_exact\t+Lp.Arc.Fourier.ClosedLayer.support_le\t+Lp.Arc.Fourier.ClosedLayer.support_rep\t+Lp.Arc.Fourier.ClosedLayer.support_strict\t+Lp.Arc.Fourier.ClosedLayer.ψ_anti\t+Lp.Arc.Fourier.F\t+Lp.Arc.Fourier.H_odd_series\t+Lp.Arc.Fourier.H_through_min\t+Lp.Arc.Fourier.J\t+Lp.Arc.Fourier.LobeFamily.D\t+Lp.Arc.Fourier.LobeFamily.D_alternating\t+Lp.Arc.Fourier.LobeFamily.D_deriv\t+Lp.Arc.Fourier.LobeFamily.D_expectation\t+Lp.Arc.Fourier.LobeFamily.F5\t+Lp.Arc.Fourier.LobeFamily.F5_first\t+Lp.Arc.Fourier.LobeFamily.F5_second\t+Lp.Arc.Fourier.LobeFamily.F5_signs\t+Lp.Arc.Fourier.LobeFamily.FirstContact.F5_log_expectation\t+Lp.Arc.Fourier.LobeFamily.FirstContact.G_dominated\t+Lp.Arc.Fourier.LobeFamily.FirstContact.h_expectation\t+Lp.Arc.Fourier.LobeFamily.FirstContact.h_expectation_ode\t+Lp.Arc.Fourier.LobeFamily.FirstContact.h₂_integral\t+Lp.Arc.Fourier.LobeFamily.FirstContact.h₂_positive\t+Lp.Arc.Fourier.LobeFamily.FirstContact.logG_first\t+Lp.Arc.Fourier.LobeFamily.FirstContact.logG_second\t+Lp.Arc.Fourier.LobeFamily.FirstContact.numerator_int\t+Lp.Arc.Fourier.LobeFamily.FirstContact.on_first_lobe\t+Lp.Arc.Fourier.LobeFamily.FirstContact.positive_integrand\t+Lp.Arc.Fourier.LobeFamily.FirstContact.scale_loss\t+Lp.Arc.Fourier.LobeFamily.FirstContact.scaled_origin\t+Lp.Arc.Fourier.LobeFamily.FirstContact.weightedG_derivatives\t+Lp.Arc.Fourier.LobeFamily.H\t+Lp.Arc.Fourier.LobeFamily.H_deriv\t+Lp.Arc.Fourier.LobeFamily.H₀\t+Lp.Arc.Fourier.LobeFamily.P_product\t+Lp.Arc.Fourier.LobeFamily.Shape.doubled_bound\t+Lp.Arc.Fourier.LobeFamily.arc_fourth\t+Lp.Arc.Fourier.LobeFamily.chi_deriv_D\t+Lp.Arc.Fourier.LobeFamily.chi_from_H\t+Lp.Arc.Fourier.LobeFamily.entireH_diff\t+Lp.Arc.Fourier.LobeFamily.eta\t+Lp.Arc.Fourier.LobeFamily.eta_bounds\t+Lp.Arc.Fourier.LobeFamily.eta_moments\t+Lp.Arc.Fourier.LobeFamily.family5_ode\t+Lp.Arc.Fourier.LobeFamily.first_minimum\t+Lp.Arc.Fourier.LobeFamily.fourshape\t+Lp.Arc.Fourier.LobeFamily.hazard_origin\t+Lp.Arc.Fourier.LobeFamily.jet_deriv\t+Lp.Arc.Fourier.LobeFamily.jet_iterated\t+Lp.Arc.Fourier.LobeFamily.jet_strict\t+Lp.Arc.Fourier.LobeFamily.jet_top_strict\t+Lp.Arc.Fourier.LobeFamily.law_density\t+Lp.Arc.Fourier.LobeFamily.law_eta\t+Lp.Arc.Fourier.LobeFamily.law_mean\t+Lp.Arc.Fourier.LobeFamily.lobeenvelope\t+Lp.Arc.Fourier.LobeFamily.manuscriptI_eq\t+Lp.Arc.Fourier.LobeFamily.manuscript_hazard\t+Lp.Arc.Fourier.LobeFamily.manuscript_potential\t+Lp.Arc.Fourier.LobeFamily.mean_origin\t+Lp.Arc.Fourier.LobeFamily.next_bound\t+Lp.Arc.Fourier.LobeFamily.origin_moment\t+Lp.Arc.Fourier.LobeFamily.poly_limit\t+Lp.Arc.Fourier.LobeFamily.power_lobe\t+Lp.Arc.Fourier.LobeFamily.probability\t+Lp.Arc.Fourier.LobeFamily.product_majorant\t+Lp.Arc.Fourier.LobeFamily.rate_reciprocal\t+Lp.Arc.Fourier.LobeFamily.shape_statement\t+Lp.Arc.Fourier.LobeFamily.slope_first\t+Lp.Arc.Fourier.LobeFamily.slope_hazard\t+Lp.Arc.Fourier.LobeFamily.slope_zero_exists\t+Lp.Arc.Fourier.LobeFamily.tail_envelope\t+Lp.Arc.Fourier.LobeFamily.weighted5_density\t+Lp.Arc.Fourier.LobeFamily.weighted5_expectation\t+Lp.Arc.Fourier.LobeFamily.weighted5_one\t+Lp.Arc.Fourier.PairWindow\t+Lp.Arc.Fourier.PairWindow.Q_formula\t+Lp.Arc.Fourier.PairWindow.ordered\t+Lp.Arc.Fourier.PairWindow.substitution\t+Lp.Arc.Fourier.PairWindow.t_density\t+Lp.Arc.Fourier.PairWindow.t_law\t+Lp.Arc.Fourier.PairWindow.weight_formula\t+Lp.Arc.Fourier.Quadratic.K_at_zero\t+Lp.Arc.Fourier.Quadratic.K_diff\t+Lp.Arc.Fourier.Quadratic.P_deriv\t+Lp.Arc.Fourier.Quadratic.P_le\t+Lp.Arc.Fourier.Quadratic.Q_strict\t+Lp.Arc.Fourier.Quadratic.R_strict\t+Lp.Arc.Fourier.Quadratic.beta_pos\t+Lp.Arc.Fourier.Quadratic.curvature_exp\t+Lp.Arc.Fourier.Quadratic.curvature_exp_closed\t+Lp.Arc.Fourier.Quadratic.curvature_tangent_closed\t+Lp.Arc.Fourier.Quadratic.factor_ratios\t+Lp.Arc.Fourier.Quadratic.four_roots\t+Lp.Arc.Fourier.Quadratic.inverse_lobe_quadratic\t+Lp.Arc.Fourier.Quadratic.logRatio_convex\t+Lp.Arc.Fourier.Quadratic.speed_lower\t+Lp.Arc.Fourier.Quadratic.weighted_exponential\t+Lp.Arc.Fourier.Root.First.before\t+Lp.Arc.Fourier.Root.First.lower\t+Lp.Arc.Fourier.Root.First.minimum\t+Lp.Arc.Fourier.Root.sinc_critical_value\t+Lp.Arc.Fourier.Scale.Equation.differential\t+Lp.Arc.Fourier.Scale.Equation.parts_identity\t+Lp.Arc.Fourier.Scale.Equation.star_bound\t+Lp.Arc.Fourier.Scale.Equation.star_bound_closed\t+Lp.Arc.Fourier.Scale.Equation.star_cont_sq\t+Lp.Arc.Fourier.Scale.Equation.star_deriv\t+Lp.Arc.Fourier.Scale.Equation.star_deriv_closed\t+Lp.Arc.Fourier.Scale.Equation.star_residual\t+Lp.Arc.Fourier.Scale.Equation.star_second\t+Lp.Arc.Fourier.Scale.Equation.star_second_closed\t+Lp.Arc.Fourier.Scale.Equation.tangent_bound\t+Lp.Arc.Fourier.Scale.Zstar\t+Lp.Arc.Fourier.Scale.boundary_bigO\t+Lp.Arc.Fourier.Scale.mix_square_lower\t+Lp.Arc.Fourier.Scale.omega_log_derivative\t+Lp.Arc.Fourier.Scale.parts\t+Lp.Arc.Fourier.Scale.parts_equal\t+Lp.Arc.Fourier.Scale.scaleGap\t+Lp.Arc.Fourier.Scale.wLaw\t+Lp.Arc.Fourier.Scale.wLaw_eq\t+Lp.Arc.Fourier.Scale.w_first\t+Lp.Arc.Fourier.Scale.w_mean_compare\t+Lp.Arc.Fourier.Scale.w_mono\t+Lp.Arc.Fourier.Scale.w_second\t+Lp.Arc.Fourier.Scale.w_strict\t+Lp.Arc.Fourier.Shape.chord\t+Lp.Arc.Fourier.Sturm.homogeneous3\t+Lp.Arc.Fourier.Sturm.homogeneous5\t+Lp.Arc.Fourier.Sturm.normalized_ratio\t+Lp.Arc.Fourier.Sturm.regular_five\t+Lp.Arc.Fourier.Sturm.regular_three\t+Lp.Arc.Fourier.Sturm.small_g\t+Lp.Arc.Fourier.Sturm.z5_at_origin\t+Lp.Arc.Fourier.Sturm.z5_sinc\t+Lp.Arc.Fourier.TailFactor.E_decreasing\t+Lp.Arc.Fourier.TailFactor.F_continuous\t+Lp.Arc.Fourier.TailFactor.F_formula\t+Lp.Arc.Fourier.TailFactor.F_half\t+Lp.Arc.Fourier.TailFactor.F_strict\t+Lp.Arc.Fourier.TailFactor.F_third\t+Lp.Arc.Fourier.TailFactor.F_zero\t+Lp.Arc.Fourier.TailFactor.T\t+Lp.Arc.Fourier.TailFactor.T_decreasing\t+Lp.Arc.Fourier.TailFactor.T_eight_ninths\t+Lp.Arc.Fourier.TailFactor.T_five_sixths\t+Lp.Arc.Fourier.TailFactor.T_one\t+Lp.Arc.Fourier.TailFactor.T_repr\t+Lp.Arc.Fourier.TailFactor.coth_bound\t+Lp.Arc.Fourier.TailFactor.fourthRoot_convex\t+Lp.Arc.Fourier.TailFactor.fourthRoot_quarter\t+Lp.Arc.Fourier.TailFactor.log_bound_exact\t+Lp.Arc.Fourier.TailFactor.sinh_exp\t+Lp.Arc.Fourier.TailFactor.two_geom\t+Lp.Arc.Fourier.U\t+Lp.Arc.Fourier.U_normalized\t+Lp.Arc.Fourier.Window.first_zero_bounds\t+Lp.Arc.Fourier.Window.gap_bounds\t+Lp.Arc.Fourier.Window.gap_precise\t+Lp.Arc.Fourier.Window.paired_window\t+Lp.Arc.Fourier.Window.r₀_slope\t+Lp.Arc.Fourier.Window.slope_strict_fraction\t+Lp.Arc.Fourier.Window.slope_strict_polynomial\t+Lp.Arc.Fourier.Y\t+Lp.Arc.Fourier.beta_centered\t+Lp.Arc.Fourier.boundary_of_radius\t+Lp.Arc.Fourier.bracket_strict\t+Lp.Arc.Fourier.centerBound_le\t+Lp.Arc.Fourier.centered_identity\t+Lp.Arc.Fourier.centered_second\t+Lp.Arc.Fourier.chi_beyond\t+Lp.Arc.Fourier.chi_cap\t+Lp.Arc.Fourier.chi_lower\t+Lp.Arc.Fourier.chi_mul_bound\t+Lp.Arc.Fourier.chi_mul_deriv_le\t+Lp.Arc.Fourier.chi_mul_lipschitz\t+Lp.Arc.Fourier.chi_oscillation\t+Lp.Arc.Fourier.chi_sinc\t+Lp.Arc.Fourier.chordError\t+Lp.Arc.Fourier.chordError_decreasing\t+Lp.Arc.Fourier.comparisonExt_cont\t+Lp.Arc.Fourier.comparisonExt_deriv\t+Lp.Arc.Fourier.comparison_lower_n\t+Lp.Arc.Fourier.comparison_quadratic\t+Lp.Arc.Fourier.comparison_upper\t+Lp.Arc.Fourier.curvature_deriv\t+Lp.Arc.Fourier.curvature_deriv_closed\t+Lp.Arc.Fourier.curvature_deriv_full\t+Lp.Arc.Fourier.curvature_identity\t+Lp.Arc.Fourier.curvature_identity_closed\t+Lp.Arc.Fourier.curvature_range_exact\t+Lp.Arc.Fourier.curve_strict\t+Lp.Arc.Fourier.decay\t+Lp.Arc.Fourier.density_crossing\t+Lp.Arc.Fourier.density_tail_order\t+Lp.Arc.Fourier.direction3_uniform\t+Lp.Arc.Fourier.direction_avg\t+Lp.Arc.Fourier.ell\t+Lp.Arc.Fourier.ell_last_strict\t+Lp.Arc.Fourier.endpoint_bound\t+Lp.Arc.Fourier.endpoint_nonneg\t+Lp.Arc.Fourier.energy\t+Lp.Arc.Fourier.energy_left\t+Lp.Arc.Fourier.energy_left_strict\t+Lp.Arc.Fourier.envelope_integral\t+Lp.Arc.Fourier.envelope_low\t+Lp.Arc.Fourier.envelope_of_boundary\t+Lp.Arc.Fourier.even_remainder\t+Lp.Arc.Fourier.exact_majorant\t+Lp.Arc.Fourier.exact_shape\t+Lp.Arc.Fourier.expectation\t+Lp.Arc.Fourier.expectation_one\t+Lp.Arc.Fourier.expo_holder\t+Lp.Arc.Fourier.exponential_moment\t+Lp.Arc.Fourier.first_lobe_decay\t+Lp.Arc.Fourier.first_piece_bound\t+Lp.Arc.Fourier.first_radius_bound\t+Lp.Arc.Fourier.first_radius_epsilon\t+Lp.Arc.Fourier.first_radius_pi\t+Lp.Arc.Fourier.first_ratio\t+Lp.Arc.Fourier.first_zero\t+Lp.Arc.Fourier.forty_nine_fortieths\t+Lp.Arc.Fourier.fourzeros\t+Lp.Arc.Fourier.full_chord\t+Lp.Arc.Fourier.gammaMean\t+Lp.Arc.Fourier.gammaMonomial_succ\t+Lp.Arc.Fourier.gamma_layer\t+Lp.Arc.Fourier.gamma_moments\t+Lp.Arc.Fourier.hazard_deriv\t+Lp.Arc.Fourier.hazard_power_mean\t+Lp.Arc.Fourier.hazard_refined\t+Lp.Arc.Fourier.height_bound\t+Lp.Arc.Fourier.high_error\t+Lp.Arc.Fourier.iconvex\t+Lp.Arc.Fourier.iconvex_interval\t+Lp.Arc.Fourier.intermediatePower\t+Lp.Arc.Fourier.interpolate\t+Lp.Arc.Fourier.interpolate_area\t+Lp.Arc.Fourier.interpolate_given\t+Lp.Arc.Fourier.interpolate_section\t+Lp.Arc.Fourier.invLobe_deriv\t+Lp.Arc.Fourier.invWeight\t+Lp.Arc.Fourier.inverse_hazard\t+Lp.Arc.Fourier.inverse_lobe_cubic\t+Lp.Arc.Fourier.inversion\t+Lp.Arc.Fourier.k_range\t+Lp.Arc.Fourier.lam\t+Lp.Arc.Fourier.lam_strict\t+Lp.Arc.Fourier.laplace\t+Lp.Arc.Fourier.logPhi_bound\t+Lp.Arc.Fourier.logPhi_deriv\t+Lp.Arc.Fourier.logPhi_square\t+Lp.Arc.Fourier.log_tilt_concave\t+Lp.Arc.Fourier.main_error\t+Lp.Arc.Fourier.main_identity\t+Lp.Arc.Fourier.main_quadratic\t+Lp.Arc.Fourier.mainpart\t+Lp.Arc.Fourier.mainpart_lower\t+Lp.Arc.Fourier.major_left\t+Lp.Arc.Fourier.major_right\t+Lp.Arc.Fourier.manuscriptPsi_anti\t+Lp.Arc.Fourier.manuscript_chord\t+Lp.Arc.Fourier.manuscript_estimates\t+Lp.Arc.Fourier.manuscript_mgf\t+Lp.Arc.Fourier.mgfBound\t+Lp.Arc.Fourier.mgf_of_window\t+Lp.Arc.Fourier.mix_fourth\t+Lp.Arc.Fourier.mix_order\t+Lp.Arc.Fourier.mix_ratio\t+Lp.Arc.Fourier.mixed_chi\t+Lp.Arc.Fourier.omegaS\t-Lp.Arc.Fourier.one_uncancelled\t+Lp.Arc.Fourier.paired_cosh_average\t+Lp.Arc.Fourier.paired_sinh_bound\t+Lp.Arc.Fourier.pairing_conditions\t+Lp.Arc.Fourier.pointwise_major\t+Lp.Arc.Fourier.potential_repr\t+Lp.Arc.Fourier.power_quadratic\t-Lp.Arc.Fourier.power_to_three\t+Lp.Arc.Fourier.precise_pair\t+Lp.Arc.Fourier.prefactor_strict\t+Lp.Arc.Fourier.profileSlope_pos\t+Lp.Arc.Fourier.profile_decreases_to_D\t+Lp.Arc.Fourier.profile_power_lower\t+Lp.Arc.Fourier.profile_reflect\t+Lp.Arc.Fourier.radial_beta_sinc\t+Lp.Arc.Fourier.radial_characteristic\t+Lp.Arc.Fourier.radius_chain\t+Lp.Arc.Fourier.ratio\t+Lp.Arc.Fourier.reverse_chebyshev_integral\t+Lp.Arc.Fourier.right_expectation\t+Lp.Arc.Fourier.scaledInv_lt\t+Lp.Arc.Fourier.second_ratio\t+Lp.Arc.Fourier.section_interior\t+Lp.Arc.Fourier.sinc₀_lower\t+Lp.Arc.Fourier.slope_first_bound\t+Lp.Arc.Fourier.slope_positive_inverse\t+Lp.Arc.Fourier.slope_root_bound\t+Lp.Arc.Fourier.speed_deriv\t+Lp.Arc.Fourier.split\t+Lp.Arc.Fourier.standard_zero_bound\t+Lp.Arc.Fourier.standardized_radius\t+Lp.Arc.Fourier.tailData\t+Lp.Arc.Fourier.tailFreq\t+Lp.Arc.Fourier.tailGap\t+Lp.Arc.Fourier.tailQ\t+Lp.Arc.Fourier.tailWeight\t+Lp.Arc.Fourier.tail_after_first_piece\t+Lp.Arc.Fourier.tail_at_cut\t+Lp.Arc.Fourier.tail_integral_bound\t+Lp.Arc.Fourier.tail_one\t+Lp.Arc.Fourier.tail_ratio_integral\t+Lp.Arc.Fourier.tail_small\t+Lp.Arc.Fourier.tailsmall\t+Lp.Arc.Fourier.tailuniform\t+Lp.Arc.Fourier.theta_moment\t+Lp.Arc.Fourier.tilt_nonneg\t+Lp.Arc.Fourier.uniform_of_tail\t+Lp.Arc.Fourier.uniformdiag\t+Lp.Arc.Fourier.weight_inv\t+Lp.Arc.Fourier.weight_inv_quotient\t+Lp.Arc.Fourier.weight_normalized\t+Lp.Arc.Fourier.weight_unique\t+Lp.Arc.Fourier.widthD_deriv\t+Lp.Arc.OverlapData.critical\t+Lp.Arc.OverlapData.ratio\t+Lp.Arc.arc_coordinates\t+Lp.Arc.arc_split\t-Lp.Arc.area_minimum\t+Lp.Arc.budget\t+Lp.Arc.coord\t+Lp.Arc.coord_strictAnti\t+Lp.Arc.criticalMinimum\t+Lp.Arc.critical_from_sign\t-Lp.Arc.critical_iff_sqrt\t+Lp.Arc.critical_of_positive_interval\t+Lp.Arc.critical_with_open_interval\t+Lp.Arc.density\t+Lp.Arc.diagonal_stationary\t+Lp.Arc.differentiate_weighted\t+Lp.Arc.dim_three_strict\t+Lp.Arc.endpoint_after_minima\t+Lp.Arc.fourth\t+Lp.Arc.fourth_convex\t+Lp.Arc.fourth_interpolates\t+Lp.Arc.fourth_open\t+Lp.Arc.fourth_sign\t+Lp.Arc.fourth_strictAnti\t+Lp.Arc.high_dim\t+Lp.Arc.left_interval\t+Lp.Arc.moment\t-Lp.Arc.no_max\t+Lp.Arc.no_min\t+Lp.Arc.onset_lt_half\t-Lp.Arc.original_positive\t+Lp.Arc.positive_interval\t+Lp.Arc.positive_interval_exact\t+Lp.Arc.positive_nonempty_bounded\t+Lp.Arc.positive_ordConnected\t+Lp.Arc.positive_witness\t+Lp.Arc.right_interval\t-Lp.Arc.secant_factor\t+Lp.Arc.squares_diff\t+Lp.Arc.stationary\t+Lp.Arc.strict_minimum_of_second\t+Lp.Arc.tail_chord\t+Lp.Arc.tail_chord_iff\t-Lp.Arc.three_critical\t-Lp.Arc.three_excludes_endpoint_max\t+Lp.Arc.three_interior_original\t+Lp.Arc.three_signcondition\t+Lp.Arc.two_chords\t+Lp.Arc.uniform_z_derivative\t+Lp.Arc.weight\t+Lp.Arc.weight_spec\t+Lp.Arc.weighted\t+Lp.Arc.zero_moment\t+Lp.Bounds.B_strict\t+Lp.Bounds.UniqueMaximum\t-Lp.Bounds.at_most_one\t-Lp.Bounds.compare_threshold\t+Lp.Bounds.cutoff_by_series\t+Lp.Bounds.derivative_margin\t+Lp.Bounds.euler_bound_exact\t+Lp.Bounds.euler_term_lambda\t+Lp.Bounds.improve_origin_interval\t+Lp.Bounds.lambdaTerm_strict\t+Lp.Bounds.lambda_by_series\t+Lp.Bounds.lambda_margin\t+Lp.Bounds.log_rate_cutoff\t+Lp.Bounds.log_two_lower\t+Lp.Bounds.log_two_odd\t+Lp.Bounds.low_intervals\t+Lp.Bounds.low_values\t+Lp.Bounds.neg_log_bound\t+Lp.Bounds.pair_deriv_negative\t+Lp.Bounds.series_constants\t+Lp.Bounds.series_sum\t+Lp.Bounds.strictAnti_log_rate\t+Lp.Bounds.telescope_tail\t+Lp.C_origin\t-Lp.Cited.BallCubeMaximal\t-Lp.Cited.BrazitikosEskenazisConcavity\t-Lp.Cited.CaetanoBarthe\t-Lp.Cited.CoordinateSectionsMaximal\t-Lp.Cited.Fractional.H\t-Lp.Cited.Fractional.H.eq_1\t-Lp.Cited.Fractional.H_deriv\t-Lp.Cited.Fractional.P\t-Lp.Cited.Fractional.P.eq_1\t-Lp.Cited.Fractional.P.eq_2\t-Lp.Cited.Fractional.P.match_1\t-Lp.Cited.Fractional.P_bound\t-Lp.Cited.Fractional.P_deriv\t-Lp.Cited.Fractional.P_limit\t-Lp.Cited.Fractional.P_mix\t-Lp.Cited.Fractional.P_zero\t-Lp.Cited.Fractional.h\t-Lp.Cited.Fractional.h_lim\t-Lp.Cited.Fractional.h_pos\t-Lp.Cited.Fractional.kernel\t-Lp.Cited.Fractional.offset\t-Lp.Cited.Fractional.outer_mix\t-Lp.Cited.Fractional.quotient\t-Lp.Cited.MeyerPajor\t-Lp.Cited.MeyerPajor._proof_1\t-Lp.Cited.Mix.below.casesOn\t-Lp.Cited.Mix.brecOn\t-Lp.Cited.Mix.casesOn\t-Lp.Cited.Mix.const\t-Lp.Cited.Mix.exp_of\t-Lp.Cited.Mix.mul\t-Lp.Cited.Mix.mul_base\t-Lp.Cited.Mix.pow\t-Lp.Cited.Mix.recOn\t-Lp.Cited.Mix.regular\t-Lp.Cited.MomentBlocks.approx\t-Lp.Cited.MomentBlocks.approx.eq_1\t-Lp.Cited.MomentBlocks.approx_convex\t-Lp.Cited.MomentBlocks.approx_eq\t-Lp.Cited.MomentBlocks.approx_limit\t-Lp.Cited.MomentBlocks.block\t-Lp.Cited.MomentBlocks.block.eq_1\t-Lp.Cited.MomentBlocks.block_convex\t-Lp.Cited.MomentBlocks.block_deriv\t-Lp.Cited.MomentBlocks.block_second\t-Lp.Cited.MomentBlocks.curvature\t-Lp.Cited.MomentBlocks.curvature.eq_1\t-Lp.Cited.MomentBlocks.grouped\t-Lp.Cited.MomentBlocks.grouped.eq_1\t-Lp.Cited.MomentBlocks.grouped_convex\t-Lp.Cited.MomentBlocks.grouped_step\t-Lp.Cited.MomentBlocks.index\t-Lp.Cited.MomentBlocks.ratio_convex\t-Lp.Cited.MomentBlocks.ratio_pos\t-Lp.Cited.MomentBlocks.segment\t-Lp.Cited.MomentBlocks.segment.eq_1\t-Lp.Cited.MomentBlocks.segment_step\t-Lp.Cited.MomentBlocks.slope\t-Lp.Cited.MomentBlocks.tangent\t-Lp.Cited.MomentBlocks.term\t-Lp.Cited.MomentBlocks.term.eq_1\t-Lp.Cited.MomentBlocks.term_eq\t-Lp.Cited.MomentBlocks.term_limit\t-Lp.Cited.Slab.Bound\t-Lp.Cited.Slab.Good\t-Lp.Cited.Slab.Good.eq_1\t-Lp.Cited.Slab.adjust\t-Lp.Cited.Slab.gaussian_mass\t-Lp.Cited.Slab.gi\t-Lp.Cited.Slab.good_limit\t-Lp.Cited.Slab.integrable\t-Lp.Cited.Slab.mass\t-Lp.Cited.Slab.mass.eq_1\t-Lp.Cited.Slab.mass_lim\t-Lp.Cited.Slab.products\t-Lp.Cited.Slab.section_limit\t-Lp.Cited.Slab.slabKernel\t-Lp.Cited.Slab.slabKernel.eq_1\t-Lp.Cited.Slab.slabScaled\t-Lp.Cited.Slab.slabScaled.eq_1\t-Lp.Cited.Slab.slab_at_zero\t-Lp.Cited.Slab.slab_bound\t-Lp.Cited.Slab.slab_change\t-Lp.Cited.Slab.slab_cont\t-Lp.Cited.Slab.slab_fixed\t-Lp.Cited.Slab.slab_kernel_int\t-Lp.Cited.Slab.slab_norm_le\t-Lp.Cited.Slab.slab_radial\t-Lp.Cited.Slab.weight\t-Lp.Cited.Slab.weight.eq_1\t-Lp.Cited.Slab.weight_bound\t-Lp.Cited.ball_cube_maximal\t-Lp.Cited.brazitikos_eskenazis_concavity\t-Lp.Cited.caetano_barthe\t-Lp.Cited.coordinate_comparison\t-Lp.Cited.coordinate_maximal\t-Lp.Cited.coordinate_plane_iff\t-Lp.Cited.coordinate_slab\t-Lp.Cited.cube\t-Lp.Cited.cubeSectionVol\t-Lp.Cited.cubeSectionVol._proof_1\t-Lp.Cited.cubeSectionVol._proof_2\t-Lp.Cited.euclidean_section_volume_eq\t-Lp.Cited.euclidean_sections_congruent\t-Lp.Cited.gauss_compare\t-Lp.Cited.mem_slice_two\t-Lp.Cited.meyer_pajor\t-Lp.Cited.theta_decreasing\t+Lp.CrossingHyp.lt_one\t+Lp.Curv.wt_int\t+Lp.Density.W_convolution_deriv\t+Lp.Density.W_normalized_deriv\t-Lp.Density.W_sum_deriv\t-Lp.Density.Z.eq_1\t+Lp.Density.Z_section\t+Lp.Density.Z_volume\t+Lp.Density.convD\t+Lp.Density.convD_shift\t+Lp.Density.diag_prefix_plane\t-Lp.Density.dotG_test\t+Lp.Density.profile_hasDerivAt\t+Lp.Density.profile_succ\t+Lp.Density.profile_zero\t+Lp.Density.test_positive\t+Lp.Diagonal.MomentData.positive\t+Lp.Diagonal.convex_sign\t+Lp.Diagonal.dg_formula\t+Lp.Diagonal.dg_zero_moment\t+Lp.Diagonal.local_gaussian\t+Lp.Diagonal.log_density_identity\t+Lp.Eligible.split\t+Lp.FourierTail.W_convolution\t+Lp.FourierTail.chi_L1\t+Lp.FourierTail.chi_expectation\t+Lp.FourierTail.chi_second_bound\t+Lp.FourierTail.chi_second_formula\t+Lp.FourierTail.convolution_inversion\t+Lp.FourierTail.density_scaled\t+Lp.FourierTail.dg2\t+Lp.FourierTail.diagonal_inversion\t+Lp.FourierTail.diagonal_marginal\t+Lp.FourierTail.int_g2\t+Lp.FourierTail.inversion_unit\t+Lp.FourierTail.marginal_scaled\t+Lp.FourierTail.normalized_by_density\t+Lp.FourierTail.real_inversion_all\t+Lp.FourierTail.second_derivative_integrable\t+Lp.FourierTail.standard_density\t+Lp.FourierTail.standard_law\t+Lp.FourierTail.standard_moment\t+Lp.FourierTail.standard_scale\t+Lp.FourierTail.variance_formula\t+Lp.Introduction.A_C1_squared\t-Lp.Introduction.arc_bound_area\t+Lp.Introduction.arc_bound_from\t-Lp.Introduction.arc_local_area\t-Lp.Introduction.comparison_except_one\t-Lp.Introduction.comparison_except_one_of\t-Lp.Introduction.consequences_of\t-Lp.Introduction.diagonal_asymptotic\t-Lp.Introduction.diagonal_limit\t-Lp.Introduction.diagonal_threshold\t-Lp.Introduction.dimension_free\t-Lp.Introduction.dimension_free_le\t-Lp.Introduction.eventual_strict_improvement\t-Lp.Introduction.eventual_unique\t-Lp.Introduction.finite_attained_limit\t-Lp.Introduction.finite_maximum\t-Lp.Introduction.konig\t-Lp.Introduction.maximalVolume\t-Lp.Introduction.normalized_pair_value\t-Lp.Introduction.padding_exists\t-Lp.Introduction.planar_formula\t-Lp.Introduction.sharp\t-Lp.Introduction.universal_pair_threshold\t+Lp.Layers.LocalArea.A_joint\t+Lp.Layers.LocalArea.DF_bound\t+Lp.Layers.LocalArea.J_C1\t+Lp.Layers.LocalArea.J_deriv\t+Lp.Layers.LocalArea.J_joint\t+Lp.Layers.LocalArea.gaussian_control\t+Lp.Layers.LocalArea.has_pivot\t+Lp.Layers.LocalArea.section_C1\t+Lp.Layers.LocalArea.sphere_continuous\t+Lp.Layers.LocalArea.weighted_int\t+Lp.Layers.axis_density\t+Lp.Layers.axis_volume\t+Lp.Layers.c\t+Lp.Layers.chart_integral\t+Lp.Layers.density_identity\t+Lp.Layers.density_scale\t+Lp.Layers.event_density\t+Lp.Layers.f\t+Lp.Layers.f_deriv\t+Lp.Layers.offset_remainder\t+Lp.Layers.pair_kernel\t+Lp.Layers.prelim_density\t+Lp.Layers.remainder_cons_density\t+Lp.Layers.section_density\t+Lp.Layers.triple_kernel\t+Lp.Low.AllDim.D_normalized\t+Lp.Low.AllDim.F_binomial\t+Lp.Low.AllDim.F_step\t+Lp.Low.AllDim.L_integral\t+Lp.Low.AllDim.L_jensen\t+Lp.Low.AllDim.L_one_exact\t+Lp.Low.AllDim.L_ratio\t+Lp.Low.AllDim.U\t+Lp.Low.AllDim.U_power\t+Lp.Low.AllDim.U_reflection\t+Lp.Low.AllDim.binomial_expectation\t+Lp.Low.AllDim.box_ray_expansion\t+Lp.Low.AllDim.collapse\t+Lp.Low.AllDim.finite_jensen\t+Lp.Low.AllDim.finite_simplex\t+Lp.Low.AllDim.jensen_shifted\t+Lp.Low.AllDim.joint_integrable\t+Lp.Low.AllDim.joint_slice\t+Lp.Low.AllDim.middle\t+Lp.Low.AllDim.nested_simplex\t+Lp.Low.AllDim.normalized_cut\t+Lp.Low.AllDim.normalized_ratio\t+Lp.Low.AllDim.original_ratio\t+Lp.Low.AllDim.pair_reflected\t+Lp.Low.AllDim.pref_product\t+Lp.Low.AllDim.radius_ratio\t+Lp.Low.AllDim.ratio_det\t+Lp.Low.AllDim.ratio_differential\t+Lp.Low.AllDim.ratio_image\t+Lp.Low.AllDim.ratio_injective\t+Lp.Low.AllDim.ratio_substitution\t+Lp.Low.AllDim.ratios_after_time\t+Lp.Low.AllDim.raw_formula\t+Lp.Low.AllDim.ray_box\t+Lp.Low.AllDim.ray_convolution\t+Lp.Low.AllDim.sample_density\t+Lp.Low.AllDim.sample_formula\t+Lp.Low.AllDim.sample_integral\t+Lp.Low.AllDim.sample_signed\t+Lp.Low.AllDim.scaledSum\t+Lp.Low.AllDim.time_moment\t+Lp.Low.AllDim.translated_closed\t+Lp.Low.Cubic.L2_triangle\t+Lp.Low.Cubic.L3_ge_L2\t+Lp.Low.Cubic.cubic_upper\t+Lp.Low.Cubic.l2_pair\t+Lp.Low.Cubic.l2_tail\t+Lp.Low.Cubic.lower_eval\t+Lp.Low.Cubic.norm_power\t+Lp.Low.Cubic.rms_lower\t+Lp.Low.Cubic.root_bounds\t+Lp.Low.Cubic.root_lower\t+Lp.Low.Cubic.signed_pair\t+Lp.Low.Cubic.symmetric_shift\t+Lp.Low.Cubic.truncated_shift\t+Lp.Low.Cubic.upper_eval\t+Lp.Low.DY_bounds\t+Lp.Low.DY_formula\t+Lp.Low.D_lower_near\t+Lp.Low.D_raw\t+Lp.Low.Dmass\t+Lp.Low.Dmoments\t+Lp.Low.F3\t+Lp.Low.F4\t+Lp.Low.F5\t+Lp.Low.F_left4\t+Lp.Low.F_left5\t+Lp.Low.F_right5\t+Lp.Low.L\t+Lp.Low.L3_mono\t+Lp.Low.L4_dirichlet\t+Lp.Low.L5_dirichlet\t+Lp.Low.L_expectation\t+Lp.Low.L_nonneg\t+Lp.Low.L_order\t+Lp.Low.R_centered\t+Lp.Low.R_moment\t+Lp.Low.R_poly\t+Lp.Low.Sample.U_complement\t+Lp.Low.Sample.U_middle_four\t+Lp.Low.Sample.U_paired\t+Lp.Low.Sample.V3_expectation\t+Lp.Low.Sample.Y\t+Lp.Low.Sample.Y_centered\t+Lp.Low.Sample.Y_moment\t+Lp.Low.Sample.coordinate_moment\t+Lp.Low.Sample.moment2\t+Lp.Low.Sample.moment3\t+Lp.Low.Sample.moment4\t+Lp.Low.Sample.sample_mean\t+Lp.Low.U_step\t+Lp.Low.box_mixture\t+Lp.Low.centered_linear\t+Lp.Low.centered_n\t+Lp.Low.centered_poly_law\t+Lp.Low.compare_integrals\t+Lp.Low.conditional_mono\t+Lp.Low.correction_interval\t+Lp.Low.corrections_lower\t+Lp.Low.corrections_upper\t+Lp.Low.d_moment\t+Lp.Low.dpow_bounds\t+Lp.Low.exp_power_map\t+Lp.Low.exponential\t+Lp.Low.likelihood_order\t+Lp.Low.low_table\t+Lp.Low.low_tests\t+Lp.Low.m\t+Lp.Low.moment\t+Lp.Low.negative_cut_int\t-Lp.Low.pair_jensen\t+Lp.Low.payoff\t+Lp.Low.product_simplex\t+Lp.Low.radii\t+Lp.Low.radius_probability\t+Lp.Low.ratio_deriv\t+Lp.Low.ratio_jacobian\t-Lp.Low.ratio_sub\t+Lp.Low.scaled_density\t+Lp.Low.simplex_dirichlet\t-Lp.Low.tetra_bound\t+Lp.Low.tetra_factorial\t+Lp.Low.tetra_factorial_lt\t+Lp.Low.tetra_moment\t+Lp.Low.tilt\t+Lp.Low.tilt_ratio_mono\t+Lp.Low.tilt_ratio_strict\t+Lp.Low.weighted_mean\t+Lp.Maximizes\t+Lp.Mixing.abs_power_gamma_pos\t+Lp.Mixing.betaAvg_one\t+Lp.Mixing.betaWeight\t+Lp.Mixing.beta_gamma\t+Lp.Mixing.beta_gamma_avg\t+Lp.Mixing.density_moment\t+Lp.Mixing.gammaWeight\t+Lp.Mixing.joint_beta_gamma\t+Lp.Mixing.joint_beta_gamma_integrable\t+Lp.Mixing.radial_beta\t+Lp.Mixing.raw_moment\t+Lp.Moments.C_eq\t+Lp.Moments.C_strict\t+Lp.Moments.Euler.first_product\t+Lp.Moments.Euler.gamma_limit_open\t+Lp.Moments.Euler.log_derivative\t+Lp.Moments.Euler.ratio_strict\t+Lp.Moments.Euler.second_product\t+Lp.Moments.Euler.second_strict\t+Lp.Moments.Euler.series_closed\t+Lp.Moments.Euler.uniform_open\t+Lp.Moments.endpoints\t+Lp.Moments.log_rate_strict\t+Lp.Moments.log_strict\t+Lp.Moments.theta_strict\t+Lp.Numerical.A_bounds\t+Lp.Numerical.Bn\t+Lp.Numerical.Bn_at_crossing\t+Lp.Numerical.Bn_sign\t+Lp.Numerical.BoundsConclusion\t+Lp.Numerical.Bp\t+Lp.Numerical.C_p10\t+Lp.Numerical.C_sq\t-Lp.Numerical.D_step\t+Lp.Numerical.H_slope\t+Lp.Numerical.R_logGamma_second\t+Lp.Numerical.R_second_step\t+Lp.Numerical.T\t+Lp.Numerical.T_U\t+Lp.Numerical.W_at0\t+Lp.Numerical.W_at1\t+Lp.Numerical.W_interval\t+Lp.Numerical.W_sq\t+Lp.Numerical.appendix\t+Lp.Numerical.artanh_log\t+Lp.Numerical.artanh_one_third\t+Lp.Numerical.check_m\t+Lp.Numerical.check_power\t+Lp.Numerical.cor_bounds\t+Lp.Numerical.delta_bounds_convex\t+Lp.Numerical.delta_nonneg\t+Lp.Numerical.delta_pos_of_convex\t+Lp.Numerical.delta_square\t+Lp.Numerical.delta_upper\t+Lp.Numerical.error_bounds_full\t+Lp.Numerical.euler_psi\t+Lp.Numerical.euler_second\t+Lp.Numerical.exp_at\t+Lp.Numerical.exp_fifth\t+Lp.Numerical.gapD_pair\t+Lp.Numerical.high_at_crossing\t+Lp.Numerical.limit_interval\t-Lp.Numerical.locate_dimension\t-Lp.Numerical.locate_dimension_four\t+Lp.Numerical.log_bounds\t+Lp.Numerical.log_m_bounds\t+Lp.Numerical.lowdiag\t+Lp.Numerical.manuscript_log2\t+Lp.Numerical.manuscript_pi\t+Lp.Numerical.numerical_log_range\t+Lp.Numerical.second_telescope\t-Lp.Numerical.sharpComparison_of\t+Lp.Numerical.shifted_ratio\t+Lp.Numerical.sixth\t+Lp.Numerical.telescopeU\t+Lp.Numerical.ten\t+Lp.Numerical.theta_eq\t+Lp.Numerical.theta_p10_strict\t+Lp.Orbit\t+Lp.Orbit.volume_eq\t+Lp.Overlap.Dplus_identity\t+Lp.Overlap.J\t+Lp.Overlap.K_pos\t+Lp.Overlap.LStar\t+Lp.Overlap.L_decr\t+Lp.Overlap.L_strict_left\t-Lp.Overlap.LocalPhi.coord_inverse\t+Lp.Overlap.LocalPhi.factor_origin\t+Lp.Overlap.M\t+Lp.Overlap.M_strict\t+Lp.Overlap.M_unit_deriv\t+Lp.Overlap.M_unit_identity\t+Lp.Overlap.M_unit_log\t+Lp.Overlap.Manuscript.K_deriv\t+Lp.Overlap.Manuscript.L_absolute\t+Lp.Overlap.Manuscript.L_hasDerivAt_one\t+Lp.Overlap.Manuscript.L_odd_factor\t+Lp.Overlap.Manuscript.L_odd_inverse\t+Lp.Overlap.Manuscript.M_extension\t+Lp.Overlap.Manuscript.N_AC\t+Lp.Overlap.Manuscript.N_absolute\t+Lp.Overlap.Manuscript.N_deriv\t+Lp.Overlap.Manuscript.Q_density\t+Lp.Overlap.Manuscript.Q_density_scaled\t+Lp.Overlap.Manuscript.Q_log_derivative\t+Lp.Overlap.Manuscript.Q_lt_W\t+Lp.Overlap.Manuscript.Q_lt_middle\t+Lp.Overlap.Manuscript.Q_negative_of_T_le\t+Lp.Overlap.Manuscript.Q_parts\t+Lp.Overlap.Manuscript.Q_pos_unit\t+Lp.Overlap.Manuscript.Q_upper\t+Lp.Overlap.Manuscript.U_absolute\t+Lp.Overlap.Manuscript.U_compare\t+Lp.Overlap.Manuscript.U_cont_pos\t+Lp.Overlap.Manuscript.U_deriv\t+Lp.Overlap.Manuscript.U_deriv_ae_Ioc\t+Lp.Overlap.Manuscript.U_expectations_ae\t+Lp.Overlap.Manuscript.U_global\t+Lp.Overlap.Manuscript.U_recovers\t+Lp.Overlap.Manuscript.U_tonelli\t+Lp.Overlap.Manuscript.V_calculus\t+Lp.Overlap.Manuscript.V_compare\t+Lp.Overlap.Manuscript.V_deriv\t+Lp.Overlap.Manuscript.WQ_positive\t+Lp.Overlap.Manuscript.WQ_positive_unit\t+Lp.Overlap.Manuscript.W_deriv\t+Lp.Overlap.Manuscript.W_expansion\t+Lp.Overlap.Manuscript.W_untruncated\t+Lp.Overlap.Manuscript.X_derivative\t+Lp.Overlap.Manuscript.Y_analytic\t+Lp.Overlap.Manuscript.Y_equation\t+Lp.Overlap.Manuscript.Y_lt\t+Lp.Overlap.Manuscript.Y_pos\t+Lp.Overlap.Manuscript.Y_series\t+Lp.Overlap.Manuscript.Y_zero\t+Lp.Overlap.Manuscript.Yflow\t+Lp.Overlap.Manuscript.ac_parts_interval\t+Lp.Overlap.Manuscript.arcThree_second_h\t+Lp.Overlap.Manuscript.assemble\t+Lp.Overlap.Manuscript.beta_comparison\t-Lp.Overlap.Manuscript.boundary_deriv\t+Lp.Overlap.Manuscript.boundary_zero\t+Lp.Overlap.Manuscript.branches_C1\t+Lp.Overlap.Manuscript.branches_absolute\t+Lp.Overlap.Manuscript.contact\t+Lp.Overlap.Manuscript.critical\t+Lp.Overlap.Manuscript.criticalInputs\t+Lp.Overlap.Manuscript.critical_difference\t+Lp.Overlap.Manuscript.crossings\t+Lp.Overlap.Manuscript.curvature_proved\t+Lp.Overlap.Manuscript.delta_between_limits\t+Lp.Overlap.Manuscript.delta_coefficient\t+Lp.Overlap.Manuscript.delta_endpoints\t+Lp.Overlap.Manuscript.delta_even_series\t+Lp.Overlap.Manuscript.delta_limit_exact\t+Lp.Overlap.Manuscript.delta_local_increment\t+Lp.Overlap.Manuscript.delta_strictMono\t+Lp.Overlap.Manuscript.density_moments\t+Lp.Overlap.Manuscript.density_psi\t+Lp.Overlap.Manuscript.dilate_M\t+Lp.Overlap.Manuscript.dilate_N\t+Lp.Overlap.Manuscript.dilate_N_before\t+Lp.Overlap.Manuscript.dot_Y_raw\t+Lp.Overlap.Manuscript.dot_coordinates\t+Lp.Overlap.Manuscript.dot_stretch\t+Lp.Overlap.Manuscript.endpoint_slopes\t+Lp.Overlap.Manuscript.energy_identity\t+Lp.Overlap.Manuscript.energy_scale\t+Lp.Overlap.Manuscript.enhanced_at\t+Lp.Overlap.Manuscript.enhanced_deriv\t+Lp.Overlap.Manuscript.enhanced_log_chain\t+Lp.Overlap.Manuscript.enhanced_log_deriv\t+Lp.Overlap.Manuscript.enhanced_lt\t+Lp.Overlap.Manuscript.forward_inside\t+Lp.Overlap.Manuscript.fourth_moment\t+Lp.Overlap.Manuscript.fullLoss_normalize\t+Lp.Overlap.Manuscript.gamma_evaluation\t+Lp.Overlap.Manuscript.h_gamma\t+Lp.Overlap.Manuscript.h_prime\t+Lp.Overlap.Manuscript.h_second\t+Lp.Overlap.Manuscript.h_second_zero\t+Lp.Overlap.Manuscript.harmonic_mean\t+Lp.Overlap.Manuscript.integralK_smooth\t+Lp.Overlap.Manuscript.k_integrable\t+Lp.Overlap.Manuscript.kernel_convex\t+Lp.Overlap.Manuscript.lambda_density\t+Lp.Overlap.Manuscript.lambda_h\t+Lp.Overlap.Manuscript.leftExtension_one\t+Lp.Overlap.Manuscript.logM\t+Lp.Overlap.Manuscript.log_dilation\t+Lp.Overlap.Manuscript.log_dilation_incr\t+Lp.Overlap.Manuscript.log_dilation_sign\t+Lp.Overlap.Manuscript.log_reciprocal_decr\t+Lp.Overlap.Manuscript.log_reciprocal_sign\t+Lp.Overlap.Manuscript.loss_int_deriv\t+Lp.Overlap.Manuscript.mean_gap\t+Lp.Overlap.Manuscript.minus_series_order\t+Lp.Overlap.Manuscript.moment_strict\t+Lp.Overlap.Manuscript.negAverage_parts\t+Lp.Overlap.Manuscript.negNSlope_integrable\t+Lp.Overlap.Manuscript.negNSlope_scale\t+Lp.Overlap.Manuscript.num_mass\t+Lp.Overlap.Manuscript.num_pos\t+Lp.Overlap.Manuscript.oddL\t+Lp.Overlap.Manuscript.overlap_curvature\t+Lp.Overlap.Manuscript.phi_Y\t+Lp.Overlap.Manuscript.phi_deriv_strict\t+Lp.Overlap.Manuscript.phi_from_delta\t+Lp.Overlap.Manuscript.phi_full_exact\t+Lp.Overlap.Manuscript.phi_mono\t+Lp.Overlap.Manuscript.phi_slope_from_Y\t+Lp.Overlap.Manuscript.phi_sub_anti\t+Lp.Overlap.Manuscript.phi_tangent\t+Lp.Overlap.Manuscript.psi_convex\t+Lp.Overlap.Manuscript.psi_integral\t+Lp.Overlap.Manuscript.ratio\t+Lp.Overlap.Manuscript.ratio_ends\t+Lp.Overlap.Manuscript.ratio_monotone\t+Lp.Overlap.Manuscript.raw_absolute\t+Lp.Overlap.Manuscript.raw_bounds\t+Lp.Overlap.Manuscript.raw_parts\t+Lp.Overlap.Manuscript.reference_moments\t+Lp.Overlap.Manuscript.reference_psi\t+Lp.Overlap.Manuscript.regularSlope_cont\t+Lp.Overlap.Manuscript.right_strict\t+Lp.Overlap.Manuscript.scaleDerivative\t+Lp.Overlap.Manuscript.scaled_L_derivative\t+Lp.Overlap.Manuscript.scaled_bounds\t+Lp.Overlap.Manuscript.second_moment_direct\t+Lp.Overlap.Manuscript.signed_moments\t+Lp.Overlap.Manuscript.signed_psi\t+Lp.Overlap.Manuscript.star_Y\t+Lp.Overlap.Manuscript.stretch_series_order\t+Lp.Overlap.Manuscript.strict_gap\t+Lp.Overlap.Manuscript.trunc_ratio_deriv\t+Lp.Overlap.Manuscript.trunc_ratio_uniform\t+Lp.Overlap.Manuscript.twice_differentiable\t+Lp.Overlap.Manuscript.u_from_absolute\t+Lp.Overlap.Manuscript.unconditionalOverlapData\t+Lp.Overlap.Manuscript.wStar_strict_lower\t+Lp.Overlap.Manuscript.wStar_strict_sharp\t+Lp.Overlap.Manuscript.w_decreasing\t+Lp.Overlap.Manuscript.w_positive\t+Lp.Overlap.Manuscript.weight_decr_strict\t+Lp.Overlap.Manuscript.weighted\t+Lp.Overlap.Manuscript.weighted_cauchy_schwarz\t+Lp.Overlap.Manuscript.wtwo_curvature\t+Lp.Overlap.Manuscript.xi_fifth\t+Lp.Overlap.Manuscript.xi_radial\t+Lp.Overlap.NM_decr\t+Lp.Overlap.NM_identity\t+Lp.Overlap.Phi\t+Lp.Overlap.QIdentities.estimate\t+Lp.Overlap.Q_estimate\t+Lp.Overlap.U\t+Lp.Overlap.U_cont\t+Lp.Overlap.U_pos\t+Lp.Overlap.U_vanish\t+Lp.Overlap.V\t-Lp.Overlap.V_cont\t+Lp.Overlap.V_continuous\t+Lp.Overlap.V_pos\t+Lp.Overlap.V_positive\t+Lp.Overlap.V_weight_integrable\t+Lp.Overlap.W_bounds\t+Lp.Overlap.analytic_inverse_exists\t+Lp.Overlap.analytic_odd_factor\t+Lp.Overlap.average_M\t+Lp.Overlap.average_N\t+Lp.Overlap.avg_deriv\t+Lp.Overlap.avg_parts\t+Lp.Overlap.beta_averages\t+Lp.Overlap.beta_drop_bound\t+Lp.Overlap.beta_first\t+Lp.Overlap.beta_gap\t+Lp.Overlap.beta_mass\t+Lp.Overlap.beta_rec\t+Lp.Overlap.cCoef_id\t+Lp.Overlap.chord_pow\t+Lp.Overlap.coef_range\t+Lp.Overlap.combine_terms\t+Lp.Overlap.common_bounded\t+Lp.Overlap.condition_third\t+Lp.Overlap.delta_deriv\t+Lp.Overlap.delta_one\t+Lp.Overlap.delta_range\t+Lp.Overlap.diff_convex\t+Lp.Overlap.diff_identity\t+Lp.Overlap.diff_slope\t+Lp.Overlap.edge_bound\t+Lp.Overlap.exp_moment\t+Lp.Overlap.first_moment_coeff\t+Lp.Overlap.fold_U\t+Lp.Overlap.fold_V\t+Lp.Overlap.fullLoss\t+Lp.Overlap.gain_lower\t+Lp.Overlap.gap_gt\t+Lp.Overlap.h_bound\t+Lp.Overlap.h_deriv_bound\t+Lp.Overlap.h_pair\t+Lp.Overlap.h_zero\t+Lp.Overlap.j\t+Lp.Overlap.lower\t+Lp.Overlap.middle_facts\t+Lp.Overlap.minus_at_zero\t+Lp.Overlap.minus_ode\t+Lp.Overlap.mixedSlope_anti\t+Lp.Overlap.moment_endpoint\t+Lp.Overlap.moment_trend\t+Lp.Overlap.normalized_avg\t+Lp.Overlap.numerator_eq\t+Lp.Overlap.phi0_lower\t+Lp.Overlap.phi_delta_identity\t+Lp.Overlap.power_drop\t+Lp.Overlap.prefactor\t+Lp.Overlap.prefactor_smooth\t+Lp.Overlap.primitiveQ_deriv\t+Lp.Overlap.qTerm_bound\t+Lp.Overlap.ratio_common\t+Lp.Overlap.ratio_sub\t+Lp.Overlap.raw_to_U\t+Lp.Overlap.raw_to_V\t+Lp.Overlap.residue_integral\t+Lp.Overlap.response_strict\t+Lp.Overlap.scaled_delta\t+Lp.Overlap.slope0_id\t+Lp.Overlap.slope_identity\t+Lp.Overlap.slope_nonpos\t+Lp.Overlap.slope_pos\t+Lp.Overlap.star_mono\t+Lp.Overlap.stretch_deriv\t+Lp.Overlap.stretch_transform\t+Lp.Overlap.tangent_L\t+Lp.Overlap.tangent_parts\t+Lp.Overlap.three_formula\t+Lp.Overlap.three_raw\t+Lp.Overlap.threshold_range\t+Lp.Overlap.truncArg\t+Lp.Overlap.truncRatio\t+Lp.Overlap.trunc_bounds\t+Lp.Overlap.trunc_delta\t+Lp.Overlap.trunc_delta_fraction\t+Lp.Overlap.trunc_phi_comparison\t+Lp.Overlap.upper\t+Lp.Overlap.vTerm_deriv\t+Lp.Overlap.vanish\t+Lp.Overlap.w\t+Lp.Overlap.wStar_formula\t+Lp.PairKernel.Profile.on_segment\t+Lp.PairKernel.Profile.ordered\t+Lp.PairKernel.Profile.strict\t-Lp.PairKernel.Profile.weak\t+Lp.PairKernel.StrictProfile.compare\t+Lp.PairKernel.gain\t+Lp.PairOverlap.endpoint_sums\t+Lp.PairOverlap.energy_edge\t+Lp.PairOverlap.energy_min\t+Lp.PairOverlap.energy_value\t+Lp.PairOverlap.geometric_integrals\t+Lp.PairOverlap.hi_spec\t+Lp.PairOverlap.layer_branches\t+Lp.PairOverlap.layer_coords\t+Lp.PairOverlap.layer_empty\t+Lp.PairOverlap.layer_eq\t+Lp.PairOverlap.layer_identification\t+Lp.PairOverlap.layer_integrals\t+Lp.PairOverlap.layer_out\t+Lp.PairOverlap.layer_scale\t+Lp.PairOverlap.layer_unit\t+Lp.PairOverlap.lo_sign\t+Lp.PairOverlap.pair\t+Lp.PairOverlap.pair_deriv\t+Lp.PairOverlap.pair_deriv_layers\t+Lp.PairOverlap.pair_layers\t+Lp.PairOverlap.pair_spec\t+Lp.Planar.diag_length\t+Lp.Planar.gauge_strict\t+Lp.Planar.length\t+Lp.Planar.planar_iff\t+Lp.Planar.sharp_length\t+Lp.Planar.unit_line_volume\t+Lp.RadialData.positive\t+Lp.SavedComparison.toCrossing\t+Lp.Space.Joint.absorb\t+Lp.Space.Joint.joint_analytic\t+Lp.Space.Joint.origin_profile\t+Lp.Space.Joint.pair_eq_integral\t+Lp.Space.Joint.pair_int\t+Lp.Space.Joint.pair_origin_pos\t+Lp.Space.Joint.pair_ray_analytic\t+Lp.Space.Joint.pair_transform\t+Lp.Space.Joint.strict_from_joint\t+Lp.Space.RadialRemainder\t+Lp.Space.RadialRemainder.rotational\t+Lp.Space.RotationInvariant.spherical\t+Lp.Space.average_list_marginal\t+Lp.Space.balanced_physical\t+Lp.Space.ball_average_tendsto\t+Lp.Space.ball_shrink\t+Lp.Space.ball_weak\t+Lp.Space.block_law\t+Lp.Space.blocks\t+Lp.Space.blocks_permuted\t+Lp.Space.derivative_by_radius\t+Lp.Space.diagonal_test_convex\t+Lp.Space.displaced_partial\t+Lp.Space.displaced_tail\t+Lp.Space.eq_of_densityLaw\t+Lp.Space.erase_spatial_zeros\t+Lp.Space.etaDensity\t+Lp.Space.eta_average\t+Lp.Space.eta_bound\t+Lp.Space.eta_law\t+Lp.Space.eta_valid\t+Lp.Space.exact_diagonal\t+Lp.Space.exact_radial\t+Lp.Space.falling_append\t+Lp.Space.fixed_product\t+Lp.Space.fixed_profile\t+Lp.Space.groupLaw\t+Lp.Space.groupLaw_eq\t+Lp.Space.integral_average\t+Lp.Space.law_beta\t+Lp.Space.listLaw_append\t+Lp.Space.listLaw_perm\t+Lp.Space.marginalConstant\t+Lp.Space.marginal_second\t+Lp.Space.normalized_scale\t+Lp.Space.pair_as_eta\t+Lp.Space.pair_origin_bound\t+Lp.Space.pair_origin_decay\t+Lp.Space.path_density_chain\t+Lp.Space.path_normalized\t+Lp.Space.physical_comparison\t+Lp.Space.physical_width_derivative\t+Lp.Space.physical_width_lower\t+Lp.Space.physical_width_path\t+Lp.Space.physical_width_value\t+Lp.Space.plane_mass\t+Lp.Space.prim_diff\t+Lp.Space.projection_radius\t+Lp.Space.radius_average\t+Lp.Space.radius_beta\t+Lp.Space.radius_derivative\t+Lp.Space.radius_gamma\t+Lp.Space.reflection_conv\t+Lp.Space.root_marginal_from_radial\t+Lp.Space.rotation_transitive\t+Lp.Space.secondMoment_integrable\t+Lp.Space.second_from_radial\t+Lp.Space.smooth_density_profile\t+Lp.Space.smooth_to_uniform\t+Lp.Space.spatial_mass_pos\t+Lp.Space.spatial_probability\t+Lp.Space.spatial_weak\t+Lp.Space.spatial_weak_limit\t+Lp.Space.split_spatial\t+Lp.Space.split_tail\t+Lp.Space.square_test\t+Lp.Space.strict_marginal_of_radial\t+Lp.Space.sumDensity_law\t+Lp.Space.sumDensity_law_any\t+Lp.Space.sumDensity_marginal\t+Lp.Space.sumDensity_origin\t+Lp.Space.sumDensity_valid\t+Lp.Space.superlevel_compare\t+Lp.Space.vector_formula\t+Lp.Split\t+Lp.Triangle\t+Lp.Triangle.of_equal\t+Lp.Triple.block_minimum\t+Lp.Triple.box_curvature\t+Lp.Triple.box_tail\t+Lp.Triple.box_to_slice\t+Lp.Triple.capped_simplex\t+Lp.Triple.capped_slice\t+Lp.Triple.closed_pair\t+Lp.Triple.closed_width_tail\t+Lp.Triple.kd_deriv\t+Lp.Triple.kd_lip\t+Lp.Triple.kd_zero\t+Lp.Triple.pair_boxes\t+Lp.Triple.phase\t+Lp.Triple.phase_minimum\t+Lp.Triple.phase_minimum_exact\t+Lp.Triple.phase_ratio\t+Lp.Triple.phase_ratio_strict\t+Lp.Triple.point_half_integral\t+Lp.Triple.point_pos\t+Lp.Triple.positive_variation\t+Lp.Triple.primitive\t+Lp.Triple.ratioCoeff\t+Lp.Triple.ratio_deriv\t+Lp.Triple.slice_inclusion_exclusion\t+Lp.Triple.sumDensity\t+Lp.Triple.sum_density\t+Lp.Triple.sum_strict\t+Lp.Triple.tested_sum\t+Lp.Triple.three_curvature\t+Lp.Triple.tripleBox_integral\t+Lp.Triple.tripleBox_slope\t+Lp.Triple.triple_formula\t+Lp.Triple.triple_formula_all\t+Lp.Triple.velocity_by_layers\t+Lp.Triple.velocity_strict\t+Lp.Triple.weighted_phi\t+Lp.Triple.weighted_phi_chain\t+Lp.TwoClasses.A\t+Lp.TwoClasses.arc_inc_normalized\t+Lp.TwoClasses.arc_inc_onset\t+Lp.TwoClasses.average_right\t+Lp.TwoClasses.increasing_many\t+Lp.TwoClasses.normal_unit\t+Lp.TwoClasses.positive_many\t+Lp.TwoClasses.speed\t+Lp.TwoClasses.speed_positive\t+Lp.TwoClasses.speed_right\t+Lp.TwoClasses.two_arc\t+Lp.TwoClasses.velocity\t+Lp.TwoClasses.velocity_sum\t+Lp.W\t+Lp.W_two_eq\t+Lp.Width.BoundedShape.boundW\t+Lp.Width.BoundedShape.boundZ\t+Lp.Width.BoundedShape.expMotion_bound\t+Lp.Width.BoundedShape.expWidths_deriv\t+Lp.Width.BoundedShape.sharpW\t+Lp.Width.BoundedShape.sharpZ\t+Lp.Width.BoundedShape.slopeNorm\t+Lp.Width.BoundedShape.varies\t+Lp.Width.BoundedShape.widthPath_deriv\t+Lp.Width.BoundedShape.widthPath_scaled\t+Lp.Width.ConditionalCoordinate.density\t+Lp.Width.ConditionalCoordinate.independent\t+Lp.Width.ConditionalCoordinate.joint\t+Lp.Width.ConditionalCoordinate.mean\t+Lp.Width.H\t+Lp.Width.OrderedKernel.box_derivative_closed\t+Lp.Width.OrderedKernel.box_inside\t+Lp.Width.OrderedKernel.box_outside\t+Lp.Width.OrderedKernel.initial\t+Lp.Width.OrderedKernel.positive_to_width\t+Lp.Width.QOrder\t+Lp.Width.Smooth2.q_box\t+Lp.Width.area_derivative\t+Lp.Width.area_preserving\t+Lp.Width.bar\t+Lp.Width.barExt_anti\t+Lp.Width.barExt_cont\t+Lp.Width.barExt_left\t+Lp.Width.barExt_mass\t+Lp.Width.barExt_separation\t+Lp.Width.bar_anti\t+Lp.Width.bar_left_limit\t+Lp.Width.bar_plateau\t+Lp.Width.bar_right_limit\t+Lp.Width.bar_root\t+Lp.Width.commonWidths\t+Lp.Width.conditionalMean\t+Lp.Width.conditionalMean_nonnegative\t+Lp.Width.conditionalMean_ratio\t+Lp.Width.contribution_bound\t+Lp.Width.coord_expectation\t+Lp.Width.coord_joint\t+Lp.Width.densityMean_ratio\t+Lp.Width.density_coordinate_nonneg\t+Lp.Width.double_integral_barExt\t+Lp.Width.exchange_preserves\t+Lp.Width.exchanged\t+Lp.Width.exchanged_bound\t+Lp.Width.exchanged_eq\t+Lp.Width.extra_widthMean\t+Lp.Width.factorMass\t+Lp.Width.factor_anti\t+Lp.Width.factor_strict\t+Lp.Width.folded_halfline\t+Lp.Width.hasDeriv_box\t+Lp.Width.hasDeriv_originH\t+Lp.Width.initial_order\t+Lp.Width.intervalKernel_eq\t+Lp.Width.interval_sum_kernel\t+Lp.Width.kernel_of_base\t+Lp.Width.law_change\t+Lp.Width.law_moment\t+Lp.Width.law_moments\t+Lp.Width.law_scale\t+Lp.Width.loss_exchange\t+Lp.Width.marginalPsi_value\t+Lp.Width.marginal_eq\t+Lp.Width.mass_pos\t+Lp.Width.motion\t+Lp.Width.numerator_nonnegative\t+Lp.Width.originH\t+Lp.Width.originH_one\t+Lp.Width.originH_pair\t+Lp.Width.originH_perm\t+Lp.Width.originH_rectangle\t+Lp.Width.pair_motion\t+Lp.Width.partW_neg_dominates\t+Lp.Width.plain_integral\t+Lp.Width.psi_compare\t+Lp.Width.psi_zero\t+Lp.Width.q_factor\t+Lp.Width.q_identities\t+Lp.Width.q_translated\t+Lp.Width.radialMarginal_integrable\t+Lp.Width.radial_bounded\t+Lp.Width.radial_largest\t+Lp.Width.radial_order\t+Lp.Width.radial_partial_nonneg\t+Lp.Width.radial_partial_pos\t+Lp.Width.radial_recur\t+Lp.Width.ratio_anti\t+Lp.Width.regular_coordinate\t+Lp.Width.residual_nonnegative\t+Lp.Width.separation_choice\t+Lp.Width.signedWidth_eq\t+Lp.Width.signedWidth_mean_difference\t+Lp.Width.signed_integral\t+Lp.Width.strip_geometry\t+Lp.Width.sum_all_conditionalMeans\t+Lp.Width.sum_conditionalMean_eq\t+Lp.Width.sum_trial_mass\t+Lp.Width.sum_widthMean_le\t+Lp.Width.sum_widthMean_mul_le\t+Lp.Width.tail_ratio\t+Lp.Width.totalWidth_box\t+Lp.Width.totalWidth_pos\t+Lp.Width.translated_eq\t+Lp.Width.trap\t+Lp.Width.trap_log_concave\t+Lp.Width.trap_ratio\t+Lp.Width.trapezoid_fold\t+Lp.Width.trapezoid_weighted\t+Lp.Width.trial_joint\t+Lp.Width.trial_sum\t+Lp.Width.two_width_inequality\t+Lp.Width.two_width_integral\t+Lp.Width.two_widths\t+Lp.Width.two_widths_psi\t+Lp.Width.two_widths_transfer\t+Lp.Width.widthLambda\t+Lp.Width.widthMean\t+Lp.Width.width_density_unit\t+Lp.Width.width_derivatives\t+Lp.Width.width_integral_bound\t+Lp.Width.width_transfer\t+Lp.Width.widthintegral\t+Lp.Width.widthintegral_lower\t+Lp.all_bounded\t+Lp.arc\t+Lp.arcM_inj\t+Lp.arcParameter_cont\t+Lp.arc_bound_exact\t+Lp.arc_by_dimension\t+Lp.arc_height\t+Lp.average_normalized\t+Lp.balance\t+Lp.balance_level\t+Lp.balance_norm\t+Lp.ballP\t+Lp.classification\t+Lp.coordinate_balancing\t+Lp.diag\t+Lp.diagonal_normalized\t+Lp.diagonal_sign\t+Lp.endpoint_only\t+Lp.exists_thresholds\t+Lp.first_lobe_fourier\t+Lp.fourier_tail_limit\t+Lp.level\t+Lp.level_compact\t+Lp.level_lower\t+Lp.levels_from_equal\t+Lp.local_area_iff\t+Lp.local_equal\t+Lp.local_on_arc\t+Lp.log_deriv_proved\t+Lp.manuscript_crossing\t+Lp.maxPair\t+Lp.maxPair_level\t+Lp.maximum_among_local\t+Lp.normalized_diagonal_value\t-Lp.normalized_pair\t-Lp.original_complete\t+Lp.padding\t+Lp.pair_explicit\t+Lp.pair_origin_exact\t-Lp.pair_volume\t+Lp.parameter_unique\t+Lp.planar_pair\t+Lp.plane\t+Lp.projection_dominates\t-Lp.projection_equal_iff\t+Lp.rest\t+Lp.sectionVol\t-Lp.shape_global\t+Lp.shape_on_level\t+Lp.shape_on_level_normalized\t-Lp.shape_on_level_proved\t-Lp.signcondition\t+Lp.sphere_global_iff\t+Lp.sphere_local_iff\t+Lp.split_prefix\t+Lp.thresholds_proved\t+Lp.wn\t+Lp.wtwo\t+_private.ArcLaplace.0.Lp.Arc.Fourier.A_estimate\t+_private.ArcLaplace.0.Lp.Arc.Fourier.J_estimate\t+_private.ArcLaplace.0.Lp.Arc.Fourier.coeff_estimate\t+_private.ArcMain.0.Lp.Arc.Fourier.pot_le\t+_private.ArcTail.0.Lp.Arc.Fourier.comparison_error\t+_private.ArcTail.0.Lp.Arc.Fourier.decay_step\t+_private.ArcTail.0.Lp.Arc.Fourier.envelope_pow\t+_private.ArcTail.0.Lp.Arc.Fourier.first_error\t+_private.ArcTail.0.Lp.Arc.Fourier.invWeight_bound\t+_private.ArcTail.0.Lp.Arc.Fourier.second_error\t+_private.ArcTail.0.Lp.Arc.Fourier.two_error\t+_private.ArcTail.0.Lp.Arc.Fourier.two_estimate\t+_private.ArcTail.0.Lp.Arc.Fourier.two_residual\t+_private.ArcTail.0.Lp.Arc.Fourier.two_weight\t+_private.BoundaryLaw.0.Lp.Arc.Fourier.compare_exp\t+_private.BoundaryLaw.0.Lp.Arc.Fourier.cross_log\t+_private.DiagonalExpansion.0.Lp.Appendix.tail_error\t+_private.DiagonalHazard.0.Lp.Arc.Fourier.mix_centered\t+_private.DiagonalHazard.0.Lp.Arc.Fourier.poly_compare\t+_private.DiagonalLayer.0.Lp.Arc.Fourier.cubic_algebra\t+_private.DiagonalLayer.0.Lp.Arc.Fourier.rat_bound\t+_private.DiagonalLayer.0.Lp.Arc.Fourier.rat_estimate\t+_private.DiagonalLayer.0.Lp.Arc.Fourier.rat_speed\t+_private.ExactMeans.0.Lp.Arc.Fourier.Scale.convex_power_neg\t+_private.ExactSign.0.Lp.Arc.least_of_critical\t+_private.ExactSign.0.Lp.Arc.strict_minimum_excludes_max\t+_private.ExponentialLaw.0.Lp.Arc.Fourier.decay_gap\t+_private.ExponentialLaw.0.Lp.Arc.Fourier.exp_aux\t+_private.FirstZero.0.Lp.Arc.Fourier.LobeFamily.FirstContact.nonpositive\t+_private.LobeFoundation.0.Lp.Arc.Fourier.LobeFamily.FirstContact.first_positive\t+_private.LobeFoundation.0.Lp.Arc.Fourier.LobeFamily.FirstContact.h₁_zero\t+_private.ManuscriptEnvelope.0.Lp.Arc.Fourier.chi_envelope\t+_private.MaximalSections.0.Lp.single_crossing\t+_private.MomentWindow.0.Lp.Arc.Fourier.energy_order\t+_private.QOrder.0.Lp.Width.sort_widths\t+_private.QuadraticLobe.0.Lp.Arc.Fourier.Quadratic.sqplus_deriv\t+_private.QuadraticRates.0.Lp.Arc.Fourier.Quadratic.curvature_tangent\t+_private.RadialBeta.0.Lp.Mixing.joint_slice\t+_private.Restore4Log.0.Lp.Arc.Fourier.TailFactor.factorial_sinh\t+_private.Restore4Log.0.Lp.Arc.Fourier.TailFactor.fourth_lt_exp\t+_private.Restore4Mirror.0.Lp.Arc.Fourier.jet_nonnegative\t+_private.Restore4Mirror.0.Lp.Arc.Fourier.mid_taylor\t+_private.Restore4Peak.0.Lp.Arc.Fourier.D_ge_min\t+_private.Restore4Peak.0.Lp.Arc.Fourier.H_strict_anti\t+_private.Restore4Peak.0.Lp.Arc.Fourier.after_min\t+_private.Restore4Peak.0.Lp.Arc.Fourier.cap\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.Scale.Equation.tangent\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.Wronskian_deriv\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.first_eq\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.residual_nonneg\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.second_eq\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.slopeResidual_nonneg\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.slopeW_deriv\t+_private.Restore4Sturm.0.Lp.Arc.Fourier.wronskian_mono\t+_private.Restore5Parts.0.Lp.Overlap.Manuscript.parts_limit\t+_private.S4Products.0.Lp.Arc.Fourier.LobeFamily.H₀_dilate\t+_private.ScaleEdge.0.Lp.Arc.Fourier.Scale.edge_zero\t+_private.TailPair.0.Lp.Arc.Fourier.PairWindow.integral\t+_private.TailPair.0.Lp.Arc.Fourier.PairWindow.lower\t+_private.TailPair.0.Lp.Arc.Fourier.PairWindow.pair\t+_private.TailPair.0.Lp.Arc.Fourier.flux_bound\t+_private.TailPair.0.Lp.Arc.Fourier.pair_exponential\t+_private.TripleConvex.0.Lp.Triple.curvature_DCT\t+_private.TripleConvex.0.Lp.Triple.three_layers\t+_private.TripleConvex.0.Lp.Triple.widths_regular\t+_private.UniformEnvelope.0.Lp.Arc.Fourier.split_integral\t+_private.WidthIntegral.0.Lp.Width.strip_affine\t+_private.ZeroMoments.0.Lp.Diagonal.dg_from_log\nLp.parameter_unique\t+Lp.arc_height\nLp.planar_pair\t+Lp.Planar.sharp_length\nLp.shape_on_level\t+Lp.local_area_iff\nLp.sphere_global_iff\t+Lp.maximum_among_local\t+Lp.sphere_local_iff\nLp.thresholds_proved\t+Lp.manuscript_crossing\n_private.ArcTail.0.Lp.Arc.Fourier.comparison_error\t+Lp.Arc.Fourier.tail_ratio_integral\n_private.ArcTail.0.Lp.Arc.Fourier.two_error\t+Lp.Arc.Fourier.tail_after_first_piece\n_private.BoundaryLaw.0.Lp.Arc.Fourier.compare_exp\t+Lp.Arc.Fourier.density_tail_order\n_private.ChordCurvature.0.Lp.Arc.Fourier.slopeRate_bound_closed\t+Lp.Arc.Fourier.LobeFamily.Shape.doubled_bound\n_private.TailPair.0.Lp.Arc.Fourier.flux_bound\t+Lp.Arc.Fourier.reverse_chebyshev_integral"
  let mut project : NameSet := {}
  for (_,nm) in lookup.toList do
    project := project.insert nm
  let mut pass := 0
  let mut forbidden := 0
  for row in constraints.splitOn "\n" do
    let root :: rest := row.splitOn "\t" | throwError "invalid root"
    let some r := lookup[root]? | throwError "entry not found {root}"
    let mut seen : NameSet := {}
    let mut pending := #[r]
    while !pending.isEmpty do
      let c := pending.back!
      pending := pending.pop
      if seen.contains c then continue
      seen := seen.insert c
      let some ci := env.checked.get.find? c | continue
      let some proof := ci.value? | continue
      for y in proof.getUsedConstants do
        if project.contains y && !seen.contains y then
          pending := pending.push y
    for t in rest do
      let want := t.startsWith "+"
      let name := t.drop 1
      let some d := lookup[name]? | throwError "unknown target {name}"
      unless (seen.contains d) == want do
        throwError "dependency check failed {root} {t}"
      if want then pass := pass + 1 else forbidden := forbidden + 1
  logInfo m!"CHECKED ROUTES required={pass} excluded={forbidden}"
  logInfo m!"AUDIT COMPLETE"

