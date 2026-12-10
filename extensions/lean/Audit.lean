import BothPapers
import DivisorMinimax
import JointResult
import ArithmeticResult
import EvenAll
import Assemble
import AdaptiveNorm
import SharpElementary
import SharpApplication
import PolarDeform
import PolarExpansion
import Aggregate
import MeshAggregate
import PolarLower
import SmallMesh
import WideAggregate
import Lean.Util.CollectAxioms

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let fresh : Array Name := #[
    `PointwiseTail,
    `RelativeTransfer,
    `BothPapers,
    `ConditionalShape,
    `IntervalLaw,
    `LinearType,
    `ListEndpoints,
    `LossIsometry,
    `RawFloor,
    `RawList,
    `StateInterval,
    `WorstState,
    `Anchored,
    `ApproxProfile,
    `BesselProxy,
    `CompactModel,
    `Discard,
    `ExplicitTail,
    `FiniteOptimum,
    `FiniteTail,
    `Midrange,
    `PaperII,
    `ProfileRates,
    `ScalarObstruction,
    `ScalarPair,
    `ShiftInvariant,
    `ShortDepth,
    `StableModel,
    `TwoEnds,
    `UnifiedResult,
    `Unread,
    `Bottleneck,
    `DivisorMinimax,
    `General,
    `Hull,
    `Information,
    `LinearBest,
    `Mask,
    `Multipliers,
    `Nested,
    `Norming,
    `Positivity,
    `Projection,
    `RowDiameter,
    `SingleRow,
    `Six,
    `Sparse,
    `SparseAccuracy,
    `WeightHull,
    `WindowRecovery,
    `Concentration,
    `Degree,
    `DesignStrict,
    `DesignTail,
    `Drift,
    `DriftOpt,
    `Escape,
    `Excursion,
    `FarCore,
    `FarFloor,
    `Fibers,
    `Floor,
    `FloorGrowth,
    `FloorTransfer,
    `GevreyCore,
    `GevreyTail,
    `JointResult,
    `Late,
    `LateLimit,
    `LogRatio,
    `Moving,
    `Ratio,
    `Recovery,
    `Rigidity,
    `SharpFloor,
    `TailDesign,
    `TailTransfer,
    `Tilt,
    `TiltDefs,
    `TiltOpt,
    `Transition,
    `UniformLog,
    `UniformPaths,
    `UniformRoot,
    `UniformTail,
    `UniversalLog,
    `UniversalRoot,
    `Window,
    `ArcEstimate,
    `ArcRecurrence,
    `ArithmeticResult,
    `Benefit,
    `BesselGamma,
    `BesselIntegral,
    `BesselLower,
    `BesselMoments,
    `BesselReplacement,
    `BesselWatson,
    `CapLarge,
    `CapOne,
    `CapPairs,
    `CapRow,
    `CharacterAverage,
    `ConcreteRows,
    `FullExponential,
    `FullNormalize,
    `FullTail,
    `GammaCoeffs,
    `GammaExpansion,
    `GammaTaylor,
    `GammaTransfer,
    `GeometricSieve,
    `GeometricWindow,
    `HalfArc,
    `HalfArcBounds,
    `IntegerArc,
    `KernelGrowth,
    `LocalizationRate,
    `LowFrame,
    `Matched,
    `PoissonWindow,
    `PolarBessel,
    `PolarLogs,
    `Prefactors,
    `PrincipalDefs,
    `PrincipalDepth,
    `PrincipalExponential,
    `PrincipalNormalization,
    `PrincipalRow,
    `ProfileEstimate,
    `ProfileExponential,
    `Retained,
    `RetainedLimit,
    `RetainedTransfer,
    `RowAssembly,
    `SaddleCoordinates,
    `SaddleFrame,
    `SaddleRatio,
    `ScaledWatson,
    `ShiftedBessel,
    `SieveAggregate,
    `SieveBound,
    `SieveFrame,
    `SieveGeometric,
    `SievePhase,
    `SievePool,
    `SignedGerm,
    `SignedMatch,
    `SignedPrincipal,
    `SignedReplace,
    `SignedTaylor,
    `SignedWatson,
    `StencilLimit,
    `SumIrregular,
    `Unconditional,
    `WatsonGamma,
    `WeightedRows,
    `WidePeriod,
    `WideRate,
    `WideRegular,
    `WideSieve,
    `WideUnique,
    `WideWeights,
    `WindowBound,
    `WindowDefs,
    `WindowEval,
    `WindowHorner,
    `WindowPolar,
    `WindowProfile,
    `WindowStability,
    `Anchor,
    `ArithmeticFamilies,
    `CapEndpoint,
    `CapRoom,
    `CorrectedExpansion,
    `CorrectionDefs,
    `CostGap,
    `CostRemainder,
    `CostToType,
    `CostUniform,
    `CountingLaw,
    `DescentBound,
    `DivisorAbsorb,
    `DivisorCost,
    `DivisorEstimate,
    `DivisorGap,
    `EffectiveDivisor,
    `FactorShape,
    `FiniteLaw,
    `FromFine,
    `PositiveBessel,
    `PositiveBound,
    `PositiveCaps,
    `PositiveCorrection,
    `PositiveStencil,
    `RawContributions,
    `Reduction,
    `RowBounds,
    `RowPoint,
    `SharpLaw,
    `StencilBound,
    `WindowExtension,
    `A002956.CoefficientHeight,
    `A002956.DeepFirst,
    `A002956.DeepPointed,
    `A002956.HeightSharpCaps,
    `A002956.HeightSharpKernel,
    `A002956.HeightSharpTransfer,
    `A002956.IndividualJet,
    `A002956.PolarGeometry,
    `A002956.ShapeNumerics,
    `A002956.ShapeStageBounds,
    `A002956.StabilizeGreedy,
    `A002956.StabilizeStage,
    `A002956.VerticalCoset,
    `A002956.VerticalPopular,
    `AdaptiveNorm,
    `Aggregate,
    `Assemble,
    `Balanced,
    `BalancedRate,
    `Band,
    `BlendError,
    `DiskDiff,
    `EvenAll,
    `EvenCancel,
    `EvenCanonical,
    `EvenLeading,
    `EvenParity,
    `EvenProfile,
    `EvenRates,
    `EvenRounded,
    `EvenRows,
    `EvenStep,
    `EvenTransfer,
    `GevreyLower,
    `MeshAggregate,
    `MeshFit,
    `MeshGerm,
    `MeshLift,
    `MeshTail,
    `PolarArc,
    `PolarCut,
    `PolarDeform,
    `PolarEnvelope,
    `PolarExpansion,
    `PolarLower,
    `PopularPairs,
    `ScaledHeight,
    `SharpApplication,
    `SharpBlend,
    `SharpBound,
    `SharpDisk,
    `SharpElementary,
    `SharpNorm,
    `SharpRow,
    `SharpSup,
    `SharpTail,
    `SharpType,
    `SmallMesh,
    `StripLift,
    `UniformPolar,
    `WideAggregate,
    `WideTail,
    `WrappedBand,
    `WrappedGeometry,
    `WrappedSums]
  let deps : Array Name := #[
    `A002956.Absorb,
    `A002956.AllColors,
    `A002956.AllColorsExplicit,
    `A002956.AllColorsODE,
    `A002956.AllColorsParity,
    `A002956.AllColorsSeries,
    `A002956.AllColorsTerms,
    `A002956.AllColorsTransfer,
    `A002956.Analytic,
    `A002956.Asymptotic,
    `A002956.Average,
    `A002956.BadRecords,
    `A002956.Band,
    `A002956.BandsArithmetic,
    `A002956.BandsConstant,
    `A002956.Basic,
    `A002956.Blocks,
    `A002956.Boundary,
    `A002956.Bridge,
    `A002956.CircleArc,
    `A002956.CircleArcChange,
    `A002956.CircleArcDefs,
    `A002956.CircleArcGaussian,
    `A002956.CircleArcPoly,
    `A002956.CircleArcTaylor,
    `A002956.CircleCoeff,
    `A002956.CircleCoeffCount,
    `A002956.CircleCoeffHalf,
    `A002956.CircleCoeffIntegral,
    `A002956.CircleCoeffMajor,
    `A002956.CircleCoeffSymm,
    `A002956.CircleCombine,
    `A002956.CircleEstimate,
    `A002956.CircleMajorIntegral,
    `A002956.CircleMinor,
    `A002956.CircleMinorAngle,
    `A002956.CircleMinorFactor,
    `A002956.CircleMinorIntegral,
    `A002956.CircleModel,
    `A002956.CircleModelBound,
    `A002956.CirclePath,
    `A002956.CirclePrimitive,
    `A002956.CircleProd,
    `A002956.CircleProdBound,
    `A002956.CircleProdHol,
    `A002956.CircleProdIntegral,
    `A002956.CircleProdKernel,
    `A002956.CircleSaddle,
    `A002956.CircleSaddleError,
    `A002956.CircleSaddleExists,
    `A002956.Classification,
    `A002956.Closure,
    `A002956.CoeffNext,
    `A002956.CoeffNextHist,
    `A002956.CoeffNextSmall,
    `A002956.Coefficient,
    `A002956.CoefficientAvoid,
    `A002956.CoefficientFixed,
    `A002956.CoefficientGrowth,
    `A002956.CoefficientLedger,
    `A002956.CoefficientOne,
    `A002956.CoefficientPoly,
    `A002956.CoefficientReach,
    `A002956.CoefficientRows,
    `A002956.CoefficientRun,
    `A002956.CoefficientStrip,
    `A002956.CoefficientTilt,
    `A002956.CoefficientTransfer,
    `A002956.Collisions,
    `A002956.ColorBridge,
    `A002956.ColoredDiff,
    `A002956.Concentration,
    `A002956.Conclusion,
    `A002956.CoreParameters,
    `A002956.CoreSieve,
    `A002956.CoreTest,
    `A002956.CoreTypes,
    `A002956.Coverage,
    `A002956.DeepBalance,
    `A002956.DeepCoefficients,
    `A002956.DeepCount,
    `A002956.DeepDifference,
    `A002956.DeepExpansion,
    `A002956.DeepLocalization,
    `A002956.DeepNewton,
    `A002956.DeepProfileOrder,
    `A002956.DeepScale,
    `A002956.DeepSieve,
    `A002956.DeepTail,
    `A002956.DeepUnique,
    `A002956.DeepUnsum,
    `A002956.DefectSeries,
    `A002956.DefectSeriesParity,
    `A002956.DefectSignCore,
    `A002956.Dense,
    `A002956.Descent,
    `A002956.Diagonal,
    `A002956.Differences,
    `A002956.Duplicate,
    `A002956.Elementary,
    `A002956.Enumeration,
    `A002956.Envelope,
    `A002956.EtaInversion,
    `A002956.EtaPoisson,
    `A002956.EtaSeries,
    `A002956.Euler,
    `A002956.FirstOrder,
    `A002956.FixedDefects,
    `A002956.Forbidden,
    `A002956.Fourier,
    `A002956.Growth,
    `A002956.IndividualAlgebra,
    `A002956.IndividualSeparation,
    `A002956.IndividualShape,
    `A002956.IndividualTaylor,
    `A002956.Kernel,
    `A002956.KernelCount,
    `A002956.KernelHistValues,
    `A002956.KernelHistogram,
    `A002956.LargePairAux,
    `A002956.LargePairLedger,
    `A002956.LargePairLedgerBase,
    `A002956.LargePairLedgerBits,
    `A002956.LargePairLedgerSplit,
    `A002956.LargePairLedgerSweep,
    `A002956.LargePairOne,
    `A002956.Layers,
    `A002956.Leading,
    `A002956.LeadingResult,
    `A002956.LiftedParts,
    `A002956.Lindemann,
    `A002956.LindemannIntegral,
    `A002956.LindemannNumeric,
    `A002956.LindemannOrbit,
    `A002956.Local,
    `A002956.Localization,
    `A002956.MainTerm,
    `A002956.Majorant,
    `A002956.MassScale,
    `A002956.Moments,
    `A002956.Near,
    `A002956.Newton,
    `A002956.NewtonSignDefs,
    `A002956.NewtonSignWeight,
    `A002956.NineConstant,
    `A002956.Occurrences,
    `A002956.OmissionSum,
    `A002956.Order,
    `A002956.Orientation,
    `A002956.Packets,
    `A002956.Parameters,
    `A002956.PartitionScale,
    `A002956.Partitions,
    `A002956.Pentagonal,
    `A002956.PentagonalAux,
    `A002956.PentagonalBase,
    `A002956.PolarCoords,
    `A002956.PolarCylinder,
    `A002956.PolarDescend,
    `A002956.PolarLeading,
    `A002956.PolarLevel,
    `A002956.PolarTransport,
    `A002956.PowerArithmetic,
    `A002956.PowerCoefficients,
    `A002956.PowerLift,
    `A002956.PowerLocal,
    `A002956.PowerMain,
    `A002956.PowerPeriod,
    `A002956.PowerPolynomial,
    `A002956.PowerShape,
    `A002956.PowerSharp,
    `A002956.PowerUniqueness,
    `A002956.ProfileRowBan,
    `A002956.ProfileRowCheck,
    `A002956.ProfileRowEvaluate,
    `A002956.ProfileRowExact,
    `A002956.ProfileRowFull,
    `A002956.ProfileRowKernel,
    `A002956.ProfileRowLift,
    `A002956.ProfileRowLow,
    `A002956.ProfileRowModel,
    `A002956.ProfileRowOne,
    `A002956.ProfileRowPass,
    `A002956.ProfileRowScreen,
    `A002956.ProfileRowSplit,
    `A002956.ProfileRowTable,
    `A002956.ProfileRowTail,
    `A002956.ProfileRowUnit,
    `A002956.ProfileRowZero,
    `A002956.Profiles,
    `A002956.Progression,
    `A002956.Quotient,
    `A002956.Recolor,
    `A002956.Records,
    `A002956.Reduction,
    `A002956.Relaxed,
    `A002956.Restoration,
    `A002956.Savings,
    `A002956.Seed,
    `A002956.ShapeAssemble,
    `A002956.ShapeBudget,
    `A002956.ShapeGeometry,
    `A002956.ShapeScales,
    `A002956.ShapeSets,
    `A002956.ShapeStrip,
    `A002956.ShapeTransport,
    `A002956.ShapeTrim,
    `A002956.ShearDefs,
    `A002956.ShearDenominator,
    `A002956.ShearHorner,
    `A002956.ShearMoments,
    `A002956.ShearMove,
    `A002956.ShearSeries,
    `A002956.ShearSigned,
    `A002956.ShortPartitions,
    `A002956.Sieve,
    `A002956.SignedCancelLaurent,
    `A002956.SignedDefs,
    `A002956.SignedDifference,
    `A002956.SignedLocal,
    `A002956.SignedMain,
    `A002956.Sparse,
    `A002956.Stencils,
    `A002956.Subgroups,
    `A002956.Support,
    `A002956.Tail,
    `A002956.TransferBits,
    `A002956.TransferBool,
    `A002956.TransferCache,
    `A002956.TransferOrbit,
    `A002956.Unbalanced,
    `A002956.VerticalGrow,
    `A002956.VerticalJump,
    `A002956.Watson,
    `A002956.WatsonDefs,
    `A002956.WatsonODE,
    `A002956.WatsonOperator,
    `A002956.WatsonProjection,
    `A002956.WatsonTaylor,
    `Application,
    `ArithmeticInfo,
    `ArithmeticWeight,
    `AsymptoticMinimax,
    `Budget,
    `Closed,
    `Dictionary,
    `FiberMinimax,
    `FiberTransfer,
    `LinearClass,
    `LinearDual,
    `LinearMinimax,
    `LinearTransfer,
    `LinearUnitary,
    `Sample,
    `Schedule,
    `Series,
    `TotientDictionary,
    `Triangular]
  for k in fresh ++ deps do
    unless env.header.moduleNames.contains k do throwError "missing module {k}"
  for old in [false,true] do
    let checkModule := fun (m : Name) => if old then deps.contains m else fresh.contains m
    let modules := env.header.moduleNames.filter checkModule
    let names := env.constants.fold (init := #[]) (fun acc n v =>
      if v.isTheorem then
        match env.getModuleIdxFor? n with
        | some idx => if checkModule env.header.moduleNames[idx.toNat]! then acc.push n else acc
        | none => acc
      else acc)
    if names.isEmpty then throwError "no project declarations found"
    let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
    let allowed := [`propext, `Classical.choice, `Quot.sound]
    for a in s.axioms do
      if !allowed.contains a then throwError "unexpected axiom: {a}"
    let label := if old then "Dependencies" else "Integrated revision"
    logInfo m!"{label}: audited {names.size} theorem declarations in {modules.size} modules."
    logInfo m!"Axiom dependencies: {s.axioms.qsort Name.lt |>.toList}"

  -- Inspect the actual proof terms, independently of file-level imports.
  let routes : Array (Name × List Name × List Name) := #[
    (`A002956.Joint.pointwise_tail,
      [`A002956.Joint.raw_unchanged, `A002956.Joint.raw_floor],
      [`A002956.Joint.E, `A002956.Joint.raw_estimate, `A002956.Joint.budget_minimax, `Joint.minimax]),
    (`A002956.Joint.finite_remainder,
      [`A002956.Joint.pointwise_tail, `A002956.Joint.raw_error_of],
      [`A002956.Joint.E, `A002956.Joint.raw_estimate, `A002956.Joint.budget_minimax, `Joint.minimax]),
    (`A002956.Joint.uniform_intervals,
      [`A002956.Joint.pointwise_tail, `A002956.Joint.raw_transfer, `A002956.Joint.rate_absorb], []),
    (`A002956.Joint.uniform_recovery,
      [`A002956.Joint.pointwise_tail, `A002956.Joint.raw_transfer, `A002956.Joint.rate_absorb,
       `Joint.midpoint_of_intervals], [])]
  for (root, required, forbidden) in routes do
    let (_, seen) := ((CollectAxioms.collect root).run env).run {}
    for k in required do
      unless seen.visited.contains k do throwError "missing dependency {k} of {root}"
    for k in forbidden do
      if seen.visited.contains k then throwError "unexpected dependency {k} of {root}"
    logInfo m!"Checked proof dependencies of {root}."

open A002956
#check EvenStep.odd_iff_even
#check EvenStep.actual_ne_zero_all
#check EvenStep.transfer
#check EvenStep.act_W
#check EvenStep.act_stencil
#check EvenStep.expansion
#check EvenStep.profile_law
#check EvenStep.all_three
#check GevreyLower.linear_witness
#check GevreyLower.coefficient_witness
#check GevreyLower.coefficient_obstruction
#check GevreyLower.polynomial_obstruction
#check GevreyLower.sums_obstruction
#check PopularPairs.cylinder
#check PopularPairs.popular_wrap
#check PopularPairs.wrap_card
#check PopularPairs.lift_strip
#check PolarEnvelope.optimum
#check PolarEnvelope.divisor_cost
#check PolarEnvelope.envelope_le
#check PolarEnvelope.attained

#check Power.Gevrey.exact_order
#check Power.Gevrey.row_coeff
#check Power.Gevrey.elementary_tail
#check Power.Gevrey.adaptive_tail
#check Power.Gevrey.rounded_tail
#check PopularPairs.wrapped_geometry
#check PolarEnvelope.sharp_A002956
#check PolarEnvelope.sharp_canonical
#check EvenStep.mesh_norm
#check EvenStep.rounded_savings
#check EvenStep.fixed_savings
#check Circle.all_polar_arcs
#check CircleArc.normalized_uniform
#check Power.Gevrey.elementary_aggregate
#check Power.Gevrey.adaptive_elementary
#check Power.Gevrey.rounded_elementary
#check Power.Gevrey.bounded_elementary
#check Circle.uniform_normalized_arc

#check Correction.cap_endpoint
#check Correction.secondaryRow_pos_iff
#check Correction.secondary_pos_iff
#check Correction.corrected_exp
#check ArithmeticLaw.gap_iff_factor
#check ArithmeticLaw.gap_cost_iff
#check ArithmeticLaw.floor_depth
#check ArithmeticLaw.families
#check ArithmeticLaw.sharp_from_rows
#check ArithmeticLaw.application
#check ArithmeticLaw.elementary_application
#check ArithmeticLaw.AnalyticInputs.fine
#check ArithmeticLaw.AnalyticInputs.corrected
#check ArithmeticLaw.from_anchor

#check GeometricSieve.exponential_localization
#check GeometricSieve.retained_estimate
#check GeometricSieve.congruence_estimate
#check GeometricSieve.retained_to_W
#check Correction.W_full
#check Correction.full_exponential
#check Correction.principal_row
#check Correction.principal_exponential
#check Correction.secondary_estimates
#check ArithmeticLaw.analytic_inputs_uniform
#check ArithmeticLaw.analytic_inputs_exist
#check ArithmeticLaw.corrected_expansion
#check ArithmeticLaw.fixed_correction
#check ArithmeticLaw.signed_error
#check ArithmeticLaw.exponential_criterion
#check ArithmeticLaw.arithmetic_error_law
#check ArithmeticLaw.elementary_error_law
#check ArithmeticLaw.sharp_uniform_type

-- Paper II, moving tails
#check Minimax.Design.refines
#check Minimax.Design.refines_canonical_iff
#check Minimax.SameInfo.exact_design
#check Minimax.SameInfo.finite_budget_iff
#check Tilt.Law.uniform_moving
#check Tilt.Law.uniform_late
#check Tilt.Law.uniform_root
#check Tilt.Law.uniform_transfer
#check A002956.Joint.budget_minimax
#check A002956.Joint.feasible_degree_iff
#check A002956.Joint.raw_estimate
#check A002956.Joint.budget_endpoint
#check A002956.Joint.half_uniform
#check A002956.Joint.relative_uniform
#check A002956.Joint.sharp_budget_root
#check A002956.Joint.floor_bound
#check A002956.Joint.far_floor
#check A002956.Joint.joint_uniform

-- Uniform relative approximation and limits of scalar reduction
#check Joint.anchored_two
#check Joint.liveGaps_finite
#check Joint.midrange_transfer
#check A002956.Joint.unread_endpoints
#check A002956.Joint.unread_width
#check A002956.Joint.formula_eq
#check A002956.Joint.formula_empty
#check A002956.Joint.late_deviation_rate
#check A002956.Joint.explicit_late
#check A002956.Joint.stable_profile
#check A002956.Joint.recovery_of
#check A002956.Joint.rate_root
#check A002956.Joint.uniform_recovery
#check A002956.Joint.shortDepth_small
#check A002956.Joint.short_formula
#check ScalarObstruction.expansion
#check ScalarObstruction.shift_info
#check ScalarObstruction.shift_profile
#check ScalarObstruction.shift_optimum
#check ScalarObstruction.obstruction
#check A002956.Joint.scalar_pair
#check A002956.Joint.obstruction_for_reference
#check Joint.state_loss_iff
#check Joint.radius_eq_states
#check Joint.probe_losses
#check Joint.decoderLoss_eq_states
#check Joint.decoderLoss_min
#check Joint.loss_iff_endpoints
#check Joint.interval_isometry
#check Joint.state_distance
#check Joint.interval_transfer
#check Joint.list_endpoints
#check Joint.midpoint_transfer
#check Joint.zero_list
#check A002956.Joint.two_errors
#check A002956.Joint.raw_bounds
#check A002956.Joint.raw_limit
#check A002956.Joint.raw_list
#check A002956.Joint.model_endpoints
#check A002956.Joint.stable_all
#check A002956.Joint.interval_scheme
#check A002956.Joint.uniform_intervals
#check A002956.Joint.Accuracy.relative
#check A002956.Joint.Shape.hausdorff
#check A002956.Joint.conditional_shape
#check A002956.Joint.conditional_relative
#check A002956.Joint.worst_shape
#check A002956.Joint.raw_before
#check A002956.Joint.conditional_far
#check A002956.Joint.diagonal_root
#check A002956.Joint.linearFloor_minimum
#check A002956.Joint.linear_root
#check A002956.Joint.coefficient_root_liminf

#check A002956.Joint.raw_unchanged
#check A002956.Joint.pointwise_tail
#check A002956.Joint.bessel_pointwise_tail
#check A002956.Joint.finite_remainder
#check A002956.Joint.raw_error_of
#check A002956.Joint.rate_absorb
#check A002956.Joint.raw_transfer
#check Joint.midpoint_of_intervals
#check Joint.midrange_optimal
