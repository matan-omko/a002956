import DivisorMinimax
import Lean.Util.CollectAxioms

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let fresh : Array Name := #[
    `Application,
    `ArithmeticInfo,
    `ArithmeticWeight,
    `AsymptoticMinimax,
    `Bottleneck,
    `Budget,
    `Closed,
    `Dictionary,
    `DivisorMinimax,
    `FiberMinimax,
    `FiberTransfer,
    `General,
    `Hull,
    `Information,
    `LinearBest,
    `LinearClass,
    `LinearDual,
    `LinearMinimax,
    `LinearTransfer,
    `LinearUnitary,
    `Mask,
    `Multipliers,
    `Nested,
    `Norming,
    `Positivity,
    `Projection,
    `RowDiameter,
    `Sample,
    `Schedule,
    `Series,
    `SingleRow,
    `Six,
    `Sparse,
    `SparseAccuracy,
    `TotientDictionary,
    `Triangular,
    `WeightHull,
    `WindowRecovery]
  for k in fresh do
    unless env.header.moduleNames.contains k do throwError "missing module {k}"
  for old in [false,true] do
    let checkModule := fun (m : Name) => if old then (`A002956).isPrefixOf m else fresh.contains m
    let modules := env.header.moduleNames.filter checkModule
    let names := env.constants.fold (init := #[]) fun acc n v =>
      if v.isTheorem then
        match env.getModuleIdxFor? n with
        | some idx => if checkModule env.header.moduleNames[idx.toNat]! then acc.push n else acc
        | none => acc
      else acc
    if names.isEmpty then throwError "no project declarations found"
    let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
    let allowed := [`propext, `Classical.choice, `Quot.sound]
    for a in s.axioms do
      if !allowed.contains a then throwError "unexpected axiom: {a}"
    let label := if old then "A002956 dependencies" else "Divisor minimax"
    logInfo m!"{label}: audited {names.size} theorem declarations in {modules.size} modules."
    logInfo m!"Axiom dependencies: {s.axioms.qsort Name.lt |>.toList}"

#print Minimax.Dictionary
#print Minimax.Triangular
#print AsymptoticMinimax.Uses
#print AsymptoticMinimax.AtMost
#check AsymptoticMinimax.approximation_iff
#check FiberMinimax.weighted_minimax
#check FiberMinimax.pair_recovery
#check Minimax.Triangular.cheapest
#check Minimax.Triangular.recovers_iff
#check Minimax.Design.threshold_at
#check Minimax.Design.nested_unique
#check Minimax.Triangular.minimax
#check Minimax.Triangular.budget_iff
#check Minimax.Triangular.budget_minimax
#check Minimax.Hull.recover_weight_iff
#check Minimax.Hull.single_row_minimax
#check Minimax.Dictionary.linear_minimum
#check Minimax.Dictionary.linear_sharp_iff
#check Minimax.Dictionary.linear_strict
#check Minimax.Dictionary.project_gcd
#check Minimax.Dictionary.contractive_deletion_iff
#check Minimax.Dictionary.linear_transfer_iff
#check Minimax.A002956Result.scheduled
#check Minimax.A002956Result.relative_actual
#check Minimax.A002956Result.linear
#check Minimax.A002956Result.prefix_result
#check Minimax.A002956Result.six
#check Minimax.A002956Result.six_attained
#check Minimax.A002956Result.sharp_closed

-- New structural theorems
#check Minimax.Sparse.accuracy_minmax
#check Minimax.Sparse.budget_radius
#check Minimax.Sparse.queries_prefix
#check Minimax.Dictionary.fiber_image
#check Minimax.SameInfo.attainable
#check Minimax.SameInfo.minimax
#check Minimax.SameInfo.next_pos
#check Minimax.Triangular.sameInfo
#check Minimax.Hull.compatible_iff
#check Minimax.Hull.Profile.minimax_all_iff
#check Minimax.Hull.dictionary_minimax
#check Minimax.Dictionary.contractive_multiplier_iff
#check Minimax.Dictionary.survival_unique
#check Minimax.Dictionary.mixture_iff_lcmPSD
#check Minimax.Dictionary.contractive_iff_lcmPSD
