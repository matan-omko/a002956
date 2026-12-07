import A002956
import Lean.Util.CollectAxioms

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n v =>
    if (`A002956).isPrefixOf n && v.isTheorem then acc.push n else acc
  if names.isEmpty then throwError "no project declarations found"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for a in s.axioms do
    if !allowed.contains a then throwError "unexpected axiom: {a}"
  logInfo m!"Audited {names.size} theorem declarations in namespace A002956."
  logInfo m!"Union of all dependencies on axioms: {s.axioms.qsort Name.lt |>.toList}"

#print axioms A002956.AllColors.explicit_estimate
#print axioms A002956.absolute_bounds
#print axioms A002956.leading_equivalents
#print axioms A002956.relative_errors
#print axioms A002956.strict_bounds_unconditional
#print axioms A002956.SecondOrder.empirical_distribution
#print axioms A002956.SecondOrder.eight_target_iff
#print axioms A002956.prime_separation_relative
#print axioms A002956.joint_sharpness

#print A002956.IsAtom
#print A002956.a
#print A002956.actual
#print A002956.partitionPart
#print A002956.elementaryPart
#print A002956.formulaRow
#print A002956.degree
#print A002956.rows
#print A002956.E
#print A002956.F
#print A002956.rate
#print A002956.relError
#print A002956.Target
#print A002956.Leading.main
#print A002956.SecondOrder.deviation
#print A002956.SecondOrder.earlier
#print A002956.gapConstant
#check A002956.Shape.classification
#check A002956.verified_rows
#check A002956.Circle.pentagonal
#check A002956.Circle.eta_inversion
#check A002956.Circle.coefficient_half
#check A002956.Circle.contour_estimate
#check A002956.Circle.saddle_estimate
#check A002956.Watson.remainder
#check A002956.Watson.coefficient_formula
#check A002956.AllColors.explicit_estimate
#check A002956.AllColors.explicit_next
#check A002956.AllColors.coefficient_zero_iff
#check A002956.AllColors.odd_normalized_decay
#check A002956.Circle.truncation
#check A002956.estimates
#check A002956.absolute_bounds
#check A002956.asymptotic
#check A002956.leading_equivalents
#check A002956.relative_errors
#check A002956.strict_bounds_unconditional
#check A002956.SecondOrder.correction
#check A002956.SecondOrder.partition_correction
#check A002956.SecondOrder.subsequential_limits
#check A002956.SecondOrder.empirical_distribution
#check A002956.SecondOrder.signed_extrema
#check A002956.SecondOrder.relative_extrema
#check A002956.SecondOrder.quarter_sharp
#check A002956.SecondOrder.residual
#check A002956.SecondOrder.row_constant
#check A002956.SecondOrder.relative_residual
#check A002956.SecondOrder.ninth_profile
#check A002956.SecondOrder.ninth_progression
#check A002956.SecondOrder.ninth_lower
#check A002956.SecondOrder.eight_target_iff
#check A002956.SecondOrder.not_target_eight
#check A002956.gap_pos
#check A002956.prime_separation
#check A002956.prime_separation_relative
#check A002956.joint_sharpness
#print A002956.Deep.series
#print A002956.Deep.row
#print A002956.Deep.coeff
#print A002956.Deep.elementary
#print A002956.Deep.err
#print A002956.DeepExact.walk
#print A002956.DeepExact.compute
#check A002956.Deep.localization
#check A002956.Deep.vanish
#check A002956.Deep.stable
#check A002956.Deep.unique
#check A002956.Deep.expansion
#check A002956.Deep.all_orders
#check A002956.Deep.recover_E
#check A002956.Deep.recover_F
#check A002956.Deep.coeff_nine
#check A002956.Deep.pointed_coeff
#check A002956.Deep.den_dvd
#check A002956.Deep.linear_coeff
#check A002956.Deep.tenth_coeff
#check A002956.Deep.progression_jump
#check A002956.Deep.individual_sharpness
#check A002956.Deep.individual_faster
#check A002956.DeepPointed.largest_count
#check A002956.DeepExact.correct
#print axioms A002956.Deep.all_orders
#print axioms A002956.Deep.progression_jump
#print axioms A002956.Deep.individual_sharpness
#print axioms A002956.DeepExact.correct
#print axioms A002956.Deep.coeff_nine
#print A002956.Power.normalized
#print A002956.Power.x
#print A002956.Power.trunc
#print A002956.Power.Good
#print A002956.Power.w
#print A002956.Power.C
#print A002956.Power.weight
#print A002956.Power.amplitude
#print A002956.Power.factor
#print A002956.Power.Local
#print A002956.Power.localValue
#print A002956.Power.exactPeriod
#check A002956.Power.exists_local
#check A002956.Power.local_expansion
#check A002956.Power.Fit.extract
#check A002956.Power.Local.good
#check A002956.Power.Local.C_zero
#check A002956.Power.Local.C_one
#check A002956.Power.Local.diagonal
#check A002956.Power.Local.diagonal_pos
#check A002956.Power.Local.nonconstant
#check A002956.Power.Local.sharp
#check A002956.Power.canonical
#check A002956.Power.Good.unique_le
#check A002956.Power.independent_on
#check A002956.Power.mark_periodic_sum_iff
#check A002956.Power.periodic_sum_iff
#check A002956.Power.C_periodic_iff
#check A002956.Power.Local.dvd_period
#check A002956.Power.Local.common_period_iff
#check A002956.Power.Local.residual_period
#check A002956.Power.optimal
#check A002956.Power.optimal_faster
#print A002956.FastExact.walk
#print A002956.FastExact.compute
#check A002956.FastExact.correct
#check A002956.FastExact.invocations_eq
#check A002956.FastExact.fewer_calls
#print axioms A002956.Power.canonical
#print axioms A002956.Power.Local.common_period_iff
#print axioms A002956.Power.Local.residual_period
#print axioms A002956.Power.optimal
#print axioms A002956.FastExact.correct
#print axioms A002956.FastExact.fewer_calls
#check A002956.Power.Local.nine_period
#print A002956.Power.modulus
#print A002956.Power.vector
#print A002956.Power.observed
#print A002956.Diagonal.Simultaneous
#print A002956.Memo.Atom
#print A002956.Memo.Closes
#print A002956.Memo.extend
#print A002956.Reflect.pack
#print A002956.Reflect.get
#print A002956.Prefix.Complete
#print A002956.Prefix.Split
#print A002956.Memo.NoWrap
#print A002956.Memo.Coin
#check A002956.Power.modulus_eq
#check A002956.Power.Local.prefix_gcd_iff
#check A002956.Power.Local.prefix_count
#check A002956.Power.Local.nine_count
#check A002956.Power.Local.nine_lookup
#check A002956.Power.Local.affine_common_period_iff
#check A002956.Power.Local.vector_frequency
#check A002956.Power.Local.vector_mean
#check A002956.Power.Local.observed_mean
#check A002956.Power.Local.observed_cluster
#check A002956.Power.Local.residual_distribution
#check A002956.Diagonal.simultaneous
#check A002956.Diagonal.exists_diagonal
#check A002956.Memo.card_atoms
#check A002956.Memo.count_nonzero
#check A002956.Memo.completion_iff
#check A002956.Memo.split_map
#check A002956.Memo.count_equiv
#check A002956.Memo.count_congr
#check A002956.Reflect.pack_range
#check A002956.Reflect.pack_eq_iff
#check A002956.Reflect.emit_eq_pack
#check A002956.Reflect.packed_completions
#check A002956.Reflect.packed_split
#check A002956.Prefix.unique_split
#check A002956.Prefix.complete_cons_iff
#check A002956.Prefix.merge
#check A002956.Prefix.atom_exact
#check A002956.Prefix.Complete.bound
#check A002956.PrimeTies.amalgamate
#check A002956.PrimePivot.prime_weighted_bag
#check A002956.PrimePivot.prime_bin
#check A002956.Memo.noWrap_bounds
#check A002956.Memo.count_interval
#check A002956.Memo.count_coins
#print axioms A002956.Power.Local.nine_count
#print axioms A002956.Power.Local.observed_mean
#print axioms A002956.Diagonal.exists_diagonal
#print axioms A002956.Reflect.packed_split
#print axioms A002956.Prefix.merge
#print axioms A002956.PrimePivot.prime_bin
#print axioms A002956.Memo.count_coins
#print A002956.Adaptive.Pass
#print A002956.Adaptive.select
#print A002956.Adaptive.ratTest
#print A002956.Adaptive.cutoff
#print A002956.Adaptive.table
#print A002956.Effective.indexOne
#print A002956.LiftedParts.colourDepth
#print A002956.Ratio.pick
#print A002956.Ratio.score
#check A002956.Adaptive.fixed
#print axioms A002956.Adaptive.fixed
#check A002956.Adaptive.selection
#print axioms A002956.Adaptive.selection
#check A002956.Adaptive.sound
#print axioms A002956.Adaptive.sound
#check A002956.Adaptive.finite_bound
#print axioms A002956.Adaptive.finite_bound
#check A002956.Adaptive.table_cast
#print axioms A002956.Adaptive.table_cast
#check A002956.Adaptive.ratTest_iff
#print axioms A002956.Adaptive.ratTest_iff
#check A002956.Adaptive.rational
#print axioms A002956.Adaptive.rational
#check A002956.Adaptive.joint
#print axioms A002956.Adaptive.joint
#check A002956.Effective.indexOne_bounds
#print axioms A002956.Effective.indexOne_bounds
#check A002956.Effective.screened
#print axioms A002956.Effective.screened
#check A002956.Effective.two_tails
#print axioms A002956.Effective.two_tails
#check A002956.Effective.lower_index
#print axioms A002956.Effective.lower_index
#check A002956.Effective.lower
#print axioms A002956.Effective.lower
#check A002956.Effective.index_power_of_log
#print axioms A002956.Effective.index_power_of_log
#check A002956.Effective.index_power
#print axioms A002956.Effective.index_power
#check A002956.Effective.excess_power
#print axioms A002956.Effective.excess_power
#check A002956.Effective.lower_power_of_log
#print axioms A002956.Effective.lower_power_of_log
#check A002956.Effective.lower_power
#print axioms A002956.Effective.lower_power
#check A002956.Deep.Saving.failed_explicit
#print axioms A002956.Deep.Saving.failed_explicit
#check A002956.LiftedParts.colour_bound
#print axioms A002956.LiftedParts.colour_bound
#check A002956.LiftedParts.colour_rate
#print axioms A002956.LiftedParts.colour_rate
#check A002956.Deep.colour_vanish
#print axioms A002956.Deep.colour_vanish
#check A002956.Deep.coeff_short
#print axioms A002956.Deep.coeff_short
#check A002956.Deep.zero_defect_high
#print axioms A002956.Deep.zero_defect_high
#check A002956.Deep.one_defect_hist
#print axioms A002956.Deep.one_defect_hist
#check A002956.Deep.coeff_hist
#print axioms A002956.Deep.coeff_hist
#check A002956.KernelCount.hist_two
#print axioms A002956.KernelCount.hist_two
#check A002956.KernelCount.hist_three
#print axioms A002956.KernelCount.hist_three
#check A002956.Deep.quadratic_coeff
#print axioms A002956.Deep.quadratic_coeff
#check A002956.Deep.cubic_coeff
#print axioms A002956.Deep.cubic_coeff
#check A002956.SecondOrder.first_estimate
#print axioms A002956.SecondOrder.first_estimate
#check A002956.SecondOrder.first_sharp
#print axioms A002956.SecondOrder.first_sharp
#check A002956.SecondOrder.scale_second
#print axioms A002956.SecondOrder.scale_second
#print axioms A002956.Power.periodic_sum_iff
#print axioms A002956.Power.mark_periodic_sum_iff
#check A002956.Ratio.prime_weighted
#print axioms A002956.Ratio.prime_weighted
#check A002956.Ratio.merge
#print axioms A002956.Ratio.merge
#check A002956.Ratio.eligible
#print axioms A002956.Ratio.eligible
#check A002956.Ratio.edge
#print axioms A002956.Ratio.edge
#check A002956.Ratio.prune
#print axioms A002956.Ratio.prune
#check A002956.Ratio.doubling
#print axioms A002956.Ratio.doubling
#check A002956.Ratio.safe_union
#print axioms A002956.Ratio.safe_union
#check A002956.Ratio.edges_union
#print axioms A002956.Ratio.edges_union
#check A002956.Ratio.obstruction
#print axioms A002956.Ratio.obstruction

#print A002956.Certificate.Check
#print A002956.Certificate.Ready
#print A002956.Certificate.Window
#print A002956.Certificate.Margin
#print A002956.Certificate.Test
#print A002956.Certificate.Onset
#print A002956.Certificate.start
#check A002956.Rounding.odd
#print axioms A002956.Rounding.odd
#check A002956.Rounding.unbounded
#print axioms A002956.Rounding.unbounded
#check A002956.Rounding.lattice
#print axioms A002956.Rounding.lattice
#check A002956.Rounding.gap
#print axioms A002956.Rounding.gap
#check A002956.Rounding.tolerance
#print axioms A002956.Rounding.tolerance
#check A002956.Rounding.obstruction
#print axioms A002956.Rounding.obstruction
#check A002956.Rounding.accepted
#print axioms A002956.Rounding.accepted
#check A002956.Rounding.fails
#print axioms A002956.Rounding.fails
#check A002956.Rounding.infinitely_often
#print axioms A002956.Rounding.infinitely_often
#check A002956.Certificate.finite_step
#print axioms A002956.Certificate.finite_step
#check A002956.Certificate.uniform
#print axioms A002956.Certificate.uniform
#check A002956.Certificate.enclosure
#print axioms A002956.Certificate.enclosure
#check A002956.Certificate.absorption
#print axioms A002956.Certificate.absorption
#check A002956.Certificate.window_bound
#print axioms A002956.Certificate.window_bound
#check A002956.Certificate.sound
#print axioms A002956.Certificate.sound
#check A002956.Certificate.certified
#print axioms A002956.Certificate.certified
#check A002956.Certificate.onset
#print axioms A002956.Certificate.onset
#check A002956.Certificate.transfer
#print axioms A002956.Certificate.transfer
#check A002956.Certificate.complete
#print axioms A002956.Certificate.complete
#check A002956.Certificate.automatic
#print axioms A002956.Certificate.automatic
#print A002956.Explicit.Large
#print A002956.Explicit.Huge
#print A002956.Explicit.Range
#print A002956.Explicit.H
#print A002956.Explicit.Lower
#print A002956.Explicit.Shift
#print A002956.Explicit.Rows
#check A002956.Explicit.ready
#print axioms A002956.Explicit.ready
#check A002956.Explicit.strong
#print axioms A002956.Explicit.strong
#check A002956.Explicit.rough
#print axioms A002956.Explicit.rough
#check A002956.Explicit.failed
#print axioms A002956.Explicit.failed
#check A002956.Explicit.subgroup
#print axioms A002956.Explicit.subgroup
#check A002956.Explicit.upper
#print axioms A002956.Explicit.upper
#check A002956.Explicit.local_bound
#print axioms A002956.Explicit.local_bound
#check A002956.Explicit.duplicates
#print axioms A002956.Explicit.duplicates
#check A002956.Explicit.localization
#print axioms A002956.Explicit.localization
#check A002956.Explicit.finite_cost
#print axioms A002956.Explicit.finite_cost
#check A002956.Explicit.absolute
#print axioms A002956.Explicit.absolute
#check A002956.Explicit.both
#print axioms A002956.Explicit.both
#print A002956.Explicit.threshold
#print A002956.Explicit.Envelope
#print A002956.delta
#print A002956.moments
#check A002956.Circle.quant_estimate
#print axioms A002956.Circle.quant_estimate
#check A002956.CircleArc.quant_upper
#print axioms A002956.CircleArc.quant_upper
#check A002956.CircleArc.quant_taylor
#print axioms A002956.CircleArc.quant_taylor
#check A002956.CircleArc.quant_estimate
#print axioms A002956.CircleArc.quant_estimate
#check A002956.Explicit.scale_upper
#print axioms A002956.Explicit.scale_upper
#check A002956.Explicit.scale_lower
#print axioms A002956.Explicit.scale_lower
#check A002956.Explicit.uniform
#print axioms A002956.Explicit.uniform
#check A002956.Explicit.short_error
#print axioms A002956.Explicit.short_error
#check A002956.Explicit.partition_lower
#print axioms A002956.Explicit.partition_lower
#check A002956.Explicit.partition_shift
#print axioms A002956.Explicit.partition_shift
#check A002956.Explicit.newton_bound
#print axioms A002956.Explicit.newton_bound
#check A002956.Explicit.profile_bound
#print axioms A002956.Explicit.profile_bound
#check A002956.Explicit.quant_rows
#print axioms A002956.Explicit.quant_rows
#check A002956.Explicit.quant_compare
#print axioms A002956.Explicit.quant_compare
#check A002956.Explicit.formula_gap
#print axioms A002956.Explicit.formula_gap
#check A002956.Explicit.inputs
#print axioms A002956.Explicit.inputs
#check A002956.Explicit.max_absolute
#print axioms A002956.Explicit.max_absolute
#check A002956.Explicit.simultaneous
#print axioms A002956.Explicit.simultaneous
#check A002956.Explicit.threshold_pos
#print axioms A002956.Explicit.threshold_pos
#check A002956.strict_bounds_explicit
#print axioms A002956.strict_bounds_explicit
#print A002956.Low.marks
#print A002956.Low.stableTerm
#print A002956.Trim.Large
#print A002956.Trim.Huge
#check A002956.Low.ready_barrier
#print axioms A002956.Low.ready_barrier
#check A002956.Low.uniform
#print axioms A002956.Low.uniform
#check A002956.Low.short_error
#print axioms A002956.Low.short_error
#check A002956.Low.marked
#print axioms A002956.Low.marked
#check A002956.Low.arg_range
#print axioms A002956.Low.arg_range
#check A002956.Low.part
#print axioms A002956.Low.part
#check A002956.Low.fixed_cost
#print axioms A002956.Low.fixed_cost
#check A002956.Low.rows
#print axioms A002956.Low.rows
#check A002956.Low.obstruction
#print axioms A002956.Low.obstruction
#check A002956.Low.stable_eleven
#print axioms A002956.Low.stable_eleven
#check A002956.Low.transfer
#print axioms A002956.Low.transfer
#check A002956.Trim.ready
#print axioms A002956.Trim.ready
#check A002956.Trim.ready_barrier
#print axioms A002956.Trim.ready_barrier
#check A002956.Trim.far
#print axioms A002956.Trim.far
#check A002956.Trim.subgroup
#print axioms A002956.Trim.subgroup
#check A002956.Trim.failed
#print axioms A002956.Trim.failed
#check A002956.Trim.duplicates
#print axioms A002956.Trim.duplicates
#check A002956.Trim.localization
#print axioms A002956.Trim.localization
#check A002956.Trim.absolute
#print axioms A002956.Trim.absolute
#check A002956.Trim.relative
#print axioms A002956.Trim.relative
#check A002956.Trim.slack
#print axioms A002956.Trim.slack
#check A002956.Trim.scaled
#print axioms A002956.Trim.scaled
#check A002956.Trim.demo_range
#print axioms A002956.Trim.demo_range
#check A002956.strict_bounds_reduced
#print axioms A002956.strict_bounds_reduced
#print A002956.Pommerening.ell
#check A002956.Pommerening.ell_add_one
#print axioms A002956.Pommerening.ell_add_one
#check A002956.Pommerening.ell_isBigO
#print axioms A002956.Pommerening.ell_isBigO
#check A002956.Pommerening.ell_isBigO_exp
#print axioms A002956.Pommerening.ell_isBigO_exp
#check A002956.Pommerening.ell_two_pow_ratio
#print axioms A002956.Pommerening.ell_two_pow_ratio
