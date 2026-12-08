import A002956.Core
import Lean.Util.CollectAxioms

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n v =>
    if v.isTheorem then
      match env.getModuleIdxFor? n with
      | some idx => if (`A002956).isPrefixOf env.header.moduleNames[idx.toNat]! then
          acc.push n else acc
      | none => acc
    else acc
  if names.isEmpty then throwError "no project declarations found"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for a in s.axioms do
    if !allowed.contains a then throwError "unexpected axiom: {a}"
  let modules := env.header.moduleNames.filter (fun m => (`A002956).isPrefixOf m)
  logInfo m!"Audited {names.size} theorem declarations in {modules.size} modules rooted at A002956.Core."
  logInfo m!"Union of all dependencies on axioms: {s.axioms.qsort Name.lt |>.toList}"

#print A002956.IsAtom
#print A002956.a
#print A002956.actual
#print A002956.relError
#print A002956.Leading.main
#print A002956.partitionPart
#print A002956.Deep.coeff
#print A002956.Deep.row
#print A002956.Deep.series
#print A002956.Deep.elementary
#print A002956.Power.Local
#print A002956.Power.C
#print A002956.Power.normalized
#print A002956.Power.Good
#print A002956.Power.signedApprox
#print A002956.Power.signedProfile
#print A002956.Power.trunc
#print A002956.Power.parityOrder
#print A002956.Power.ExactParity

#check A002956.leading_equivalents
#check A002956.Pommerening.ell_isBigO
#check A002956.Pommerening.ell_isBigO_exp
#check A002956.Pommerening.ell_two_pow_ratio
#check A002956.SecondOrder.first_estimate
#check A002956.SecondOrder.first_sharp
#check A002956.Deep.localization
#check A002956.DeepBalance.local_estimate
#check A002956.DeepProfile.exact_stencil
#check A002956.AllColors.explicit_estimate
#check A002956.Deep.local_diff
#check A002956.Deep.profile
#check A002956.Deep.colour_vanish
#check A002956.Deep.constant_coeff
#check A002956.Deep.linear_coeff
#check A002956.Deep.denominator
#check A002956.Deep.coeff_short
#check A002956.Deep.defect_coeff
#check A002956.Deep.expansion
#check A002956.Deep.all_orders
#check A002956.Power.optimal
#check A002956.Power.signed_relative
#check A002956.Power.exists_local
#check A002956.Power.canonical
#check A002956.Power.Local.individual_independent
#check A002956.Power.Local.omitted_C_zero_iff
#check A002956.Power.Local.canonical_signed
#check A002956.Power.Local.canonical_parity
#check A002956.Deep.coeff_nine
#check A002956.Deep.sharp_coeff_2
#check A002956.Deep.parity_coeff_1_5
#check A002956.Deep.recover_E
#check A002956.Deep.recover_F
#check A002956.relative_errors
#check A002956.strict_bounds_unconditional
#check A002956.Power.exactParity_eight
