import Littlewood.GenericSpecial
import Littlewood.Appendix
import Littlewood.DefectRing
import Littlewood.Gavrilova
import Littlewood.HallLittlewood
import Littlewood.RobbinsExpanded
import Littlewood.Rogers
import Littlewood.SignatureIdentity
import Littlewood.GeneratingProduct
import Littlewood.Spec
import Littlewood.SeriesSpecial
import Littlewood.FormalOrder
import Littlewood.Limsup
import Littlewood.Group
import Littlewood.Sign
import Littlewood.Robbins
import Littlewood.TailExample
import Littlewood.ZeroPart
import Lean.Util.CollectAxioms

/-! The build rejects any nonstandard axiom in any theorem of a
Littlewood module. Traverse the shared dependency graph once. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut roots := #[]
  let mut count := 0
  for name in env.header.moduleNames, info in env.header.moduleData do
    if (`Littlewood).isPrefixOf name then
      for decl in info.constants do
        if decl.isTheorem then roots := roots.push decl.name
      count := count + 1
  if roots.isEmpty then throwError "No Littlewood declarations imported"
  let (_, result) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in result.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unapproved logical dependency {ax}"
  logInfo m!"Audited {roots.size} theorem declarations in {count} modules. Axioms {result.axioms}"

#print axioms LW.Generic.four
#print axioms LW.Generic.uniform
#print axioms LW.Generic.bounded
#print axioms LW.Generic.bounded_uniform
#print axioms LW.Generic.bounded_symmetry
#print axioms LW.Generic.four_expanded
#print axioms LW.Generic.uniform_expanded
#print axioms LW.Generic.bounded_expanded
#print axioms LW.Generic.bounded_uniform_expanded
#print axioms LW.formal_order
#print axioms LW.Robbins.bounded
#print axioms LW.tail_counterexample
#print axioms LW.spin_symmetric
#print axioms LW.spin_analytic
#print axioms LW.H_nonneg_iff
#print axioms LW.spin_limsup
#print axioms LW.formal_main
#print axioms LW.formal_gamma
#print axioms LW.formal_fg
#print axioms LW.formal_product
#print axioms LW.Generic.main
#print axioms LW.Generic.gamma
#print axioms LW.Generic.gav_even
#print axioms LW.Generic.gav_odd
#print axioms LW.Generic.fg
#print axioms LW.Generic.product
#print axioms LW.Generic.warnaar
#print axioms LW.Generic.uniform_hall
#print axioms LW.formal_order_sharp
#print axioms LW.arbitrary_signature_sum
#print axioms LW.signature_four
#print axioms LW.signature_uniform
#print axioms LW.series_degrees
#print axioms LW.joint_defect
#print axioms LW.infinite_reduction
#print axioms LW.formal_gav_even
#print axioms LW.formal_gav_odd
#print axioms LW.warnaar
#print axioms LW.uniform_hall
#print axioms LW.H_ultra
#print axioms LW.Generating.H_generating
#print axioms LW.Generating.E14
#print axioms LW.Generating.Hexplicit
#print axioms LW.Generating.Hexplicit_field
#print axioms LW.Generic.robbins_expanded
#print axioms LW.Generic.robbins_neg_one_expanded
#print axioms LW.Generic.robbins_unbounded
#print axioms LW.Generic.robbins_unbounded_neg_one
#print axioms LW.Holo.eventualDomain_iff
#print axioms LW.Holo.fixedDomain_iff_extended_limsup
#print axioms LW.Holo.eventually_constant
#print axioms LW.Holo.arbitrary_columns
#print axioms LW.Holo.Removable.unique
