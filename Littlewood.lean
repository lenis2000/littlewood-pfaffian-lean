module

public import Littlewood.GenericSpecial
public import Littlewood.Appendix
public import Littlewood.DefectRing
public import Littlewood.Gavrilova
public import Littlewood.HallLittlewood
public import Littlewood.RobbinsExpanded
public import Littlewood.Rogers
public import Littlewood.SignatureIdentity
public import Littlewood.GeneratingProduct
public import Littlewood.Spec
public import Littlewood.SeriesSpecial
public import Littlewood.FormalOrder
public import Littlewood.Limsup
public import Littlewood.Group
public import Littlewood.Sign
public import Littlewood.Robbins
public import Littlewood.TailExample
public import Littlewood.ZeroPart
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

open Lean

/-- Audit all theorems in the imported project modules. Lean stores their
transitive dependencies on axioms when it writes each module. The verifier runs
this again with private declarations and the Solution in scope. -/
public meta def Littlewood.audit : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let mut axioms : Array Name := #[]
  let mut count : Nat := 0
  let mut roots : Nat := 0
  for name in env.header.moduleNames, info in env.header.moduleData do
    if (`Littlewood).isPrefixOf name || name == `Solution then
      count := count + 1
      for decl in info.constants do
        if decl.isTheorem || decl.isAxiom then
          roots := roots + 1
          for ax in ← collectAxioms decl.name do
            unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError "Unapproved logical dependency {ax} in {decl.name}"
            unless axioms.contains ax do axioms := axioms.push ax
  if roots == 0 then throwError "No Littlewood theorems imported"
  logInfo m!"Audited {roots} theorem declarations in {count} modules. Axioms {axioms}"

run_cmd Littlewood.audit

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
