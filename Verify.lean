import IP
import Lean.Util.CollectAxioms

/-! Run `lake env lean Verify.lean` after `lake build` to inspect the theorem
and two of its main ingredients. The audit checks their transitive axioms. -/

#check IP.theorem_1_4_torus
#check IP.sobolevWeightedFourierIso
#check IP.WickFlow.Shapes.weighted_graph_tail

open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``IP.theorem_1_4_torus, ``IP.sobolevWeightedFourierIso,
      ``IP.WickFlow.Shapes.weighted_graph_tail] do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{decl} depends on unexpected axiom {axiomName}"
    logInfo m!"{decl} uses {axioms.toList}"
