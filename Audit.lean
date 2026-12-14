import ProductGap
import Lean.Util.CollectAxioms
import Lean.Elab.Command

#print ProductGap.fractionProduct
#check ProductGap.minLength_spec
#check ProductGap.unbounded_savings
#check ProductGap.savings_diverges
#check ProductGap.unbounded_savings_rat
#print axioms ProductGap.minLength_spec
#print axioms ProductGap.unbounded_savings
#print axioms ProductGap.savings_diverges
#print axioms ProductGap.unbounded_savings_rat

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for result in [``ProductGap.minLength_spec, ``ProductGap.unbounded_savings,
      ``ProductGap.savings_diverges, ``ProductGap.unbounded_savings_rat] do
    for dependency in ← collectAxioms result do
      unless allowed.contains dependency do
        throwError "Unexpected axiom in {result}: {dependency}"
