import Orbit
import Sharp
import Goldbach19
import LC18PivotSeal
import Lean.Util.CollectAxioms

/- Fail the build if a main theorem transitively depends on any axiom
outside Lean's standard trio. Quoted identifiers must resolve by name. -/
run_cmd do
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``LC18TriProof.result, ``Goldbach19.sameStep, ``Goldbach19.sameRun,
               ``Goldbach19.result, ``Goldbach19.bound, ``Goldbach19.firstOutput,
               ``LC18PivotSeal.result, ``Sharp.determined, ``Sharp.earliest,
               ``Orbit.counter] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless permitted.contains ax do
        throwError "{decl} depends on an unexpected axiom: {ax}"
    Lean.logInfo m!"{decl} uses {axioms}"
