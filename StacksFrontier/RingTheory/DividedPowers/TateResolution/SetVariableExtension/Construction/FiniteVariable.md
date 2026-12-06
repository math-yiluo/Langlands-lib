# Constructing finite-variable stages

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.SetVariableExtension.Construction.FiniteVariable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `GradedDPAlgebra R` bundles a type with ring and `R`-algebra structures, an ℕ-grading, strict graded commutativity and divided powers on the positive even part; the instances are fields, to be registered locally. `GradedDPHom` is an `R`-algebra map preserving degrees and divided powers, between bundles whose carriers may lie in different universes, with `GradedDPHom.id`, `GradedDPHom.comp`, and `GradedDPHom.ext`: a morphism is determined by its algebra map.

The rest of the file is private. `oneVariableExtension` adjoins one variable of positive degree `d`: the square-zero exterior variable for odd `d`, the divided power variable for even `d`, with one mapping property for both (`oneVariableExtension_existsUnique_lift`). `iteratedVariableAlgebra` iterates it, and `finiteVariableAlgebra` adjoins the variables of a finite subset `S` of an index type `J`, with degrees `deg j > 0`. `finiteVariableAlgebra_existsUnique_lift`: a morphism on the coefficients and elements of the right degrees in the target extend to a unique morphism sending the variables to them; it is proved by induction from the one-variable case. For `S ⊆ T`, `finiteVariableMap` is the morphism fixing the coefficients and the common variables; by uniqueness it satisfies the identity and composition laws (`finiteVariableMap_self`, `finiteVariableMap_comp`), and `finiteVariableMap_injective` holds because the morphism sending the variables outside `S` to zero is a left inverse.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableExtension/Construction/FiniteVariable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 53 declarations of the source file 52 are kept. The 1 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.iteratedVariableCoefficient_injective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
