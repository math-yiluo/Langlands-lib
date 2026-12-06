# Comparing invertibility predicates for module sheaves

Module `StacksFrontier.AlgebraicGeometry.InvertibleBridge.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of commutative rings `𝒪` on a site and a sheaf of `𝒪`-modules L, `Stacks.InvertibleBridge.isInvertible_iff` gives the equivalence of `AlgebraicGeometry.SheafOfModules.IsInvertible` and `Stacks.SheafOfModules.IsInvertible`. It reverses the imported equivalence. `Stacks.InvertibleBridge.stacksIsInvertible_of_algebraicGeometryIsInvertible` applies the forward implication with the first predicate supplied as a typeclass hypothesis. It is a theorem, not a new instance. In the imported library `AlgebraicGeometry.SheafOfModules.IsInvertible` is an abbreviation of `Stacks.SheafOfModules.IsInvertible`, so the two names denote one class, although the module docstring speaks of two copies. The passage between the two copies of the universal property `TensorLeftUniversal` and the reverse implication as a separate theorem, announced in the module docstring, are not in this file.

Stacks Project, Tag 01CS and Tag 0B8M.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InvertibleBridge/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.InvertibleBridge.algebraicGeometryIsInvertible_of_stacksIsInvertible`, `Stacks.InvertibleBridge.tensorLeftUniversalOfTensorInvertible`, `Stacks.InvertibleBridge.tensorLeftUniversalToTensorInvertible`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
