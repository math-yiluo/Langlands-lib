# The finite free module of rank n as a free module

Module `StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.FiniteFreeRepresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed space X whose space, rings and modules share one universe u, and n ∈ ℕ, `finiteFreeIsoFree X n` is an isomorphism between `finiteFree X n`, the n-fold biproduct 𝒪_X^{⊕n} of the structure module, and Mathlib's free sheaf of modules `SheafOfModules.free` on the type `ULift (Fin n)`. It reindexes the biproduct along `Fin n ≃ ULift (Fin n)` and identifies a finite biproduct with the coproduct. The lift is needed because free modules are indexed by types in the module universe.

The module docstring announces finite free and finite locally free representations of objects of the derived category, their equivalence and the perfectness they imply (Tags 0BCJ and 01C6); none of this is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/FiniteFreeRepresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 1 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
