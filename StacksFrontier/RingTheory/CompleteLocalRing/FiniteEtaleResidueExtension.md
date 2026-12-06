# Finite local algebras over a complete local ring

Module `StacksFrontier.RingTheory.CompleteLocalRing.FiniteEtaleResidueExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a Noetherian complete local ring and `S` an `R`-algebra in the same universe, finite as an `R`-module and local. `IsNoetherianCompleteLocalRing.of_finite_of_isLocalRing` gives that `S` is Noetherian and complete for its own maximal ideal. Decompose the finite algebra as a finite product of Noetherian complete local rings (Stacks 0325); locality and nontriviality of `S` force exactly one factor. Transport completeness and the maximal ideal along the resulting ring isomorphism. No étaleness or residue-field realization is needed for the assertion.

The module docstring also announces a finite étale extension realising a prescribed finite separable extension of the residue field; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/CompleteLocalRing/FiniteEtaleResidueExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `exists_finite_etale_isNoetherianCompleteLocalRing_residueField`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
