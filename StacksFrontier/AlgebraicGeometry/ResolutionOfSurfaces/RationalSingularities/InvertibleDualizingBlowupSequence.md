# Rational surface singularities become Gorenstein after point blowups

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.InvertibleDualizingBlowupSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_singularPointBlowupChain_isGorenstein`: for a two-dimensional Noetherian normal Nagata local domain `A` defining a rational singularity and admitting a dualizing complex, there is a finite chain of blowups at singular closed points with normal stages, `Y ⟶ Spec A`, whose endpoint `Y` is Gorenstein ([Stacks, Tag 0BBV]).

It applies `exists_singularPointBlowupChain_isGorenstein_of_isDualizingComplex` to `RationalSingularitySituation.isDualizingComplex_relativeDualizingComplex_blowUp`, which says that the relative dualizing complex of a dualizing module on the blowup of a ring of Situation [Stacks, Tag 0B4W] in its maximal ideal is dualizing.

The module docstring announces an invertible dualizing module on the endpoint; that statement is not in the file, which proves only the Gorenstein conclusion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/InvertibleDualizingBlowupSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_singularPointBlowupChain_isDualizingModule_isInvertible`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
