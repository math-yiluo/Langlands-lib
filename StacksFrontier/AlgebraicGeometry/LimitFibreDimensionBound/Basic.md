# Local dimension bounds under embeddings of fibres

Module `StacksFrontier.AlgebraicGeometry.LimitFibreDimensionBound.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an inducing map `e : A → B` of topological spaces and `a ∈ A`, `topologicalKrullDimAt_le_of_isInducing` bounds the local Krull dimension `stacksTopologicalKrullDimAt` at a (the infimum of the Krull dimensions of open neighbourhoods) by that at `e(a)`. Every open neighbourhood of `e(a)` pulls back to a neighbourhood of a; the restricted inducing map bounds its dimension, and one takes the infimum over neighbourhoods.

For a closed immersion of schemes h : P ⟶ Q and morphisms q : Q ⟶ T and p : P ⟶ T with h ≫ q = p, `fiberDimensionAt_le_of_isClosedImmersion` bounds the local dimension of the p-fibre at z by that of the q-fibre at `h(z)`. The scheme fibres are read as topological point preimages, and the restricted closed embedding is inducing. No inverse-limit or finite-type hypotheses enter these inequalities. The results on inverse systems of morphisms and the fibre-dimension bound of Tag 05M5, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitFibreDimensionBound/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 2 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
