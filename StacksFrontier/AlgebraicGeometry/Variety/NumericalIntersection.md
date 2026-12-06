# Invertibility under scheme-module pullback

Module `StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any morphism `i : Z → X` of schemes and invertible `𝒪_X`-module L, `isInvertible_pullbackObj` gives invertibility of `i^*L` in the scheme-module formulation. It applies the corresponding pullback result on the underlying ringed spaces, where the module pullback is the same object. There is no closed-immersion or flatness hypothesis. The module docstring describes intersection numbers, self-intersection numbers and degrees with respect to an ample module, none of which is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 1 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 5 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
