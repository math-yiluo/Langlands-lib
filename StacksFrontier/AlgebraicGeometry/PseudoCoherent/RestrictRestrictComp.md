# Composition of restrictions to nested opens

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.RestrictRestrictComp`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open V of the open subspace X|U and the corresponding ambient open W ⊆ U (`CorrespondingOpens`), `tripleRestrictIso` identifies restriction to U and then to V, followed by the comparison functor `compare` from the twice-restricted space to X|W, with restriction directly to W.

Single restriction (`restrictModules_eq_pushforward`) and the two- and three-functor composites (`double_eq`, `triple_eq`, `tripleRestrict_eq`) are each, by definition, one pushforward along a continuous functor on open sites (`doubleOpens`, `tripleOpens`) and a map of structure sheaves (`doubleData`, `tripleData`). `tripleOpensIso` identifies the inclusion of the opens of W with `tripleOpens`, since both have the same images in X, and transported along it `tripleData` becomes the identity of 𝒪_{X|W} (`tripleData_eq`). This yields a natural isomorphism of underived restriction functors.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 III 1.9.2 | `isContinuous_doubleOpens` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictRestrictComp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
