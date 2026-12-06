# Ascent of normality along smooth and étale morphisms

Module `StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In an affine scheme `X`, normality is equivalent to normality of the ring `Γ(X,⊤)` (`AlgebraicGeometry.isNormalRing_appTop_of_isNormal`, `AlgebraicGeometry.isNormal_of_isNormalRing_appTop`). `AlgebraicGeometry.IsNormal.of_openCover` gives normality of a scheme with an open cover by normal schemes. These statements use the scheme characterization of normality by affine opens.

For a smooth morphism `f : X ⟶ Y` with normal affine target, `AlgebraicGeometry.isNormal_of_smooth_of_isAffine` proves that `X` is normal. On each member of the affine cover of `X`, the ring of sections is smooth over the normal ring `Γ(Y,⊤)` and is therefore normal. `AlgebraicGeometry.isNormal_of_smooth` removes the affine hypothesis by pulling back an affine open cover of `Y` and using locality on `X`. Since étale morphisms are smooth, `AlgebraicGeometry.isNormal_of_etale` gives the étale case.

Normality is the library's `IsNormal`: every local ring is an integrally closed domain. The module docstring announces descent of normality along flat morphisms and its locality in the étale topology (Tag 034F); the file holds only the ascent results above.

Reference: Stacks Project, Tag 033C.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BQL](https://stacks.math.columbia.edu/tag/0BQL) | `isNormal_of_etale` | normality |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 X 8.4 | `isNormal_of_smooth_of_isAffine` | special case |
| SGA | 3 X 8.9 | `isNormal_of_smooth` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/Normal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 6 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isClosedUnderIsomorphisms_isNormal`, `AlgebraicGeometry.isLocal_isNormal_etalePrecoverage`, `AlgebraicGeometry.isNormal_of_forall_exists_flat`, `isDomain_and_isIntegrallyClosed_of_faithfullyFlat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 6 others belong to declarations left out.
