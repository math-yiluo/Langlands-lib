# Finiteness of global functions on a proper scheme over a field

Module `StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.ReducedSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If `f : X → Spec k` is proper over a field, the induced k-algebra of global functions `Γ(X, 𝒪_X)` is finite as a k-module (`Stacks.AlgebraicGeometry.ProperSectionsGeom.moduleFinite_globalSections_of_isProper`).

Properness gives a locally Noetherian source, so the structure sheaf is coherent. Finiteness of coherent cohomology in degree zero (`finiteDimensional_cohomologyOverField_of_isProper`) transfers to global sections along the k-linear degree-zero comparison `cohomologyOverFieldZeroIsoSections`. The scheme need not be reduced or connected. The module docstring also announces the equality of dimensions of H⁰(X, 𝒪_X) and Γ(X, 𝒪_X), the decomposition of `Γ(X, 𝒪_X)` for reduced `X` into finite field extensions and its étaleness for geometrically reduced `X`; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BUG](https://stacks.math.columbia.edu/tag/0BUG) | `moduleFinite_globalSections_of_isProper` | clause (1): the global sections of an arbitrary proper scheme over a field form a finite module over that field, with no integrality, connectedness, normality, reducedness or affineness hypothesis. Finiteness of coherent cohomology over a field (Tag 02O6) plus coherence of the structure sheaf (Tag 01XZ), with the degree-zero identification of cohomology and sections supplied here from left exactness of global sections. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperSectionsGeom/ReducedSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProperSectionsGeom.etale_globalSections_of_geometricallyReduced`, `Stacks.AlgebraicGeometry.ProperSectionsGeom.finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections`, `Stacks.AlgebraicGeometry.ProperSectionsGeom.globalSectionsFieldDecomposition_of_isReduced`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
