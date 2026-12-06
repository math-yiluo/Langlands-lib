# Functoriality in the second variable of derived change-of-rings tensor

Module `StacksFrontier.Homology.Tor.DerivedTensorFunctoriality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `φ : R →+* A` be a map of commutative rings and `f : L ⟶ N` a map of cochain complexes of A-modules. For chosen left-derived models `FL, FN : D(R) ⥤ D(A)` of extension of scalars followed by total tensoring with L, N, respectively, `exists_derivedTensorNatTrans_isIso_of_quasiIso` gives a transformation `t : FL ⟶ FN`. After precomposition with localization, composing t with the counit for FN agrees with composing the counit for FL with the ordinary tensor map induced by f. If f is a quasi-isomorphism, t is invertible ([Stacks, Tag 0BYK](https://stacks.math.columbia.edu/tag/0BYK)).

The universal property produces the transformation and its compatibility equation. On a K-flat representative both counits are invertible; scalar extension preserves K-flatness, so tensoring the extended representative with f preserves its quasi-isomorphism. Every derived object has a K-flat representative. The source and target ring universes may differ, with both module categories taken in a common universe large enough for both rings. The derived categories are the standard ones. The module docstring also announces a specialization to a single universe, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BYK](https://stacks.math.columbia.edu/tag/0BYK) | `exists_derivedTensorNatTrans_isIso_of_quasiIso` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Tor/DerivedTensorFunctoriality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `CochainComplex.DerivedTensor.exists_derivedTensorNatTrans_isIso_of_quasiIso_sameUniverse`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
