# Affine-local criteria for pseudo-coherent morphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.PseudoCoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The class `AlgebraicGeometry.PseudoCoherent` requires `RingHom.PseudoCoherent` for every induced map Γ(S, V) → Γ(X, U) with U and V affine and U contained in the inverse image of V. The instance `hasRingHomProperty_pseudoCoherent` identifies the class with the morphism property attached to that local ring-map property through `affineLocally`.

`pseudoCoherent_tfae` equates the defining condition with the existence of an affine open cover of S and, over each member, an affine open cover of its inverse image on which the section maps are pseudo-coherent. The cover criterion uses stability of the ring-map property under composition with localization away from an element. In the other direction, the affine opens contained in an open cover it (`iSup_affineOpens_subtype_eq`).

The instance `locallyOfFinitePresentation_of_pseudoCoherent` gives `LocallyOfFinitePresentation` by applying finite presentation of pseudo-coherent ring maps on the affine charts. This also gives local finite type through the Mathlib instance.

The cover equivalence treats conditions (1) and (2) of Tag 067Y. The finite-presentation instance supplies the finite-type half of condition (3), whose other half, relative pseudo-coherence of the structure sheaf, is not treated here. The module docstring also lists Zariski-locality on the target as an instance; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [067Z](https://stacks.math.columbia.edu/tag/067Z) | `PseudoCoherent` |  |
| [067Y](https://stacks.math.columbia.edu/tag/067Y) | `pseudoCoherent_tfae` | the equivalence of (1) and (2) |
| [0682](https://stacks.math.columbia.edu/tag/0682) | `locallyOfFinitePresentation_of_pseudoCoherent` |  |
| [067Y](https://stacks.math.columbia.edu/tag/067Y) | `locallyOfFinitePresentation_of_pseudoCoherent` | condition (2) implies the finite-type half of condition (3) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/PseudoCoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.pseudoCoherent_isZariskiLocalAtTarget`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
