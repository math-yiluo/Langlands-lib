# Constructing a closed subspace from an ideal sheaf

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersion.ClosedSubspaceExistence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a locally ringed space X and a monomorphism j : J ⟶ 𝒪_X of sheaves of 𝒪_X-modules such that J has local generators (`SheafOfModules.LocalGeneratorsData`), `exists_closedSubspaceData` proves that `ClosedSubspaceData X J j` is nonempty, and `closedSubspace` is a choice of such data. The instance `closedSubspace_isClosedImmersion` records that its inclusion is a closed immersion. The underlying space is `quotientSupport X J j`, the set of points at which no local section of J maps to a unit of the stalk of 𝒪_X. `quotientSupport_isClosed` shows that it is closed, as the intersection of the complements of the basic opens of the sections j(s).

The structure sheaf comes from `quotientRingPresheaf`, the sectionwise quotient of 𝒪_X by `quotientIdeal`, the ideal spanned by the image of j, and from its sheafification `quotientRingSheaf`. Off the support its stalks are terminal; on the support they are nontrivial local rings. The quotient map `quotientRingSheafMap` is surjective on all stalks and local on the support. For any `AlgebraicStructureType` with colimits and a final object, `closedSupport_essImage_of_terminal_stalks` shows that a sheaf whose stalks off a closed set Z are terminal is the direct image of a sheaf on Z. Its sections over opens inside X ∖ Z are terminal, so restriction from U ∪ (X ∖ Z) to U is an isomorphism (`closedSupport_isIsoRestriction`), and the sheaf on Z takes V to the sections over W ∪ (X ∖ Z) for an open W of X with W ∩ Z = V. Applied to `quotientRingSheaf`, this gives `quotientSupportSpaceData`, a locally ringed space on the subspace `quotientSupport X J j` whose direct image is `quotientRingSheaf`, and a morphism of locally ringed spaces from it to X.

The induced map `supportStructureMap` from 𝒪_X to this direct image is an epimorphism, being locally surjective, and it kills j. A section that it kills lies locally in the image of j, so the lift of j to its kernel is an isomorphism (`ideal_kernelLift_isIso`, which uses that j is a monomorphism). Hence the direct image is the cokernel of j, the local generators of J transport to the kernel, and the datum records both compatibilities with j.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01HN](https://stacks.math.columbia.edu/tag/01HN) | `closedSubspace` |  |
| [01HM](https://stacks.math.columbia.edu/tag/01HM) | `closedSubspace` | the construction of the example: the subspace is the support of the quotient |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersion/ClosedSubspaceExistence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
