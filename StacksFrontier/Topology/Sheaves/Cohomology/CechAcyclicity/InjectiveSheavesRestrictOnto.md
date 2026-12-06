# Surjective restrictions of injective sheaves

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechAcyclicity.InjectiveSheavesRestrictOnto`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a topological space X. For an injective sheaf of R-modules I and opens U′ ⊆ U, `injective_restriction_surjective` proves that the restriction map I(U) → I(U′) of the underlying presheaf of abelian groups is surjective: every section over U′ extends to U. `injective_abelian_restriction_surjective` proves the same for an injective object of `TopCat.Sheaf AddCommGrpCat X`. The space, the rings and the modules live in independent universes.

## Constructions

In `Stacks.Cohomology.InjectiveRestriction`, `supportedSubmodule M U` is the subsheaf of M whose sections over V vanish on a neighbourhood of every point of V outside U (membership is `mem_supportedSubmodule_iff`); it plays the role of the extension by zero j_!(M|_U) inside M. `directImageRestriction M U` is j_*(M|_U), the direct image along the inclusion j of U of the restriction of M, and `toDirectImageRestriction M U` is the unit M → j_*(M|_U) of the adjunction between restriction to U and direct image. `eq_zero_of_locally_zero` says that a section of a sheaf of modules vanishing near every point is zero. The namespace `Abelian` repeats the constructions for sheaves of abelian groups (`supportedSubgroup`, `supportedSheaf` with its inclusion `supportedSheafι`, `directImageRestriction`, and `toDirectImageRestriction`, given there directly by restriction maps).

## Proof

By `supportedSubmodule_toDirectImageRestriction_mono`, the inclusion of `supportedSubmodule I U′` into I followed by the unit is a monomorphism: a section in its kernel vanishes near every point of U′ by the kernel condition and near every other point by the support condition. Injectivity of I extends the inclusion of the subsheaf into I along this monomorphism to a map k : j_*(I|_{U′}) → I. A section y over U′ is also a section t of j_*(I|_{U′}) over U, and naturality of k shows that k(t) restricts to y. The abelian theorem runs the same argument in `TopCat.Sheaf AddCommGrpCat X`.

The module result is Tag 01EA.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01EA](https://stacks.math.columbia.edu/tag/01EA) | `injective_restriction_surjective` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechAcyclicity/InjectiveSheavesRestrictOnto.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
