# Nonvanishing of pulled-back sections

Module `StacksFrontier.AlgebraicGeometry.PullbackSections.Nonvanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : Y ⟶ X of locally ringed spaces, the nonvanishing locus of the pullback of a global section of a sheaf of modules is the inverse image of its nonvanishing locus on X.

- `Stacks.SheafOfModules.modulePullbackSection` sends a global section s of L to a global section of the module pullback. It applies the unit of the pullback–pushforward adjunction to s on the top open, then restricts the result to obtain the compatible family. `modulePullbackSection_eval_top` identifies the top-open component.
- `Stacks.SheafOfModules.preimage_nonvanishingLocus` states the equality of loci for an arbitrary module sheaf L on X and global section s.
- `mem_maximalIdeal_smul_iff_tmul` supplies the local algebra step. For a local homomorphism A → B of local rings and an A-module M, m belongs to 𝔪ₐM exactly when 1 ⊗ m belongs to the maximal ideal of B times the tensor product B ⊗ M over A.

The stalk formula for pullback carries the germ of the pulled-back section to 1 ⊗ the germ of s. After quotienting by the maximal ideals, the algebra lemma follows from faithful flatness of the induced extension of residue fields. Transport of ideal multiples along the stalk isomorphism then gives the equality pointwise.

Nonvanishing here means that the germ has nonzero image in the fibre, the quotient of the stalk module by its maximal-ideal multiple. The local homomorphism hypothesis on stalks comes from the morphism of locally ringed spaces.

The result is Stacks Project Tag 0H78. The stalk formula is Tag 0098, and the file also cites Tag 01CY.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0H78](https://stacks.math.columbia.edu/tag/0H78) | `preimage_nonvanishingLocus` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PullbackSections/Nonvanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
