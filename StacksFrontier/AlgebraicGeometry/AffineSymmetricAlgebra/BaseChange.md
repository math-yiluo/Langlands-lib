# The base-change presheaf on an affine scheme

Module `StacksFrontier.AlgebraicGeometry.AffineSymmetricAlgebra.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R` and an `R`-module `N`, the presheaf `U ↦ 𝒪(U) ⊗_R N` on `Spec R` is a presheaf of modules over the structure sheaf (`Stacks.AffineBaseChange.presheaf`). Scalars act on the first factor, and restriction tensors the corresponding `R`-linear restriction map of the structure sheaf with the identity of `N`.

The comparison `Stacks.AffineBaseChange.toTilde` with the presheaf underlying the associated sheaf sends `a ⊗ n` to `a` times the section induced by `n`. It commutes with restriction and on each basic open `D(f)` is the localization identification `R_f ⊗_R N ≅ N_f` (`bijective_toTildeₗ_basicOpen`). Since basic opens form a basis, it is locally surjective and locally injective (`isLocallySurjective_toTilde`, `isLocallyInjective_toTilde`): sections lift locally, and sections with equal images restrict to equal sections locally. The file does not assert bijectivity on arbitrary opens.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineSymmetricAlgebra/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 25 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
