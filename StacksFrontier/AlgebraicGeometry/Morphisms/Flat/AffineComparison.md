# Relative flatness of an associated sheaf at a prime

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Flat.AffineComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `φ : A ⟶ B` be a map of commutative rings that is the algebra map of an `A`-algebra structure on `B`, `M` a `B`-module with a compatible `A`-module structure (`IsScalarTower A B M`), and `q` a prime of `B`. `isFlatOverAt_spec_tilde_iff_flat_localizedModule` says that `tilde M` on `Spec B` is flat over `Spec A` at `q` (`IsFlatOverAt` along `Spec.map φ`) exactly when the localization `M_q` is flat as an `A`-module. The stalk of `tilde M` at `q` is identified with the localized module `M_q`, and the base stalk is a localization of `A` at `p = φ⁻¹(q)` through which the action on the stalk factors, so flatness over the base stalk and over `A` agree (`Module.flat_iff_of_isLocalization`). The translation for a morphism that the module docstring also announces is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Flat/AffineComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isFlatAt_iff_flat_localizedModule_appLE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
