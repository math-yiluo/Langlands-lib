# Trivializing an invertible sheaf by a pairing

Module `StacksFrontier.AlgebraicGeometry.PicardBaseChange.Injectivity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed space with local stalk rings, `nonempty_iso_unit_of_tensorPairing_eq_unitSection` shows that an invertible sheaf `L` is trivial if a global section of `L` and one of a tensor inverse `N` pair to `1` under a trivialization of `L ⊗ N`. The first section lies in its nonvanishing locus at every point, so it gives an isomorphism from the structure sheaf.

For an invertible module `L` on a scheme, `globalSectionsMulNegOne_smul_right` expresses linearity of the multiplication `H⁰(X, L) × H⁰(X, L^{⊗ -1}) → H⁰(X, 𝒪_X)` in its second input. `isTrivial_of_isUnit_globalSectionsMulNegOne` proves that `L` is trivial if the product of a global section of `L` and one of `L^{⊗ -1}` is a unit: rescaling the second section by the inverse unit makes the product `1`, and the first result applies. The module docstring announces the injectivity of the pullback `Pic(X) → Pic(X_B)` along a faithfully flat base change (Tags 0CDY and 0CC5), which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PicardBaseChange/Injectivity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 3 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.PicardBaseChange.faithfullyFlat_of_field`, `Stacks.AlgebraicGeometry.PicardBaseChange.finite_maximalSpectrum_of_finiteDimensional`, `Stacks.AlgebraicGeometry.PicardBaseChange.globalSectionsAlgebra`, `Stacks.AlgebraicGeometry.PicardBaseChange.injective_picardPullback_of_faithfullyFlat`, `Stacks.AlgebraicGeometry.PicardBaseChange.injective_picardPullback_of_fieldExtension`, `Stacks.AlgebraicGeometry.PicardBaseChange.injective_picardPullback_of_finiteDimensional`, `Stacks.AlgebraicGeometry.PicardBaseChange.isTrivial_of_isTrivial_pullback_of_semilocal`, `Stacks.AlgebraicGeometry.PicardBaseChange.isUnit_linearEquiv_one`.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
