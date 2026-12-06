# Affine nonvanishing bases and ample pullback

Module `StacksFrontier.AlgebraicGeometry.SectionExtension.AmpleConsumers`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ample invertible module `L` on a scheme `X`, `isBasisAffineNonvanishing_of_isAmple` says that the affine opens `X_s`, for `s` a global section of a positive tensor power of `L`, form a basis of the topology of `X` (`Stacks.AmpleTheory.IsBasisAffineNonvanishing`).

`isAmple_pullbackModule` proves that `i^*L` is ample if `i : X' ⟶ X` is an immersion or a topological embedding and either `i` is quasi-compact or `X'` is quasi-compact. `amplePullbackGap` proves `Stacks.RelativeVeryAmple.AmplePullbackGap`: for every immersion `j : A ⟶ B` with `A` quasi-compact and every ample invertible module `N` on `B`, `j^*N` is ample. All three apply the section-ratio theorem for ample invertible modules (`isSectionRatio_of_isAmple`) to the corresponding conditional result.

The module docstring also announces the other basis statement, the characterizations of ampleness by basis properties, the basic-open statement, relative ampleness and the finite-subset statement, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionExtension/AmpleConsumers.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 3 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.SectionExtension.basicOpenIsPowNonvanishing_of_isAmple`, `Stacks.SectionExtension.basicOpenIsPow_of_isAmple`, `Stacks.SectionExtension.exists_affine_nvOpen_containing_finite_le_of_isAmple`, `Stacks.SectionExtension.isAmple_iff_compactSpace_and_isBasisAffineNonvanishing`, `Stacks.SectionExtension.isAmple_iff_compactSpace_and_isBasisNonvanishing`, `Stacks.SectionExtension.isBasisNonvanishing_of_isAmple`, `Stacks.SectionExtension.isRelativelyAmple_of_relativeTwistImmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
