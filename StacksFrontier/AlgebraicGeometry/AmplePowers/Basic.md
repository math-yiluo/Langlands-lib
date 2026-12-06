# Nonvanishing and the ampleness condition for a family of powers

Module `StacksFrontier.AlgebraicGeometry.AmplePowers.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any `𝒪_X`-module `M` and global section `s`, `Stacks.Ample.nonvanishingLocus` is the set `X_s` of points `x` with `s_x ∉ 𝔪_x M_x`; it is not shown to be open here. It is empty for the zero section. For a global function `r`, `nonvanishingLocus_smul` gives `X_{r s} = D(r) ∩ X_s`, since multiplication by a nonunit sends the germ into the maximal-ideal multiple and multiplication by a unit preserves membership. A module isomorphism preserves the locus (`nonvanishingLocus_congr`).

`IsAmpleForPowers` is defined for an explicit integer-indexed family of modules. It requires quasi-compactness and, through every point, an affine open equal to the nonvanishing locus of a global section in some positive degree. `isAmpleForPowers_iff` unfolds this, and `IsAmpleForPowers.exists_affine_nonvanishingLocus` gives the pointwise witness. For an arbitrary family the definition does not assert it comes from the powers of an invertible module, and it carries no invertibility hypothesis. The module docstring also lists the equivalence with the form of Tag 01PS in which `X_s` is an open set, and the invariance of the predicate under isomorphisms of the family; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmplePowers/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 8 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.Ample.IsAmpleForPowers.compactSpace`, `Stacks.Ample.isAmpleForPowers_congr`, `Stacks.Ample.isAmpleForPowers_iff_isOpen`, `Stacks.Ample.nonvanishingLocus_add_subset`, `Stacks.Ample.nonvanishingLocus_neg`, `Stacks.Ample.nonvanishingLocus_smul_subset`, `Stacks.Ample.Γgerm_ne_zero_of_mem_nonvanishingLocus`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
