# Relative very ampleness with a specified twist

Module `StacksFrontier.AlgebraicGeometry.RelativeVeryAmpleTwist.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded sheaf algebra A on S, `IsDegreeOneTwist` asks that a module M on relative Proj restrict over each affine base open to the transported ordinary `𝒪(1)`. For an invertible module L on X, `Stacks.Tag01VMRelativeVeryAmple.IsRelativelyVeryAmple` requires an immersion `i : X ⟶ Proj_S(Sym E)` over S for some quasi-coherent E, and `L ≅ i^*M` for an invertible M satisfying that condition; here `symAlgebra E` is Sym(E) as graded-algebra data on S. The symmetric algebra is generated in degree one on every affine base open by `adjoin_symAlgebra_eq_top`.

Given `ProjOneBasisClause`, `hasRelativeBasisImmersion_of_isRelativelyVeryAmple` transports the basis of nonvanishing opens on the affine Proj charts to a relative basis immersion. If `X → S` is also quasi-compact, `isRelativelyAmple_of_isRelativelyVeryAmple` deduces relative ampleness from this basis. The basis clause remains an explicit premise. The chart step is `isBasisNonvanishing_preimage_of_isDegreeOneTwist`, which moves the nonvanishing-basis clause from 𝒪(1) on Proj(A(V)) to any invertible degree-one twist on the inverse image of V, for A generated in degree one on affine opens, along the chart isomorphism and the twist isomorphism.

The module docstring also announces an introduction rule for the predicate and its comparison with an older predicate built from twist data; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeVeryAmpleTwist/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 7 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Tag01VMRelativeVeryAmple.isDegreeOneTwist_piece_one`, `Stacks.Tag01VMRelativeVeryAmple.isRelativelyAmple_of_hasRelativeVeryAmpleTwist'`, `Stacks.Tag01VMRelativeVeryAmple.isRelativelyVeryAmple_of_hasRelativeVeryAmpleTwist`, `Stacks.Tag01VMRelativeVeryAmple.isRelativelyVeryAmple_of_immersion`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
