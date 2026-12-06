# Graded polynomial substitution under a change of basis

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceSubstitution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let k be a commutative ring and `b, b′` two bases of a k-module V, both indexed by `Fin (n + 1)`. `basisChangeGradedHom` is the graded ring endomorphism of `k[T₀, …, Tₙ]` obtained by reading a polynomial as `b′`-coordinates of an element of `Sym_k V` and then taking its `b`-coordinates (`basisChangeGradedHom_apply`). In particular, `basisChangeGradedHom_X` sends `Tᵢ` to `∑ⱼ b.repr (b' i) j • Tⱼ`, by linearity of the symmetric-algebra generator and the basis expansion. `basisChangeGradedHom_C` fixes constants because the coordinate identifications are k-algebra maps.

`irrelevant_le_map_basisChangeGradedHom` verifies the irrelevant-ideal inclusion needed to apply contravariant Proj, by composing the two inclusions for the coordinate maps. The file's statements concern the substitution itself: that `Proj` of it is an automorphism, and the identity for the morphism of a family of sections, which the module docstring announces, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjectiveSpaceSubstitution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 5 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.basisChangeGradedHom_comp`, `AlgebraicGeometry.eval₂Hom_comp_basisChangeGradedHom`, `AlgebraicGeometry.fromOfGlobalSections_substitution`, `AlgebraicGeometry.isIso_map_basisChangeGradedHom`, `AlgebraicGeometry.map_basisChangeGradedHom_eq`, `AlgebraicGeometry.projectiveSpaceOfModuleIsoProjMvPolynomial_inv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
