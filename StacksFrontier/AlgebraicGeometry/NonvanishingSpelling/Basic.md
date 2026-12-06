# Nonvanishing loci on a scheme and its underlying ringed space

Module `StacksFrontier.AlgebraicGeometry.NonvanishingSpelling.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module M on X, `toSheafOfModules` reads it on the underlying ringed space without changing the sheaf. `sectionsEquiv` evaluates a compatible family of sections on the whole space, and its inverse restricts the global section to each open. The two constructions of `𝔪_xM_x` in `maximalSmul_eq` and the corresponding loci in `nonvanishingLocus_eq` agree definitionally. `nonvanishingLocus_symm_eq` reads the equality starting from a global section.

With M invertible, `isInvertible_toRingedSpace` supplies the equivalent ringed-space instance in its scope, and `nonvanishingOpen_eq` and `nonvanishingOpen_symm_eq` compare the bundled opens. `mem_nonvanishingOpen_iff` tests membership by nonzero class in `M_x/𝔪_xM_x`. `stalkNonvanishingLocus_eq` and `stalkNonvanishingLocus_symm_eq` also compare with the locus defined using the separately constructed stalk-module action, via equality of the maximal-ideal submodules. These last equalities of loci do not require M to be invertible.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NonvanishingSpelling/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
