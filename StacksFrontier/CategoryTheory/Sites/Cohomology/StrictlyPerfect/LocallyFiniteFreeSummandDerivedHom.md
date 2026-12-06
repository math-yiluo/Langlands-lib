# Derived internal Hom from a locally finite-free summand in one degree

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.LocallyFiniteFreeSummandDerivedHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module sheaf A locally a direct summand of a finite free sheaf, place A in one degree k. The theorem `strictlyPerfectHomComparison_isIso_of_isLocallyFiniteFreeSummand` identifies the ordinary internal Hom complex from this source with its derived internal Hom, for any target complex and the specified derived Hom datum. The target's K-injective augmentation induces a quasi-isomorphism of ordinary Hom complexes by the local finite-free-summand criterion.

When the site and all its slices admit weak sheafification of abelian groups with `WEqualsLocallyBijective`, invertible module sheaves (`Stacks.SheafOfModules.IsInvertible`) satisfy the local summand hypothesis, by `isLocallyFiniteFreeSummand_of_isInvertible`, using the canonical covering family that splits the invertible sheaf; so the same comparison applies to them (`strictlyPerfectHomComparison_isIso_of_isInvertible`). In particular, with the source module and the structure sheaf both placed in degree zero, derived duality is computed by the ordinary dual sheaf, not by assuming the invertible sheaf is isomorphic to its dual.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/LocallyFiniteFreeSummandDerivedHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
