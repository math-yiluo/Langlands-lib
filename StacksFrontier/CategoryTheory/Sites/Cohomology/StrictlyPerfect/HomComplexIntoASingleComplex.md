# Internal Hom into a single-degree complex

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.HomComplexIntoASingleComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site with sheafification of abelian groups and `WEqualsLocallyBijective`, for a source E with finitely many nonzero terms and a module M placed in degree n−r, `homSingleTargetDegreeIso` identifies degree n of the internal Hom complex with the internal Hom sheaf from E⁻ʳ to M. In the finite direct-sum description of the degree-n term all other summands vanish, and `internalHomSheafPostIso` (the isomorphism of internal Hom sheaves induced by an isomorphism of targets) removes the single-complex wrapper. In particular, `homStructureSheafDegreeIso` gives the degree-n term of Hom into O[0] as the Hom from E⁻ⁿ into O. By `isZero_homStructureSheafDegree` this term is zero if E⁻ⁿ is zero, and by `sheafHomComplex_structureSheaf_bounded` the whole Hom complex into O[0] has finitely many nonzero terms.

The module docstring also lists the identification of this collapse with a projection and its naturality in the source; those statements are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/HomComplexIntoASingleComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 6 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.homStructureSheafDegreeIso_hom`, `AlgebraicGeometry.RingedSite.homStructureSheafDegreeIso_naturality`, `AlgebraicGeometry.RingedSite.internalHomPre_comp_eqToHom`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
