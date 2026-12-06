# Finite type on open covers and on affine opens

Module `StacksFrontier.AlgebraicGeometry.CoherentTFAE.Local`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion `f : X ⟶ Y`, `Stacks.AlgebraicGeometry.CoherentTFAE.generatingSectionsRestrict` restricts generating sections of a module sheaf on `Y`, without changing the index type. This uses the colimit-preserving restriction functor and its identification of the unit module. For an open `U ⊆ X`, `generatingSectionsOver` passes from the restricted sheaf on `U` to the corresponding sheaf on the slice over `U`, also preserving the index type. Given generators on each member of an open cover, `localGeneratorsDataOfRestrict` bundles them into local generators. If each family is finite, `isFiniteType_of_restrict_generatingSections` proves finite type on `X`.

For an affine open `U`, `specRestrict F hU` reads `F|_U` on `Spec Γ(X,U)`, and `specModule F hU` is its module of global sections. If `F` is quasi-coherent, `restrictIsoSpecTilde` identifies `F|_U` with the sheaf associated to that module, pulled back along the affine-open isomorphism. It uses the quasi-coherent tilde comparison on the spectrum and the compatibility of restriction with that pullback.

For a quasi-coherent module sheaf on a spectrum, `finite_moduleSpecΓ_of_generatingSections` says that a finite family of global generating sections makes its module of global sections finite. It transports the epimorphism from the finite free sheaf along the tilde comparison and uses the affine finiteness lemma. `finite_specModule_of_generatingSections` applies this after moving a finite generating family on an affine open to its spectrum. These last two results require generating sections on the entire open in question, not merely a local generating family.

Reference: Stacks Project, Tag 01XZ.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentTFAE/Local.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
