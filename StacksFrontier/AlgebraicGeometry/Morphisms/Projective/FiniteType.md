# Finite type symmetric algebras and quasi-compact projective morphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Projective.FiniteType`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf graded algebra `A` and an open `U`, `finiteType_strHom_of_adjoin_eq_top` gives finite type of its section ring over the base functions. It assumes that `r ↦ r · 1` is bijective onto the degree-zero sections and that finitely many elements generate the ring over its degree-zero part. The proof factors the structure map through that part and composes finite type ring maps.

For a quasi-coherent finite type module `E`, `finiteType_strHom_symAlgebra` obtains the finite algebra generators on each affine open from finitely many module generators in degree one. Consequently `isFiniteType_symAlgebra` gives affine-local finite type of the sheaf symmetric algebra. The relative Proj quasi-compactness theorem then gives `quasiCompact_schemeProjectiveBundleToBase`; composing the bundle projection with a closed immersion gives `StacksIsProjective.quasiCompact`.

Here the geometric conclusion is quasi-compactness. The module docstring also announces that the bundle projection and every projective morphism are locally of finite type; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Projective/FiniteType.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsProjective.locallyOfFiniteType`, `Stacks.SymGraded.locallyOfFiniteType_schemeProjectiveBundleToBase`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.IsProjective.quasiCompact` is `AlgebraicGeometry.StacksIsProjective.quasiCompact` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
