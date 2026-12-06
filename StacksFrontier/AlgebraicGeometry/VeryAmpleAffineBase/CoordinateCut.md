# Reducing a finite projective immersion to a coordinate criterion

Module `StacksFrontier.AlgebraicGeometry.VeryAmpleAffineBase.CoordinateCut`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`hasImmersionTwistOver_of_generatesStalks`: a finite family of global sections generating an invertible sheaf at every stalk defines a projective-space morphism over the base with the sheaf identified with the pulled-back first twist. If every morphism having the stated chart-ratio description and structure map is an immersion, this gives `HasImmersionTwistOver f M`, an immersion with the twist property.

The file defines the coordinate-immersion condition `ProjCoordinateImmersion`, a `Prop`: for f locally of finite type and quasi-compact with ⊤ affine, every immersion α over S into the Proj of the global sections of `symAlgebra E`, E quasi-coherent, with L ≅ α^* of the degree-one twisting sheaf, admits a finite generating family of global sections of L every pinned morphism of which to projective space over S is an immersion. `projCoordinateCut_of_projCoordinateImmersion` shows that this condition implies the coordinate-cut statement `ProjCoordinateCut` needed to pass from very ampleness to the projective-space immersion. Here the coordinate-immersion condition is a hypothesis; it is proved in another file, as `Stacks.CoordinateImmersion.projCoordinateImmersion`. The module docstring also announces the reduction to finitely many degree-one coordinates; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/VeryAmpleAffineBase/CoordinateCut.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.VeryAmpleAffineBase.degreeOpen_symAlgebra_one_eq_top`, `Stacks.VeryAmpleAffineBase.exists_fin_generatesStalks_of_finset`, `Stacks.VeryAmpleAffineBase.exists_generatesStalks_of_pullback_twistingSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
