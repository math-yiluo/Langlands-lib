# Support of a finite-type module sheaf

Module `StacksFrontier.AlgebraicGeometry.DevissageNoetherian.Support`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`notMem_supp_of_germ_eq_zero` excludes a point from the support of a sheaf of modules over a sheaf of commutative rings on a topological space if the germs of a finite local generating family are zero there. These germs span the stalk, which is thus zero. `exists_isOpen_forall_map_eq_zero` takes a finite family of presheaf sections whose germs vanish at a point and finds a common neighbourhood where all their germs vanish, by shrinking for each section and intersecting the finitely many neighbourhoods.

`isClosed_supp` applies these facts to local finite generators to prove that a finite-type module sheaf has closed support. `isClosed_supp_of_isCoherent` obtains the scheme-module case from finite type of coherent modules. `isZero_of_supp_eq_empty`, for a module on a scheme, does not require finite type: empty support makes every stalk zero, so sections coincide by the sheaf separation property and all section groups are zero. The two reformulations for the Noetherian induction that the module docstring lists are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DevissageNoetherian/Support.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.DevissageNoetherian.forall_isClosed_supp`, `Stacks.AlgebraicGeometry.DevissageNoetherian.forall_isZero_of_supp_eq_empty`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
