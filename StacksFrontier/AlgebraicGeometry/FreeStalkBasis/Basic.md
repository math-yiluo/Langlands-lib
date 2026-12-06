# The canonical basis of the stalk of a free sheaf

Module `StacksFrontier.AlgebraicGeometry.FreeStalkBasis.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a sheaf of rings on a topological space X, x a point and I a type. `exists_stalkBasis_germ_freeSection` says that the stalk at x of the free sheaf of modules `SheafOfModules.free I` has an O_x-basis indexed by I whose i-th member is the germ at x of the tautological global section `SheafOfModules.freeSection i`. So the stalk is free on the germs of its own generators, not just abstractly isomorphic to I →₀ O_x. I need not be finite.

The proof notes that the morphism from the free sheaf determined by the sections `freeSection i` is the identity, hence an isomorphism, and applies `AlgebraicGeometry.exists_stalkBasis_of_isIso_freeHom`, which gives such a basis for any family of global sections whose generating morphism is an isomorphism.

The general statement for trivializing families of sections and its finite-sum form, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FreeStalkBasis/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.exists_bijective_sum_smul_germ_of_isIso_freeHom`, `Stacks.SheafOfModules.exists_stalkBasis_of_generatingSections`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
