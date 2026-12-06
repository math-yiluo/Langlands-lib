# Variance of the internal hom of presheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.InternalHomVariance`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a presheaf of commutative rings on a category `C`. In the internal Hom at `U`, the morphisms are maps of restricted presheaves of modules on `C/U`. `Stacks.PresheafOfModules.InternalHom.internalHomMapLeft` acts contravariantly by precomposition, and `internalHomMapRight` acts covariantly by postcomposition. They are linear on each slice and commute with restriction. `internalHomSecondFunctor` bundles the second-variable action into an endofunctor, with identity and composition checked componentwise.

For a morphism `f : A ⟶ internalHom O B G`, `pairing` takes `a ∈ A(U)` and `b ∈ B(U)`, and applies the identity-object component of `f_U(a) : B|_U ⟶ G|_U` to `b`. The pairing is bilinear and natural under restriction. The map `transposeHom` constructs `B ⟶ internalHom O A G` by interchanging the arguments, using restrictions of a section of `B` at all objects of the slice. `transposeHom_involutive` proves that transposing twice recovers `f`, by naturality and evaluation on slice sections.

## Watch for

The transposition uses module universe `max u v` for object universe `u` and morphism universe `v` of `C`. The second-variable endofunctor uses `max u v w m`, with `w` the ring universe. No sheaf hypothesis is imposed. The module docstring also announces the functor in the first variable and the preservation statements of Tag 03EN (colimits in the first variable to limits, limits in the second); they are not in this file.

References: Stacks Project, Tags 03EN, 03EJ and 03EM.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/InternalHomVariance.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 14 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
