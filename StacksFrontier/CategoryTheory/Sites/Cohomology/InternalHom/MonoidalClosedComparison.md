# Comparison of the monoidal-closed Hom and the slice Hom sheaf

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.MonoidalClosedComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed site `RingedSite.{u, v, max u v}` with weak sheafification of abelian-group sheaves and its locally bijective characterization, and let F, G be sheaves of `O`-modules in universe `max u v`. `ihomIsoInternalHomSheaf` identifies `(ihom F).obj G`, the internal hom of the monoidal closed structure on sheaves of modules, with `internalHomSheaf X F G`, whose sections over U are the module morphisms F|_U ⟶ G|_U on the slice (Tag 03EM). It is the library's identification `Stacks.SheafOfModules.InternalHom.ihomIsoInternalHom` at F, G: both are right adjoints of tensoring with F (Tag 03EO). This is a comparison of sheaves, not of Hom complexes.

The module docstring also announces the isomorphism of the two internal-hom functors out of F; only the object-level isomorphism is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/MonoidalClosedComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.ihomIsoInternalHomSheafFunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
