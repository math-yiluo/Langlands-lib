# Pulling an injective-preserving functor out of right derivation

Module `StacksFrontier.CategoryTheory.Abelian.RightDerivedTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `G : C ⥤ C'` be an additive functor between abelian categories with injective resolutions, preserving homology and injective objects. `mapInjectiveResolutionIso` identifies, in the homotopy category, the image under `G` of the chosen injective resolution of `X` with the chosen resolution of `G(X)`, both being injective resolutions of `G(X)`. Its naturality (`mapInjectiveResolutionIso_inv_naturality`) rests on `mapInjectiveResolution_desc_comm`: the image of the descent of `f` is a descent of `G.map f`.

`rightDerivedToHomotopyCategoryIso` assembles these into `G.rightDerivedToHomotopyCategory ≅ G ⋙ injectiveResolutions C'`, and `compRightDerivedToHomotopyCategoryIso` postcomposes with any additive `F : C' ⥤ D` into an abelian category. Taking degree-`n` homology gives `compRightDerivedIso : (G ⋙ F).rightDerived n ≅ G ⋙ F.rightDerived n`. It is `G`, not `F`, that carries the preservation hypotheses.

The module docstring also announces the special case of an equivalence `G`; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Abelian/RightDerivedTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.Equivalence.compRightDerivedIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
