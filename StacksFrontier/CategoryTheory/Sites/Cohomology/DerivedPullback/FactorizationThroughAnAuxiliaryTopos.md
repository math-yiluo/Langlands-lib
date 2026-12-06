# Factoring a morphism of ringed topoi

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.FactorizationThroughAnAuxiliaryTopos`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ Y` (a `RingedToposSiteHom`, all universes equal), `invRing` is the inverse image `f⁻¹O_Y` of `O_Y` and `auxTopos` uses the site of `X` with that ring. `auxHomG` maps this auxiliary ringed topos to `Y` via the original site functor and the unit of the sheaf adjunction. `auxHomH` maps `X` to it by the identity on the site and the adjoint map `f⁻¹O_Y ⟶ O_X`.

`fSharp_comp` identifies the composite structure map with `f^♯` by the adjunction; `fSharpRing_comp` gives the equality after forgetting to rings. `pushforwardFactorIso` then compares the composite of the two module pushforwards with the original pushforward. `pullbackFactorIso` identifies the composite module pullback in the reverse order by uniqueness of left adjoints. The module comparisons use the indicated sheaf-composition and sheafification hypotheses. The module docstring also announces that the pullback along `auxHomH` is extension of scalars; that statement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/FactorizationThroughAnAuxiliaryTopos.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `StacksPullbackFactorization.pullbackTopos_auxHomH`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
