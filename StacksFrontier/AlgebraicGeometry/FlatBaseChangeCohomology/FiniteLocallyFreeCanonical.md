# Twisted units and cohomology pullback over affine bases

Module `StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.FiniteLocallyFreeCanonical`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a cartesian square `IsPullback p k iX q` with S and T affine, write `p : Y ⟶ X` and `k : Y ⟶ T`. `homOfSections` assembles compatible linear maps on the sections over all opens into a morphism of modules. `twistedUnit` is the unit F ⟶ p_* p^* F followed by multiplication by the pullback along k of a function b ∈ Γ(T, 𝒪_T). When q is finite locally free and F is quasi-coherent, `sectionsBaseChangeEquiv` identifies the sections of p^* F over p⁻¹(U) with `Γ(T, ⊤) ⊗_{Γ(S, ⊤)} Γ(F, U)`, for every open U of X.

`cohomologyPullback` uses the map on cohomology induced by the unit and the affine pushforward comparison to give Hⁿ(X, F) ⟶ Hⁿ(Y, p^* F), linear via restriction of scalars. The projection p is affine by base change. `cohomologyIsoPushforward_hom_naturality` makes the affine cohomology comparison natural in the module, via the comparison on acyclic single complexes. `smul_cohomologyPullback` computes multiplying the resulting cohomology class by k^* b as cohomology applied to the twisted unit, followed by the same comparison. The base-change map `B ⊗_A Hⁿ(X, F) ⟶ Hⁿ(Y, p^* F)`, the traces and the isomorphism of Tag 0CKW announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/FiniteLocallyFreeCanonical.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 47 declarations of the source file 20 are kept. The 27 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
