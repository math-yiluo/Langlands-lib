# Taking opposites of complexes and derived categories

Module `StacksFrontier.Algebra.Homology.DerivedCategory.Opposite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an abelian category 𝒜, Mathlib's `CochainComplex.opEquivalence` identifies the opposite of the category of cochain complexes of 𝒜 with the cochain complexes of 𝒜ᵒᵖ, degree i becoming degree −i. Under it, a morphism is a quasi-isomorphism in degree n exactly when its image is one in degree −n (`quasiIsoAt_opEquivalence_functor_map_iff`), so quasi-isomorphisms correspond (`quasiIso_opEquivalence_functor_map_iff`); both are read off the short complexes computing homology through `ShortComplex.opMap`. The short complex of the opposite complex in degree m is, as a functor, the opposite of the one of the original in degree −m (`shortComplexOpBridge`, an identity), which gives the natural isomorphism `homologyOpNatIso` between homology in degree m of the opposite complex and the opposite of homology in degree −m, and its form `homologyOpNatIso'` through the inverse functor.

Hence `opQ`, the localization Q read in opposite categories along that identification, is again a localization at the quasi-isomorphisms (`isLocalization_opQ`), and, for chosen derived categories of 𝒜 and 𝒜ᵒᵖ, the uniqueness of localizations gives the equivalence `derivedOpEquivalence` from D(𝒜)ᵒᵖ to D(𝒜ᵒᵖ), with the comparison `opQCompDerivedOpEquivalenceFunctorIso` of opQ followed by it with Q. The homology exchange `derivedHomologyOpNatIso` (with variants `derivedHomologyOpNatIso'` and `derivedHomologyOpObjIso` for degrees m, n with m + n = 0) is the complex-level one lifted along opQ. From it, `isGE_derivedOpEquivalence_functor_obj_iff` shows that the image of X is cohomologically ≥ −m exactly when X is cohomologically ≤ m. The equivalence is not shown to be triangulated.

Separately, `isLeftKanExtension_op` shows that if (LF, α) is a right Kan extension of F along L, then LF.op with the opposite transformation `opCounit LF α` is a left Kan extension of F.op along L.op; `unopUnit` turns a unit back into a counit for the proof.

The module docstring also announces the duality of homotopy categories, the dual bound exchange and the exchange of truncations; these are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/Opposite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 49 declarations of the source file 18 are kept. The 31 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
