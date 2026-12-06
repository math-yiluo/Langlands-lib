# Derived evaluation and its model on complexes

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedEvaluation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X = (C, O)` (universes `RingedSite.{u, u, u}`, under sheafification of abelian sheaves with `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable, existence of all total tensor complexes and a derived category of `O`-modules), a derived tensor product datum `T` and a derived internal Hom datum `Hd`, the file builds pieces of the evaluation morphism `RSheafHom(L, M) ⊗ᴸ K ⟶ RSheafHom(RSheafHom(K, L), M)`.

- `homComplexDerivedEvaluation X T K L M`: for arbitrary complexes `K`, `L`, `M`, the evaluation morphism of internal Hom complexes, read in the derived category after the canonical map `T.toTensor` from the derived tensor product to the ordinary total tensor complex. No K-flatness is assumed.
- `derivedEvaluationOnKInjectiveModel X T Hd K L M`: for `L` and `M` K-injective and `K` arbitrary, the morphism `RSheafHom(QL, QM) ⊗ᴸ QK ⟶ RSheafHom(RSheafHom(QK, QL), QM)` obtained from the previous one through the K-injective model comparisons `Hd.homComparison`.
- `derivedEvaluationSourceComparison X T Hd A B C hA`: for `A` K-flat and `C` K-injective, an isomorphism of `RSheafHom(QB, QC) ⊗ᴸ QA` with the class of the total tensor complex `Tot(SheafHom(B, C) ⊗ A)`, built from `Hd.homComparison` and the K-flat comparison `T.comparisonRight`. `derivedEvaluationSourceComparison_hom` writes its forward map as the induced derived tensor map, then `T.toTensor`, then the comparison of the two spellings of the total tensor complex.

The module docstring also announces the evaluation morphism for arbitrary objects of `D(O)`, its computation on representatives and its naturality in the three objects; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedEvaluation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 4 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
