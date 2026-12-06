# Leray acyclicity and short exact sequences

Module `StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : A ⥤ B be additive between abelian categories with chosen derived categories and enough injectives in A. For a bounded-below cochain complex K whose terms all satisfy `F.stacksRightAcyclic`, `isIso_totalRightDerivedUnit_app_of_rightAcyclic` (Leray's acyclicity lemma) proves that F(K) ⟶ RF(K) is invertible in D⁺(B). The termwise split sequence of stupid truncations in degrees ≥ n+1 and ≤ n (`stupidTruncShortComplex`, `stupidTruncSplitting`) gives a distinguished triangle (`stupidTruncTriangleh_distinguished`, `stupidTruncTrianglehPlus_distinguished`). Induction with these triangles proves the bounded case from single complexes; then in each degree the upper stupid truncation can be omitted by the lower cohomological bound on RF. The more general `isIso_app_of_plus` assumes the required bound and a triangulated structure on the derived functor; for the chosen RF the bound is `isGE_rightDerivedFunctorPlus_obj`.

For left exact F, `rightAcyclic_and_shortExact_map_of_shortExact` treats 0 ⟶ X ⟶ Y ⟶ Z ⟶ 0: if X is right acyclic and either Y or Z is right acyclic, all three are; if Y and Z are right acyclic, the same follows when F(Y) ⟶ F(Z) is epic. In each case the image sequence is short exact. This follows from the long derived sequence and the positive-degree vanishing criterion. The same file gives the bounded-below right derived functor's exactness (`stacks_isTriangulated_rightDerivedFunctorPlus`, with the shift comparison `commShiftRightDerivedFunctorPlus`) and, for left exact F, the natural isomorphism F ≅ Hⁱ(RF((−)[i])) for each i ∈ ℤ (`isoRightDerivedPlusSingle`).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 7.9.6 | `stupidTruncShortComplex` | partial |
| SGA | 4½ Etat_0 1.2.4 | `stupidTruncTriangleh_distinguished` | special case |
| SGA | 4 XVII 1.2.7 | `isIso_totalRightDerivedUnit_app_of_rightAcyclic` | enough injectives (RF) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/Leray.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 63 declarations of the source file 60 are kept. The 3 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.homologyUnitAppSingle`, `CategoryTheory.Functor.isIso_homologyUnitAppSingle`, `CategoryTheory.Functor.isoRightDerivedPlusSingle_hom_app`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Functor.isTriangulated_rightDerivedFunctorPlus` is `CategoryTheory.Functor.stacks_isTriangulated_rightDerivedFunctorPlus` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
