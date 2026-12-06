# Objects at which the unit or counit is invertible

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.CohomologicalDescent.UnitAndCounitIsomorphisms`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an adjunction F ⊣ G, `unitIsIso` is the class of objects K at which the unit `K ⟶ G(F K)` is invertible and `counitIsIso` the class of objects at which the counit `F(G K) ⟶ K` is invertible. `stacks_isIso_counit_app_obj_of_isIso_unit_app`: if the unit at K is invertible, so is the counit at F K, by the triangle identity.

`fullyFaithfulιCompLeftAdjoint`: F is fully faithful on the unit class; the preimage of `g : F K ⟶ F L` is the morphism adjoint to g followed by the inverse of the unit at L. `fullyFaithfulιCompRightAdjoint` is the dual statement for G on the counit class. These are variants of Tags 0D7Q and 0D7R for an arbitrary adjunction. `fullyFaithfulιCompLeftAdjointOfLE` and `fullyFaithfulιCompRightAdjointOfLE` give the same conclusions for any class P ≤ `unitIsIso`, respectively Q ≤ `counitIsIso`.

The module docstring also announces that the two classes are closed under isomorphisms and retracts, saturated and triangulated, and that F carries the first into the second; these statements are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0D7Q](https://stacks.math.columbia.edu/tag/0D7Q) | `unitIsIso` | variant: the subcategory of objects at which the unit is invertible, for an arbitrary adjunction F ⊣ G; the tag, for the derived adjunction Lf^* ⊣ Rf_* of a morphism of ringed topoi, is Stacks.Cohomology.CohomologicalDescent.unitIsIso_saturated_triangulated_fullyFaithful |
| [0D7R](https://stacks.math.columbia.edu/tag/0D7R) | `counitIsIso` | variant: the subcategory of objects at which the counit is invertible, for an arbitrary adjunction F ⊣ G; the tag, for the derived adjunction Lf^* ⊣ Rf_* of a morphism of ringed topoi, is Stacks.Cohomology.CohomologicalDescent.counitIsIso_saturated_triangulated_fullyFaithful |
| [0D7Q](https://stacks.math.columbia.edu/tag/0D7Q) | `fullyFaithfulιCompLeftAdjoint` | variant: the left adjoint is fully faithful on the unit subcategory, for an arbitrary adjunction F ⊣ G; the tag, for the derived adjunction Lf^* ⊣ Rf_* of a morphism of ringed topoi, is Stacks.Cohomology.CohomologicalDescent.unitIsIso_saturated_triangulated_fullyFaithful |
| [0D7R](https://stacks.math.columbia.edu/tag/0D7R) | `fullyFaithfulιCompRightAdjoint` | variant: the right adjoint is fully faithful on the counit subcategory, for an arbitrary adjunction F ⊣ G; the tag, for the derived adjunction Lf^* ⊣ Rf_* of a morphism of ringed topoi, is Stacks.Cohomology.CohomologicalDescent.counitIsIso_saturated_triangulated_fullyFaithful |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 I 6.4 | `fullyFaithfulιCompRightAdjoint` | more general |
| SGA | 4 I 5.6 | `fullyFaithfulιCompLeftAdjointOfLE` | iii⇒ii |
| SGA | 4 I 6.4 | `fullyFaithfulιCompLeftAdjointOfLE` | more general |
| SGA | 4 IV 4.3.5 | `fullyFaithfulιCompLeftAdjointOfLE` | partial |
| SGA | 4 Vbis 2.2.5 | `fullyFaithfulιCompLeftAdjointOfLE` | partial |
| SGA | 4 Vbis 2.4.9 | `fullyFaithfulιCompLeftAdjointOfLE` | partial |
| SGA | 4 I 6.4 | `fullyFaithfulιCompRightAdjointOfLE` | more general |
| SGA | 4 IV 9.1.1 | `fullyFaithfulιCompRightAdjointOfLE` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnitAndCounitIsomorphisms.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 7 are kept. The 9 left out are not needed by the results for which the extract is made: `CategoryTheory.Adjunction.counitIsIso_isSaturated`, `CategoryTheory.Adjunction.counitIsIso_isStableUnderRetracts`, `CategoryTheory.Adjunction.counitIsIso_isTriangulated`, `CategoryTheory.Adjunction.isClosedUnderIsomorphisms_counitIsIso`, `CategoryTheory.Adjunction.isClosedUnderIsomorphisms_unitIsIso`, `CategoryTheory.Adjunction.unitIsIso_isSaturated`, `CategoryTheory.Adjunction.unitIsIso_isStableUnderRetracts`, `CategoryTheory.Adjunction.unitIsIso_isTriangulated`, `CategoryTheory.Adjunction.unitIsIso_le_counitIsIso_inverseImage`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Adjunction.isIso_counit_app_obj_of_isIso_unit_app` is `CategoryTheory.Adjunction.stacks_isIso_counit_app_obj_of_isIso_unit_app` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
