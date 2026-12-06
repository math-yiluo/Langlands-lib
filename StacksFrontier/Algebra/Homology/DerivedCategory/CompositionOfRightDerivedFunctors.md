# The acyclicity criterion for the bounded below derived comparison

Module `StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : C ⥤ D and G : D ⥤ E be additive functors of abelian categories with chosen derived categories, and suppose C and D have enough injectives. `CategoryTheory.Functor.rightComparisonUnit` (componentwise `rightComparisonUnit_app`) composes G(F(K)) ⟶ RG(F(K)) ⟶ RG(RF(K)), with the degreewise composition isomorphism. For a transformation t : R(G∘F) ⟶ RG∘RF whose factorization through the unit is this composite, `isIso_iff_rightAcyclic_obj_injective` gives invertibility exactly when F(I) is right acyclic for G (the library's `stacksRightAcyclic`) for each injective I of C.

Invertibility is detected on bounded below complexes of injectives. The stalk complex of I gives necessity; for sufficiency, the complex obtained by applying F has right-acyclic terms, so Leray's acyclicity lemma `stacks_isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic`, which says that a bounded below complex whose terms are right acyclic for G computes RG, applies without further replacement. The transformation t with its factorization is an input to the criterion; the file does not construct it. The module docstring lists Leray's lemma under a different name.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [015M](https://stacks.math.columbia.edu/tag/015M) | `isIso_iff_rightAcyclic_obj_injective` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 0.4 | `stacks_isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic` | more general |
| SGA | 4 XVII 1.2.7 | `stacks_isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic` | Adaptation clause for RF |
| SGA | 4½ Etat_0 4.3.1 | `isIso_iff_rightAcyclic_obj_injective` | enough injectives |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/CompositionOfRightDerivedFunctors.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Functor.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic` is `CategoryTheory.Functor.stacks_isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
