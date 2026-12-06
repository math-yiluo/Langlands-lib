# Leray comparison for unbounded sections over an object

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPushforward.LerayForUnboundedSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For additive functors F : A ⥤ B and G : B ⥤ C between abelian categories with derived categories (A and B Grothendieck abelian), `ComputesSecond` requires the comparison for RG to be invertible on the degreewise image F(I) of each K-injective complex I. Given an isomorphism F ⋙ G ≅ H, `derivedCompIsoOfComputes` identifies RF ⋙ RG with RH under this assumption, composing the comparisons and testing on K-injectives before applying uniqueness of right derived functors. `derivedCompIso` uses the sufficient hypothesis that degreewise F preserves K-injectives.

`derivedSectionsOverObjectIsoSlice` compares derived sections over an object with derived global sections of restriction to its slice. For `f : RingedSite.Hom X Y` with site functor u, `pushforwardTopos_comp_sectionsOverObject` says that ordinary sections of f_*M over V are sections of M over u(V), as an equality of functors. `derivedSectionsOverObjectPushforwardIso` therefore gives RΓ(V, Rf_*K) ≅ RΓ(u(V), K) when f_*I computes RΓ(V, -) on every K-injective I. `derivedSectionsOverObjectPushforwardIsoOfKInjective` takes preservation of K-injectives instead.

`isKInjective_pushforwardTopos_of_exact_leftAdjoint` proves that sufficient condition whenever pushforward admits an additive exact left adjoint: adjunction reduces maps from acyclic complexes to maps from their acyclic images. `isKInjective_pushforwardTopos_of_flat` applies this when the pullback preserves finite limits (with `HasWeakSheafify` and `WEqualsLocallyBijective` on the source site), using that it is already a left adjoint.

The module docstring also announces the comparison RΓ(V, Rf_*K) ≅ RΓ(u(V), K) for flat f without further hypothesis, which is not in the file as a declaration; it follows by combining `derivedSectionsOverObjectPushforwardIsoOfKInjective` with `isKInjective_pushforwardTopos_of_flat`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 4.9 | `isKInjective_pushforwardTopos_of_flat` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/LerayForUnboundedSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 14 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.LerayUnbounded.additive_pushforwardTopos_comp_sectionsOverObject`, `Stacks.Cohomology.LerayUnbounded.derivedSectionsOverObjectPushforwardIsoOfFlat`, `Stacks.Cohomology.LerayUnbounded.isRightDerivedFunctor_derivedCompUnit`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
