# Right derivation of binary biproducts

Module `StacksFrontier.Algebra.Homology.RightDerivedBiprod`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For functors `G₁ G₂ : C ⥤ D` into a preadditive category with a binary biproduct `G₁ ⊞ G₂`, `Functor.biprod_map_eq` writes `(G₁ ⊞ G₂).map h` as the sum of its two matrix entries, using `biprod.total` in the functor category and naturality of the projections. Hence the instance `Functor.additive_biprod`: a biproduct of additive functors is additive.

Now let `C` and `D` be abelian, with injective resolutions in `C`. `Functor.isZero_rightDerived_obj` shows that every right derived functor of an additive functor, degree zero included, sends a zero object to a zero object: a zero object is injective and its resolution `InjectiveResolution.self` has a zero complex. `NatTrans.rightDerived_add` and `NatTrans.rightDerived_zero` give additivity of right derivation on natural transformations between additive functors; the proof computes both sides at the chosen injective resolution and uses additivity of the homology functor.

`Functor.rightDerivedBinaryBicone` applies right derivation to the inclusions and projections of `G₁ ⊞ G₂`. Their identities and zero composites are preserved, `Functor.rightDerived_biprod_total` gives the total identity, and `Functor.rightDerivedBinaryBicone_isBilimit` makes this bicone a bilimit. With a chosen biproduct of `G₁.rightDerived n` and `G₂.rightDerived n`, `Functor.rightDerivedBiprodIso` is the resulting isomorphism `(G₁ ⊞ G₂).rightDerived n ≅ G₁.rightDerived n ⊞ G₂.rightDerived n`, by uniqueness of biproducts. Only binary biproducts are treated.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 13.7.7.4 | `Functor.isZero_rightDerived_obj` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/RightDerivedBiprod.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 10 are kept. The 2 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.rightDerivedBiprodIso_hom`, `CategoryTheory.Functor.rightDerivedBiprodIso_inv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
