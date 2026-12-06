# Sheafification of the cohomology presheaf

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedCategory.CohomologyPresheafSheafification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space in `TopCat.{u}`, O a sheaf of rings on X with values in `RingCat.{u}`, and K an object of the unbounded derived category D(O) of sheaves of O-modules. The derived categories of sheaves of O-modules, of presheaves of O-modules and of abelian groups are given by arbitrary `HasDerivedCategory` instances. The file shows that the presheaf U ↦ H^q(U, K) has, as associated sheaf, the q-th cohomology sheaf of K (Tag 0BKJ).

## Main definitions

- `homotopySectionsPresheaf O`: from the homotopy category of complexes of sheaves of O-modules to the derived category of presheaves of O-modules, forgetting the sheaf condition termwise.
- `derivedSectionsPresheaf O`: its total right derived functor, which computes derived sections on all opens at once, with their restriction maps.
- `cohomologyPresheaf O K q`: the presheaf of O-modules H^q(`derivedSectionsPresheaf O` K), that is U ↦ H^q(U, K).

## Main results

- `cohomologyPresheafEvaluationIso O U q`: an isomorphism, natural in K, between the value at U of `cohomologyPresheaf O K q`, as an abelian group, and H^q of `derivedSectionsOnOpen O U` at K, the derived sections over U.
- `sheafificationCohomologyPresheafIso O q`: an isomorphism, natural in K, between the sheafification of `cohomologyPresheaf O K q` along the identity of O and H^q(K), computed in D(O).

## Proofs

The private `totalDerivedHomologyPostcompIso` does the work: for any functor F from the homotopy category of complexes of O-modules to a derived category D(B), and any functor E : B ⥤ C, the composite of RF, H^q and E is isomorphic to the total right derived functor of F ⋙ H^q ⋙ E. The comparison is checked at K-injective complexes, where both derived units are invertible; every complex has a quasi-isomorphism to one. Each statement then compares two derived functors through an isomorphism of underived functors. For values on opens that isomorphism (`sourceCohomologyIso`) says that H^q commutes with evaluation at U, which is exact. For the associated sheaf it is `sheafificationHomologyIso`, sheafification of the homology of the underlying complex of presheaves being the homology of the complex of sheaves; and H^q on D(O) is the right derived functor of homology on the homotopy category, since homology inverts quasi-isomorphisms.

## Watch for

No exactness is required of E in the auxiliary statement. The total right derived functors used inside the proofs exist by `hasRightDerivedFunctor_of_moduleKInjectives`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BKJ](https://stacks.math.columbia.edu/tag/0BKJ) | `cohomologyPresheafEvaluationIso` | values on opens |
| [0BKJ](https://stacks.math.columbia.edu/tag/0BKJ) | `sheafificationCohomologyPresheafIso` | associated sheaf |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedCategory/CohomologyPresheafSheafification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
