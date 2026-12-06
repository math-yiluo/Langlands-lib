# Derived equivalence for a coarsening under cohomology vanishing

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.CoarseningDerivedEquivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let J′ ≤ J be two topologies on C, let R be a sheaf of rings for J, let A be a weak Serre class of sheaves of R-modules, and let B be a set of objects such that every object has a J′-covering by members of B and the J-cohomology `Hᵖ(U, F)` vanishes for U in B, p > 0 and F in A. Then `rightAcyclic_pushforward_of_vanishing` shows every member of A is acyclic for the pushforward ε_* to J′, and `exact_map_pushforward_of_vanishing` that ε_* carries an exact short complex with terms in A to an exact one (half of Leray's acyclicity argument, applied to the kernel of the first map). Hence `isWeakSerreClass_imageOfLE_of_vanishing`: the essential image A′ of A under ε_* is a weak Serre class.

For a ringed site S, the comparison morphism ε is flat (`isIso_fSharp_auxHomH_coarseningHom`, `isFlatMapULift_fSharp_auxHomH_coarseningHom`: its inverse-image structure map is an isomorphism), and ε^* restricts to an equivalence A′ ⟶ A (`isEquivalence_liftPullbackTopos`). Under sheafification and enough-injectives hypotheses, `derivedPullbackEquivalenceImageOfLE` gives an equivalence `D_{A′} ≌ D_A` of the full subcategories of the unbounded derived categories, obtained from the relative unbounded equivalence of Tag 0D7W with degree bound 0 and the cofinal system `cofinalCoveringSystemOfBasis` of coverings by members of B. `derivedPullbackEquivalenceImageOfBot` is the case of the coarsening to the chaotic topology ⊥, with B all objects, so only the vanishing on every object is asked.

The module docstring also announces two lemmas identifying the functors of the equivalence with the restrictions of Lε^* and Rε_*; they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07A8](https://stacks.math.columbia.edu/tag/07A8) | `isWeakSerreClass_imageOfLE_of_vanishing` | the weak Serre subcategory for the coarser topology, with the dévissage step discharged |
| [07A8](https://stacks.math.columbia.edu/tag/07A8) | `derivedPullbackEquivalenceImageOfLE` | the equivalence of derived categories given by ε^* and Rε_* |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/CoarseningDerivedEquivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 16 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.CompareTopologies.derivedPullbackEquivalenceImageOfLE_functor_comp_ι`, `Stacks.Cohomology.CompareTopologies.derivedPullbackEquivalenceImageOfLE_inverse_comp_ι`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
