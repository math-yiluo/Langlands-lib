# Weak Serre classes after coarsening a topology

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.WeakSerreAcrossTopologies`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For J′ ≤ J and a sheaf of rings R for J, `pushforward` (ε_*) reads a J-sheaf of modules as a J′-sheaf, and `pullback` (ε^*, J-sheafification) is its left adjoint (`adjunction`); ε^* is exact. `imageOfLE` is the essential image A′ of a class A under ε_*. If A is closed under isomorphisms, ε^* carries A′ into A (`prop_pullback_obj`); the unit `N ⟶ ε_*ε^*N` is invertible for N in A′ (`isIso_unit_app_of_imageOfLE`); and ε_* corestricts to an equivalence from A onto A′ (`isEquivalence_liftPushforward`).

`isWeakSerre_imageOfLE` assumes sheafification for J′, enough injective R-modules, that A is a weak Serre class on the fine site (in the five-term form `WeakSerre.IsWeakSerre`), J′-coverings of every object by members of a set B, vanishing of positive cohomology on B for sheaves in A, and a hypothesis `hdev`: under these two assumptions, ε_* carries an exact short complex with all three terms in A to an exact one. It compares a five-term exact sequence with its image under ε^* and then ε_* and uses the five lemma at the middle object. The conclusion is that A′ is weak Serre for J′; `isWeakSerreClass_imageOfLE` gives it in the closure form `IsWeakSerreClass`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07A8](https://stacks.math.columbia.edu/tag/07A8) | `isWeakSerre_imageOfLE` | the weak Serre subcategory for the coarser topology |
| [07A8](https://stacks.math.columbia.edu/tag/07A8) | `isWeakSerreClass_imageOfLE` | the same conclusion in the closure form of Stacks 0754 |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/WeakSerreAcrossTopologies.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
