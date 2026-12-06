# Derived comparison for bounded-below complexes of acyclic objects

Module `StacksFrontier.AlgebraicGeometry.DerivedAcyclic.BoundedBelowComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F : A ⥤ B` be additive and left exact, with `A` Grothendieck abelian and having enough injectives, and with derived categories for `A` and `B`. Given a right derived functor `RF : D(A) ⥤ D(B)` of termwise `F` with comparison `α`, `isIso_app_of_plus_of_rightAcyclic` proves `α` is invertible on a bounded-below cochain complex whose terms are right acyclic for `F`. The conclusion concerns the comparison into the unbounded derived category even though the input complex is bounded below.

The proof resolves the complex by a bounded-below complex of injectives, which is K-injective. The unit of the bounded-below derived functor is invertible on both the original complex and this resolution by the bounded-below acyclicity criterion. This shows that termwise `F`, followed by localization, inverts the comparison with the resolution. The comparison `α` is invertible at the resolution itself. Naturality of `α` then proves invertibility at the original complex.

The file also provides the pieces used to pass to cohomology in fixed degrees: the stupid truncation σ^{≥a}K is bounded below (`plus_stupidTruncGE`) and its terms stay right acyclic (`rightAcyclic_stupidTruncGE`), σ^{≤a}K lies in D^{≤a} (`isLE_stupidTruncLE`), and termwise `F` turns the inclusion σ^{≥a}K → K into an isomorphism on cohomology in every degree q > a (`isIso_homologyFunctor_map_termwise_stupidTrunc`). For `A` Grothendieck abelian, `isTriangulated_of_isRightDerivedFunctor` shows that a right derived functor `RF : D(A) ⥤ D(B)` of termwise `F` is triangulated, and `complexDerivedUnit_isIso` that its comparison is invertible at K-injective complexes. Instances give the bounded-below right derived functor of termwise `F` when `A` has enough injectives.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 4.2.3.2 | `isIso_app_of_plus_of_rightAcyclic` | Bounded-below part |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedAcyclic/BoundedBelowComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
