# Left t-exactness of unbounded right derivation

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.LeftTExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive functor F between abelian categories, with Grothendieck abelian source and enough injectives as stipulated, `isGE_totalRightDerived_obj` says that the total right derived functor `totalRightDerived F` of F on the homotopy category, composed with the localization, preserves the condition of having no cohomology below any integer n. An object with that bound has a resolution by injectives with terms zero below n. This resolution is K-injective, so it computes the derived functor by applying F degreewise. Additivity preserves its zero terms, yielding the same cohomological bound. No left exactness of F is required. `isZero_homology_totalRightDerived_obj` restates the result as vanishing of the cohomology objects in degrees q < n.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 4.2.3 | `totalRightDerived` | (a), right-derived case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/UnboundedDerivedFunctor/LeftTExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
