# Colimits of sheaves under composition

Module `StacksFrontier.CategoryTheory.Sites.SheafComposeColimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : A ⥤ B with weak sheafification for A- and B-valued presheaves. If F carries sheaves to sheaves, preserves sheafification, A-valued presheaves have colimits of a given shape and postcomposition with F on presheaves preserves them, then the induced composition functor on sheaves preserves colimits of that shape. The theorem `preservesColimitsOfShape_sheafCompose` computes sheaf colimits by sheafifying presheaf colimits and uses the commutation with sheafification. For abelian groups the file also proves (`preservesSheafification_uliftFunctor`) that the universe-lift functor preserves sheafification, when weak sheafification exists and `WEqualsLocallyBijective` holds at both universes; local bijectivity is a condition on sections, which the lift preserves.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/SheafComposeColimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
