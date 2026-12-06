# Transport of essentially constant ind-diagrams

Module `StacksFrontier.CategoryTheory.Functor.Derived.Triangle.EssentiallyConstant`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file develops ways to keep a chosen cocone and its splitting when an essentially constant ind-diagram is transported. It applies them to shift comparisons and to moving right derived values along denominators, for use in constructing distinguished triangles.

- `isEssentiallyConstantWith_comp_final` restricts an essentially constant cocone along a final functor between filtered categories, starting at any index reached by a transition from the original splitting index. The splitting is the original one followed by that transition. `isEssentiallyConstantWith_of_comp_final` extends a cocone back along a final functor, keeping its vertex and splitting and taking the image of the splitting index.
- `exists_isEssentiallyConstantWith_of_hom_factorization` constructs an essentially constant cocone over a filtered category, with prescribed vertex X and splitting ρ at a chosen index. It assumes every map into a stage eventually factors through ρ via X, and that maps into X with equal such composites are equal. `exists_factorization_of_pinned` recovers the factorization property for a compatible family of maps from an essentially constant value to the stages.
- `exists_isRightDerivedValueAt_shift_iff` gives existence of a right derived value at X exactly when it exists at X⟦n⟧. With values chosen at both, `exists_iso_shift_of_isRightDerivedValueAt` identifies the shifted value with the value at the shifted object by an isomorphism respecting the legs at all shifted indices.
- With a left calculus of fractions for W, `exists_isEssentiallyConstantWith_at_index` moves a right derived value to the codomain of a denominator whose cocone leg has a chosen section, retaining that section at the identity index. `exists_isRightDerivedValueAt_of_mem` moves a value back along a denominator and specifies its legs on commutative squares.

The shift argument restricts along the full and essentially surjective index shift and uses F's commutation with shifts. The denominator argument uses the isomorphism of derived values along arrows in W from `Functor.exists_isRightDerivedValueAt_iff_and_isIso_of_mem` and changes the splitting index.

The shift comparisons are the right-derived part and require W to respect isomorphisms and shifts. The Hom-factorization criterion expresses bijectivity through transition equations, so it works without smallness in the target Hom universe.

Stacks Project Tag 05SC, with Tag 0A1S for final reindexing, Tag 05PY (4) for the Hom criterion, Tag 05SU (1) for shifts, and Tag 05SB for moving values.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/Derived/Triangle/EssentiallyConstant.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
