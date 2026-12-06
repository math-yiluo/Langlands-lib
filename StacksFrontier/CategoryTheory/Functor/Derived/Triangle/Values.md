# Morphisms between right derived values

Module `StacksFrontier.CategoryTheory.Functor.Derived.Triangle.Values`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A right derived value at X is exhibited by an essentially constant cocone on the diagram of arrows out of X in W. The file constructs maps out of such values and chooses compatible sections of cocone legs for the distinguished-triangle argument.

- `DerivedFunctorValues.indDiagram` is the functor on `W.Under ⊤ X` sending s : X ⟶ X′ in W to F(X′). The identity index `idIndex` is available when W contains identities.
- `nonempty_isColimit_of_isRightDerivedValueAt` shows that a cocone witnessing a right derived value is a colimit cocone. Consequently, `exists_iso_of_isRightDerivedValueAt` compares any two such values at the same object by an isomorphism respecting the coprojections.
- If W has a left calculus of fractions, `exists_map_of_isRightDerivedValueAt` gives a map u from the vertex of a right derived value cocone c at X to the vertex of any cocone d at Y, for any f : X ⟶ Y. For every denominator square f ≫ t = s ≫ f′ it satisfies cₛ ≫ u = F(f′) ≫ dₜ.
- When d also exhibits a right derived value and u satisfies those identities, `exists_compatible_retraction_square` chooses a denominator square and sections α and β of the coprojections at s and t for which α ≫ F(f′) = u ≫ β.

The Ore condition fills a square at the index carrying a section of c, and cancellation of fractions makes the composite into d independent of the filling. For the square of sections, essential constancy at Y supplies a later index where the desired equality holds.

Here `IsRightDerivedValueAt` requires essential constancy; it is the library's own notion, not Mathlib's pointwise right derived functor, and the file proves no comparison between the two. The map lemma covers the existence part on the right-derived side and permits an arbitrary target cocone. The section docstring describes the whole proof of Tag 05SC, including the left derived side, and names results that are not in this file.

Stacks Project Tag 05S9 for derived values, Tag 05SA (1) for induced maps, and Tag 05SC for the application to triangles.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/Derived/Triangle/Values.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
