# The right-fraction categories for derived functors with shifts

Module `StacksFrontier.CategoryTheory.Functor.Derived.Shift.Situation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.DerivedFunctor.Shift.Situation` bundles the data of Situation 13.14.1 (Tag 05S8): categories D and D′ with zero objects, integer shifts by additive functors, preadditive and pretriangulated structures; a functor `F : D ⥤ D′` with `F.CommShift ℤ` and `F.IsTriangulated`; and a morphism property S of D that is saturated, compatible with the shift and compatible with the triangulation. An instance derives from saturation that S is multiplicative.

For an object X, `rightFractionProp X` selects the arrows `s : X ⟶ X′` with s ∈ S, and `RightFractions X` is the corresponding full subcategory of `StructuredArrow X (𝟭 D)`. The diagram `rightDiagram X` sends `s : X ⟶ X′` to F(X′), and `rightId X` is the object `𝟙 X`.

`rightFractionsToCanonical X` is the functor to Mathlib's `S.Under ⊤ X`. It is fully faithful (`rightFractionsToCanonicalFullyFaithful`) and essentially surjective (`rightFractionsToCanonicalEssSurj`), which gives the equivalence `rightFractionsEquivCanonical`. `rightDiagramCanonicalIso` identifies `rightDiagram X` with the diagram on `S.Under ⊤ X` that forgets to D and applies F, after reindexing; it is the identity isomorphism. Two private lemmas transport, in both directions along the equivalence, the existence of an essentially constant cocone (Tag 05PU) whose leg at the identity index is invertible, which is the condition that X computes RF (Tags 05S9, 05SX).

Only right fractions are treated. The module docstring also announces the categories S/X with their comparison to `S.Over ⊤ X`, and its problem description states the shift invariance of Tag 05SY; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/Derived/Shift/Situation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 49 declarations of the source file 36 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
