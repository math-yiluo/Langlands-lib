# When a right adjoint preserves coproducts

Module `StacksFrontier.CategoryTheory.Triangulated.RightAdjointCoproducts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C` and `D` be pre-triangulated categories with coproducts indexed by `Type w`, and `adj : L ⊣ R` an adjunction with `L : D ⥤ C`, where `L` and `R` are additive and `L` commutes with the shift. Suppose `E : D` is a weak triangulated generator (`(ObjectProperty.singleton E).IsWeakTriangulatedGenerator`) with `E` and `L.obj E` both `StacksIsCompactObject.{w}`. Then `preservesColimitsOfShape_discrete_of_isCompactObject_map` shows that `R` preserves coproducts indexed by any `I : Type w`; `preservesCoproducts_of_isCompactObject_map` states this for all `I` at once.

Proof: the comparison `∐ R Xᵢ ⟶ R (∐ Xᵢ)` is invertible because a weak generator detects isomorphisms, so it suffices that composing with it is bijective on maps out of each shift `E⟦n⟧`. Compactness of `E⟦n⟧`, and of `L (E⟦n⟧) ≅ (L E)⟦n⟧` read through the adjunction, makes both sides bijective with the same direct sum.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/RightAdjointCoproducts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
