# Transport of morphism properties across isomorphic functors

Module `StacksFrontier.CategoryTheory.MorphismProperty.NatIsoTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a class `W` of morphisms of `D` that respects isomorphisms (`W.RespectsIso`) and an isomorphism of functors `e : Φ₁ ≅ Φ₂` from `C` to `D`, `MorphismProperty.of_natIso_map` shows that `W (Φ₁.map f)` implies `W (Φ₂.map f)` for every morphism `f` of `C`. The components of `e` at the source and target of `f` form, by naturality, an isomorphism between the two arrows.

The module docstring also announces the statement as an equivalence and a version for containment in an inverse image; only the one implication is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/MorphismProperty/NatIsoTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `CategoryTheory.MorphismProperty.le_inverseImage_of_natIso`, `CategoryTheory.MorphismProperty.natIso_map_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
