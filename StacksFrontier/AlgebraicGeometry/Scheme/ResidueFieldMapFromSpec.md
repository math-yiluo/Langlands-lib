# Isomorphisms on residue fields

Module `StacksFrontier.AlgebraicGeometry.Scheme.ResidueFieldMapFromSpec`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes f : X ⟶ Y and x ∈ X, `AlgebraicGeometry.isIso_residueFieldMap_of_stalkMap_surjective` shows that κ(f(x)) → κ(x) is an isomorphism when 𝒪_{Y,f(x)} → 𝒪_{X,x} is surjective. Surjectivity descends to the residue quotients, and a field map is injective.

`AlgebraicGeometry.isIso_residueFieldMap_fromSpecResidueField` applies this to the canonical map Spec κ(x) → X: it is a preimmersion, so its stalk map at the unique point is surjective.

The module docstring also announces an identification of the residue field of Spec B at its closed point with the residue field of a local ring B; that identification is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/ResidueFieldMapFromSpec.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isIso_residueFieldMap_of_mem_range_section`, `AlgebraicGeometry.isIso_residueFieldMap_of_surjective_stalkClosedPointTo`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
