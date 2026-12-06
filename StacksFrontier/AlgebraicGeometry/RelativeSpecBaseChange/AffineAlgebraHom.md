# Constructing maps from quasi-coherent algebras by global sections

Module `StacksFrontier.AlgebraicGeometry.RelativeSpecBaseChange.AffineAlgebraHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On an affine scheme let A be a quasi-coherent algebra sheaf and B any algebra sheaf. A homomorphism from global sections of A to global sections of B compatible with the base functions determines a unique algebra sheaf map. The construction `algebraHom` first defines the component on each principal open by the localization property of A. The defining element is already a unit in sections of B there, with no quasi-coherence assumption on B.

The principal-open components commute with restrictions and give the sheaf map by the basis property. Its global component is the supplied map, and `hom_ext_app_top` proves that maps out of A into any sheaf of commutative rings are determined by their global components. The module docstring announces the resulting bijection as a single equivalence; that equivalence is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeSpecBaseChange/AffineAlgebraHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 15 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.RelativeSpec.AlgebraSheaf.homEquivUnitTopHom`, `Stacks.RelativeSpec.AlgebraSheaf.unitTop_comp_right_app_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
