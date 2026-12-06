# Choosing sections to enforce comparison at a union

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.CartesianEnlargementStep`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix an arrow with commutative coefficient rings at its ends and an ambient complex with invertible derived section comparison along it. `exists_sections_rule_isIso_comparison_at_union` chooses two rules assigning ambient sections to each candidate stage map, one rule for each end of the arrow. Each output size is bounded by the maximum of a uniform cardinal and the section size of the input stage. In a compatible iterated enlargement, with monic stage inclusions and a monic union inclusion, satisfying the stated sectionwise exhaustion and containment conditions, the comparison at the union is invertible. The prescribed sections witness eventual homology lifting and agreement; the union step is `isIso_sectionsBaseChange_at_union`. This is a criterion for a fixed arrow, not a construction of cartesian enlargements for all arrows.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/CartesianEnlargementStep.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
