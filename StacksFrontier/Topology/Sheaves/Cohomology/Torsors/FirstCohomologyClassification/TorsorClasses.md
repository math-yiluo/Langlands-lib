# Evaluation of abelian sheaves on an open is additive

Module `StacksFrontier.Topology.Sheaves.Cohomology.Torsors.FirstCohomologyClassification.TorsorClasses`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds one instance. For a topological space X and an open U ⊆ X, `sheafSections_additive` states that the functor F ↦ F(U), from sheaves of abelian groups on X to abelian groups, is additive. The proof writes this functor as the forgetful functor to presheaves followed by evaluation at U, both additive.

The module docstring announces torsors under an abelian sheaf, their isomorphism classes, first sheaf cohomology and the classification of torsors by it (Tag 02FQ); the file holds none of these.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/Torsors/FirstCohomologyClassification/TorsorClasses.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 48 declarations of the source file 1 are kept. The 47 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
