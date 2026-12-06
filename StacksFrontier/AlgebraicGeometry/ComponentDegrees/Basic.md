# Generic points of one-dimensional components

Module `StacksFrontier.AlgebraicGeometry.ComponentDegrees.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X, `genericPointsOne X` consists of generic points of irreducible components whose closures have topological Krull dimension one. `mem_genericPointsOne_iff` states the membership condition. Independently, `isNoetherian_of_isProper_over_field` proves that a scheme proper over a field is Noetherian: local finite type gives local Noetherianity and quasi-compactness of the proper morphism over the field gives quasi-compactness. The field k lies in the universe of X. No degree formula is asserted here, and the reduced components, their multiplicities and their properties, which the module docstring lists, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ComponentDegrees/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 3 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
