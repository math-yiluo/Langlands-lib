# Noetherian spaces are locally Noetherian

Module `StacksFrontier.Topology.Noetherian.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isLocallyNoetherianSpace_of_noetherianSpace` proves that a Noetherian topological space X satisfies `TopologicalSpace.IsLocallyNoetherianSpace X`: every point has a Noetherian open neighbourhood, the whole space.

The module docstring also announces the characterization of Noetherian spaces by well-foundedness of their closed subsets and the description of local Noetherianity by arbitrary neighbourhoods; the file contains neither.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Noetherian/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `isLocallyNoetherianSpace_iff_forall_exists_mem_nhds`, `noetherianSpace_iff_wellFoundedLT_closeds`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
