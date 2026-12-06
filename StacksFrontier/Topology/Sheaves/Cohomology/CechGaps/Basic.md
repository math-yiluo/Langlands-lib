# The underlying presheaf of abelian groups of a sheaf of modules

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechGaps.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a topological space X, with the rings in a universe u₂ and X and the modules in a universe u. `Stacks.CechGaps.presheafOf R` is the functor that sends a sheaf of R-modules to its underlying presheaf of abelian groups on the opens of X: the composite of `SheafOfModules.toSheaf R` with the inclusion of sheaves into presheaves.

The module docstring announces the vanishing of Hⁿ(U, F) for modules F that are Čech acyclic for a set of coverings, and the results leading to it; the file holds none of them, only `presheafOf`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechGaps/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 1 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
