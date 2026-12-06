# The zero sheaf of modules in an arbitrary universe

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechTotalComplex.CoveringResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a topological space X and a sheaf of rings R on X, the instance `sheafOfModulesHasZeroObject` gives the category `SheafOfModules.{w} R` a zero object, for a universe w of sections independent of the universes of X and of the rings. It follows from the existence of a terminal object, in a category with zero morphisms, by Mathlib's `hasZeroObject_of_hasTerminal_object`.

The module docstring describes the augmented Čech complex of an open covering by direct images of restrictions to the multiple intersections (Tag 02FU), with its constructions and lemmas; the file holds none of them, only this instance.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechTotalComplex/CoveringResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 43 declarations of the source file 1 are kept. The 42 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
