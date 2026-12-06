# Exactness properties of the module pushforward and of forgetting to abelian sheaves

Module `StacksFrontier.Topology.Sheaves.Cohomology.ModulePushforwardComparison.HigherDirectImages`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds two instances. `toSheaf_preservesFiniteColimits`: for a sheaf of rings R on any small site (C, J), with C, the rings and the modules in one universe u, the forgetful functor `SheafOfModules.toSheaf R` from sheaves of R-modules to sheaves of abelian groups preserves finite colimits. Sheafification of presheaves of modules is a left adjoint whose counit is an isomorphism, and followed by `toSheaf` it is isomorphic to a composite of colimit-preserving functors (`PresheafOfModules.sheafificationCompToSheaf`). `modulePushforward_preservesFiniteLimits`: for a morphism f : X ⟶ Y of ringed spaces, the pushforward `modulePushforward f` of sheaves of modules preserves finite limits, being a right adjoint.

The module docstring announces the comparison of Tag 01F1 part (2) between higher direct images of a sheaf of modules and of its underlying abelian sheaf, with the acyclicity results behind it; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/ModulePushforwardComparison/HigherDirectImages.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 2 are kept. The 21 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
