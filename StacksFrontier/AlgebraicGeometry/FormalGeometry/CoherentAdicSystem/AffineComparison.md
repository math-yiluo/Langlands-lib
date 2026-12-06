# Finite type and annihilation of module maps

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.CoherentAdicSystem.AffineComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.Coherent.isFiniteType_of_iso_local` transports finite type of a sheaf of modules along an isomorphism by retaining the same open cover and reusing its finite sets of generators under that isomorphism. `Stacks.Coherent.pullback_isEquivalence_of_iso` records that pullback along a scheme isomorphism is an equivalence on modules.

For a map f : M → N and ideal sheaf I on X, `Stacks.Coherent.idealPowerMultiple_le_kernelSubmodule` says that IⁿM is contained in the kernel of f if Iⁿ annihilates the sections of N over each affine open. On each such open the map is linear, so it sends the generators of the ideal-power multiple to zero; the affine criterion for inclusion gives containment of subsheaves.

The comparison of modules on an affine scheme with modules over its global sections, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/CoherentAdicSystem/AffineComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 3 are kept. The 22 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
