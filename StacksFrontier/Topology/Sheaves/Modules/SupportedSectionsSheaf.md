# Vanishing of a germ of a module section

Module `StacksFrontier.Topology.Sheaves.Modules.SupportedSectionsSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds one lemma. Let F be a sheaf of 𝒪_X-modules on a ringed space X, in the library's structure `ModuleSheaf X`, let U be an open subset, x a point of U and s ∈ F(U). `AlgebraicGeometry.RingedSpace.ModuleSheaf.sectionGerm_eq_zero_iff` states that the germ s_x is zero if and only if there is an open W containing x with W ⊆ U and s|_W = 0.

The germ is taken in the stalk of the underlying presheaf of abelian groups. The forward direction compares the germs of s and 0 with Mathlib's `germ_eq`; the converse uses compatibility of germs with restriction. The sheaf condition on F is not used.

The module docstring describes the subsheaf of sections supported on a subset Z of X, with its module structure, its inclusion into F and its maximality among subsheaves supported on Z, and cites Tags 0G6N and 01AT; the file contains none of these constructions.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/SupportedSectionsSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 1 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
