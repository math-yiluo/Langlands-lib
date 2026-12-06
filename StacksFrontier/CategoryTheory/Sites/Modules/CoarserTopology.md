# A ringed site with a coarser topology

Module `StacksFrontier.CategoryTheory.Sites.Modules.CoarserTopology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given a ringed site `S = (C, J, O)` and a coarser topology `J' ≤ J`, `AlgebraicGeometry.RingedSite.ofLe` is the ringed site `(C, J', O)`, in the same universes. The underlying presheaf of rings is unchanged; it is a `J'`-sheaf because a sheaf for `J` is a sheaf for every coarser topology. No sheafification is involved. The module docstring also announces the direct and inverse images of sheaves of modules for the coarser topology, their adjunction and the preservation of K-injective complexes; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/CoarserTopology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 1 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
