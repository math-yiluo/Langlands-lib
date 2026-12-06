# Projections and inclusions of the Mayer–Vietoris middle term

Module `StacksFrontier.Topology.Sheaves.Cohomology.MayerVietoris.UnboundedTriangle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space, O a sheaf of rings on X and U, V opens. The imported functor `restrictionCoverMiddle O U V` on sheaves of O-modules is the pointwise biproduct of `restrictPush O U` and `restrictPush O V`, restriction to U, respectively V, followed by pushforward back to X. The file defines the four natural transformations that go with it, given at each sheaf of modules by the biproduct maps: the projections `restrictionCoverFst` and `restrictionCoverSnd` to `restrictPush O U` and `restrictPush O V`, and the inclusions `restrictionCoverInl` and `restrictionCoverInr` from them. No identity among them is proved here, and U ⊔ V = ⊤ is not assumed.

The module docstring announces the distinguished Mayer–Vietoris triangle E → Rj_{U*}(E|_U) ⊕ Rj_{V*}(E|_V) → Rj_{U∩V*}(E|_{U∩V}) → E[1] in the unbounded derived category and the constructions that lead to it; none of them is in the file, and the docstring itself says that the theorem is not proved. It cites Tags 08BV, 079P and 01EB.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/MayerVietoris/UnboundedTriangle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 42 declarations of the source file 4 are kept. The 38 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
