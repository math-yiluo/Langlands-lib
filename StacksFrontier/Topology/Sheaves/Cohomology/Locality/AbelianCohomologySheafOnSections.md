# Sections of abelian sheaves on a topological space

Module `StacksFrontier.Topology.Sheaves.Cohomology.Locality.AbelianCohomologySheafOnSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Y be a topological space in `Type u`. `abelianSheafWEqualsLocallyBijective` says that, for presheaves of abelian groups on Y with values in `AddCommGrpCat.{max u v}`, a universe that may be larger than that of the space, the morphisms that sheafification inverts are exactly the locally bijective ones (Mathlib's `WEqualsLocallyBijective`). The proof uses that the site of opens of Y is `u`-small, hence essentially small in the larger universe, where the statement holds for any essentially small site.

`secAb U` is the sections functor Γ(U, -) over an open U ⊆ Y on sheaves of abelian groups in any universe w, and the instance `secAb_additive` says that it is additive.

The module docstring announces a local vanishing criterion for the comparison Hⁿ(Γ(U, K)) ⟶ Γ(U, Hⁿ(K)) of a complex K of abelian sheaves, with Tags 01E4 and 01E3, and several lemmas behind it; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/Locality/AbelianCohomologySheafOnSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 4 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
