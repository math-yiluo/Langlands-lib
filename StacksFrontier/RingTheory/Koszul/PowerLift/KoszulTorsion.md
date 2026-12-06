# An induction for power torsion of maps from Koszul complexes

Module `StacksFrontier.RingTheory.Koszul.PowerLift.KoszulTorsion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All declarations of the file are private. For a commutative ring A, `koszulObj f` is the Koszul complex of a sequence `f : Fin r → A`, re-indexed as a cochain complex in degrees −r, …, 0, in a derived category `D(A)` given by an arbitrary `HasDerivedCategory` instance; `ringAt A j` is A placed in degree j. `exists_iso_koszulCochain_snoc` identifies the cochain Koszul complex of `Fin.snoc f a` with the mapping cone of multiplication by a (Tag 0629).

`homPowerTorsion_koszulObj_shift`: for g in A and E in `D(A)`, if morphisms `ringAt A j ⟶ E` are g-power torsion (`HomPowerTorsion`) for every j from −r − m to −m, then so are morphisms from the shift `(koszulObj f)⟦m⟧` into E. The proof is induction on r: the empty sequence gives A in degree 0, and the step applies `HomPowerTorsion.of_distTriang₃` to the shifted cone triangle.

The module docstring states the unshifted result in terms of the cohomology of E; that statement is not in the file, and neither is a lifting along the canonical map into the Koszul complex.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/PowerLift/KoszulTorsion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Koszul.PowerLift.homPowerTorsion_koszul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
