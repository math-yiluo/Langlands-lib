# A sheaf of commutative rings as a ringed space

Module `StacksFrontier.Topology.Sheaves.RingedSpace.OfSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a topological space X in `TopCat.{u}` and a sheaf R of commutative rings on X for the Grothendieck topology of opens (a `CategoryTheory.Sheaf` valued in `CommRingCat.{u}`), `AlgebraicGeometry.SheafOfModules.ringedSpaceOfSheaf R` is the ringed space in `RingedSpace.{u, u}` with carrier X and structure sheaf R. It only repackages the data: the presheaf is the underlying presheaf of R and the sheaf condition is that of R.

It is a `def`, not an `abbrev`, so that the fields of the ringed space are not exposed to unification; results about one description are transported to the other through it.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.1.1 | `ringedSpaceOfSheaf` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/RingedSpace/OfSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
