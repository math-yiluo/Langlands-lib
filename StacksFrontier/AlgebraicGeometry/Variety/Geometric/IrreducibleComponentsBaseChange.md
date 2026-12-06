# Irreducible components under extension of the ground field

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometric.IrreducibleComponentsBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X over a field k and any extension K/k, the projection from the base change to X relates irreducible components by inverse image and by direct image.

- `AlgebraicGeometry.preimage_irreducibleComponent_eq_sUnion` identifies the inverse image of a component of X with the union of all irreducible components of the base change contained in that inverse image.
- `mapsTo_irreducibleComponents_baseChange` shows that the ordinary set image of each component upstairs is a component of X. `surjOn_irreducibleComponents_baseChange` shows that every component of X occurs as such an image.

For the inverse-image formula, flatness lifts the generalization to a component's generic point, yielding a component upstairs whose generic point maps there. For algebraic extensions the projection is both closed and generalizing by integrality and flatness, which proves the image assertion. The general image assertion compares the two towers through algebraic closures of k and K and uses the component correspondence over separably closed fields. Surjectivity of the projection on points and maximality of components then give surjectivity on components.

The public statements allow arbitrary extensions with both fields and the scheme in the same universe.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04KW](https://stacks.math.columbia.edu/tag/04KW) | `preimage_irreducibleComponent_eq_sUnion` |  |
| [04KX](https://stacks.math.columbia.edu/tag/04KX) | `mapsTo_irreducibleComponents_baseChange` |  |
| [04KX](https://stacks.math.columbia.edu/tag/04KX) | `surjOn_irreducibleComponents_baseChange` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 2.3.5 | `mapsTo_irreducibleComponents_baseChange_of_isAlgebraic` | (ii), special case |
| SGA | 3 VIA 2.6.0 | `mapsTo_irreducibleComponents_baseChange` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometric/IrreducibleComponentsBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
