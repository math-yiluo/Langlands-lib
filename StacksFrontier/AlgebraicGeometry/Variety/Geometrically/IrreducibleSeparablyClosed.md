# Irreducible components over a separably closed field

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X over a separably closed field k, `AlgebraicGeometry.geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed` shows that irreducibility of X implies geometric irreducibility. A field extension of k is geometrically irreducible as a k-algebra, and the induced base-change projection has geometrically irreducible fibres.

For any extension k'/k, `bijOn_irreducibleComponents_baseChange_of_isSepClosed` gives a bijection from irreducible components of X_{k'} to those of X by direct image along the projection. The inverse takes preimages, using the component correspondence for the open surjective projection with irreducible fibres. The bijection does not assume that X itself is irreducible.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [020J](https://stacks.math.columbia.edu/tag/020J) | `geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed` |  |
| [038H](https://stacks.math.columbia.edu/tag/038H) | `bijOn_irreducibleComponents_baseChange_of_isSepClosed` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 4.4.4 | `geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed` | more general |
| EGA | IV 4.5.9 | `geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed` | (b) ⇒ (a), special case |
| SGA | 3 VIA 2.6.0 | `bijOn_irreducibleComponents_baseChange_of_isSepClosed` | k sep. alg. closed |
| EGA | IV 4.5.19 | `bijOn_irreducibleComponents_baseChange_of_isSepClosed` | partial, special case |
| EGA | IV 4.5.21 | `bijOn_irreducibleComponents_baseChange_of_isSepClosed` | more general |
| EGA | IV 4.5.6 | `bijOn_irreducibleComponents_baseChange_of_isSepClosed` | (i), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/IrreducibleSeparablyClosed.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
