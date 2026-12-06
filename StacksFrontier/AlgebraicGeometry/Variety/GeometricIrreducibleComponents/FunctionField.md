# Geometric irreducibility and the generic residue field

Module `StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.FunctionField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an irreducible scheme X with f : X ⟶ Spec k and a generic point ξ, `geometricallyIrreducible_tfae_functionField` (Tag 054Q) gives three equivalent conditions: f is geometrically irreducible; the residue field at its generic point is geometrically irreducible as a k-algebra; and the only elements of that residue field separably algebraic over k are already in k.

The proof compares each nonempty affine chart with its generic residue field. Killing nilpotents and localizing the resulting domain at the generic prime give comparisons of irreducibility after field extension. The affine criterion then gives the scheme equivalence, and the algebraic criterion for a field gives the third condition. The residue field is used even when the scheme is not reduced. The file also proves `isGeometricallyIrreducible_iff_of_algEquiv`: isomorphic k-algebras are geometrically irreducible together.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [054Q](https://stacks.math.columbia.edu/tag/054Q) | `geometricallyIrreducible_tfae_functionField` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 4.5.12 | `geometricallyIrreducible_tfae_functionField` |  |
| EGA | IV 4.5.9 | `geometricallyIrreducible_tfae_functionField` | (a) ⇔ (c) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/GeometricIrreducibleComponents/FunctionField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
