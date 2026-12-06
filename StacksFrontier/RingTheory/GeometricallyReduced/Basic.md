# Geometric reducedness and localization after field base change

Module `StacksFrontier.RingTheory.GeometricallyReduced.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`GeometricallyReduced k S` (a definition of this library, not Mathlib's `Algebra.IsGeometricallyReduced`) means that a commutative algebra S over a field k has K ⊗ₖ S reduced for every field extension K/k in a universe `w` that is a parameter of the definition.

Reducedness transfers along ring isomorphisms (`isReduced_of_ringEquiv`) and passes to any localization (`isReduced_localization`): if a fraction a/s is nilpotent, clearing a denominator gives u·aⁿ=0 for some inverted element u, so reducedness gives ua=0 and a/s=0.

For a localization A of a k-algebra R and a field extension K/k, `isReduced_tensor_localization` shows that K ⊗ₖ A is reduced whenever K ⊗ₖ R is reduced. It identifies the new tensor product with a localization of K ⊗ₖ R by associativity of base change. The theorem uses R and A in the same universe. The module docstring announces that geometric reducedness passes to localizations and to polynomial rings; neither result is in the file, which holds only this step for one field `K`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 4.6.17 | `GeometricallyReduced` | special case |
| EGA | IV 4.6.2 | `GeometricallyReduced` |  |
| EGA | IV 6.7.6 | `GeometricallyReduced` |  |
| SGA | 1 X 1.1 | `GeometricallyReduced` | special case |
| EGA | 0 1.2.8 | `isReduced_localization` |  |
| EGA | IV 10.10.4 | `isReduced_localization` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyReduced/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 4 are kept. The 5 left out are not needed by the results for which the extract is made: `geometricallyReduced_localization`, `geometricallyReduced_polynomial`, `isReduced_polynomial`, `isReduced_tensor_polynomial`, `tensorPolyRingEquiv`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
