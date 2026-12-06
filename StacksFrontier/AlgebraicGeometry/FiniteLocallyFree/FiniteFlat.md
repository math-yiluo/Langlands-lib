# Finite locally free means finite, flat and of finite presentation

Module `StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation` identifies the library's predicate `IsFiniteLocallyFree` for a morphism f : X ⟶ S with the conjunction of finiteness, flatness and local finite presentation. All four properties are Zariski local on the target; the aliases `isFinite_isZariskiLocalAtTarget`, `flat_isZariskiLocalAtTarget` and `locallyOfFinitePresentation_isZariskiLocalAtTarget` restate this for the last three. The proof reduces along the affine open cover of S to the imported affine-target case `isFiniteLocallyFree_iff_of_specTarget`.

The characterisation by finiteness and flatness over a locally Noetherian base, announced in the module docstring, is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02KB](https://stacks.math.columbia.edu/tag/02KB) | `isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation` | conditions (1) and (2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/FiniteFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_of_isLocallyNoetherian`, `Stacks.Morphisms.isFinite_respectsIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
