# Dimension of a dominant finite-type morphism

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionDominant`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a dominant morphism `f : X ⟶ Y` of integral schemes, locally of finite type, with `Y` locally Noetherian, `topologicalKrullDim_le_add_trdeg` proves

dim X ≤ dim Y + trdeg_{K(Y)} K(X),

with the transcendence degree of the function-field extension (`functionFieldMap f`) taken through `Cardinal.toENat`. It applies the general bound by the supremum of residue-field transcendence degrees at the generic points of `X`; irreducibility leaves just the term at the generic point, which equals the function-field term. `topologicalKrullDim_eq_add_trdeg_of_isClosedMap` gives equality when, in addition, the underlying map of `f` is closed.

For the reverse inequality, choose a closed point of the fibre over the generic point of `Y`. `Scheme.Hom.isGenericPoint_asFiber_genericPoint` shows that the generic point of an irreducible source is a generic point of the fibre through its image, and `Scheme.Hom.irreducibleSpace_fiber_genericPoint` that this fibre is irreducible. `ringKrullDim_stalk_fiber_eq_residueFieldTrdeg` computes the dimension of the stalk at a closed point of that fibre as the residue-field transcendence degree at the generic point, by the dimension theorem over a field. The fibre stalk is a quotient of the source stalk, giving a lower bound on coheight. Closedness lifts specialization chains from `Y` at the chosen point, giving a height bound. Adding the two bounds proves the reverse inequality.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02JX](https://stacks.math.columbia.edu/tag/02JX) | `topologicalKrullDim_le_add_trdeg` | dimension inequality |
| [02JX](https://stacks.math.columbia.edu/tag/02JX) | `topologicalKrullDim_eq_add_trdeg_of_isClosedMap` | equality for closed morphisms |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 7 VIII 5.2 | `Scheme.Hom.isGenericPoint_asFiber_genericPoint` | more general |
| EGA | II 7.4.1 | `ringKrullDim_stalk_fiber_eq_residueFieldTrdeg` | (a) ⇔ (b), special case |
| EGA | IV 13.3.4 | `ringKrullDim_stalk_fiber_eq_residueFieldTrdeg` | special case |
| EGA | IV 5.5.8 | `ringKrullDim_stalk_fiber_eq_residueFieldTrdeg` | special case |
| EGA | IV 5.6.8 | `add_residueFieldTrdeg_le_topologicalKrullDim` | partial, special case |
| SGA | 3 VIB 1.5 | `add_residueFieldTrdeg_le_topologicalKrullDim` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FiniteType/DimensionDominant.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
