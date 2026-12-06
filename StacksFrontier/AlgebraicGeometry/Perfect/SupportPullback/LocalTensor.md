# Vanishing after local extension of scalars

Module `StacksFrontier.AlgebraicGeometry.Perfect.SupportPullback.LocalTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a local homomorphism `R → S` of commutative local rings and a finite `R`-module `M`, `subsingleton_tensorProduct_of_isLocalHom` proves that `S ⊗[R] M = 0` if and only if `M = 0`. Vanishing after scalar extension implies vanishing after a further tensor product with the residue field of `S`. Faithful flatness of the resulting extension of residue fields then gives vanishing over the residue field of `R`, and Nakayama's lemma gives `M = 0`. The companion `nontrivial_tensorProduct_of_isLocalHom` states the equivalent nonvanishing criterion. The ring map itself need not be flat.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 1.7.5 | `subsingleton_tensorProduct_of_isLocalHom` | Nakayama step |
| EGA | 0 1.7.5 | `nontrivial_tensorProduct_of_isLocalHom` | Nakayama step |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/SupportPullback/LocalTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
