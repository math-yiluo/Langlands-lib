# Tensor irreducibility from relative separable closedness

Module `StacksFrontier.RingTheory.GeometricallyIrreducible.SeparableClosure.SeparablyClosedBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field extension `L/Ls` with `separableClosure Ls L = ⊥`, the spectrum of `E ⊗[Ls] L` is irreducible for every field `E` over `Ls`, and that of `B ⊗[Ls] L` for every domain `B` over `Ls`.

## Main results

- `tensorField_irreducible_of_sepClosed`: for fields `E` and `L` over `Ls` with `separableClosure Ls L = ⊥`, `Spec (E ⊗[Ls] L)` is irreducible.
- `geomPure_baseChange_irreducible`: the same for a domain `B` in place of `E`, obtained from the case of the fraction field of `B`.
- `tensorAlgClosed_irreducible_of_sepClosed`: the case of an algebraically closed field `Ebar` over `Ls`. The field case follows from it with `Ebar` the algebraic closure of `E`, by descent along `E ⊗[Ls] L → Ebar ⊗[Ls] L`.

Let `P` be the perfect closure of `Ls` in `Ebar`. For `L/Ls` finitely generated, `perfectBase_reducedQuotient_field` maps `P ⊗[Ls] L` onto a field `L'` with kernel in the nilradical, `L'` finitely generated over `P` with `separableClosure P L' = ⊥`; the proof uses that every element of `P ⊗[Ls] L` has a Frobenius power in `L`. Then `perfectBase_fg_assemble` writes `Ebar ⊗[Ls] L` as `Ebar ⊗[P] (P ⊗[Ls] L)` and, given that `Ebar ⊗[P] L'` is a domain, concludes by `irreducibleSpace_of_surjective_nilKer`. `tensorAlgClosed_perfectBase_irreducible_colimit` passes to arbitrary `L` through its finitely generated intermediate fields, using that the nilradical is prime.

## Watch for

- `tensorAlgClosed_perfectBase_irreducible_fg` and `tensorAlgClosed_irreducible_of_perfectBase_domain` take as hypothesis `hA2` that `Ebar ⊗[P] L'` is a domain for every finitely generated `L'/P` with trivial separable closure (with `L'` in the universe `max` of those of `Ebar` and `L`). `tensorAlgClosed_irreducible_of_sepClosed` supplies it by `tensorAlgClosed_perfectBase_isDomain`.
- The conclusions are irreducibility of the spectrum, not that the tensor product is a domain.
- The module docstring also announces a consequence for the separable closure of `k` in `K`; that result is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 4.3.2 | `tensorAlgClosed_irreducible_of_sepClosed` | special case |
| EGA | IV 4.3.3 | `tensorAlgClosed_irreducible_of_sepClosed` | special case |
| EGA | IV 4.5.21 | `tensorAlgClosed_irreducible_of_sepClosed` | special case |
| EGA | IV 4.3.2 | `tensorField_irreducible_of_sepClosed` |  |
| EGA | IV 4.3.3 | `tensorField_irreducible_of_sepClosed` | forward implication |
| EGA | IV 4.3.4 | `tensorField_irreducible_of_sepClosed` | special case |
| EGA | IV 4.4.4 | `tensorField_irreducible_of_sepClosed` | special case |
| EGA | IV 4.4.5 | `tensorField_irreducible_of_sepClosed` | special case |
| EGA | IV 4.5.21 | `tensorField_irreducible_of_sepClosed` | special case |
| EGA | IV 4.3.2 | `geomPure_baseChange_irreducible` | more general |
| EGA | IV 4.3.3 | `geomPure_baseChange_irreducible` | forward implication |
| EGA | IV 4.3.4 | `geomPure_baseChange_irreducible` | special case |
| EGA | IV 4.4.4 | `geomPure_baseChange_irreducible` | special case |
| EGA | IV 4.4.5 | `geomPure_baseChange_irreducible` | special case |
| EGA | IV 4.5.21 | `geomPure_baseChange_irreducible` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyIrreducible/SeparableClosure/SeparablyClosedBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 20 are kept. The 5 left out are not needed by the results for which the extract is made: `geomIrred_descent`, `geomIrred_of_sepClosed`, `irreducibleSpace_tensor_of_algSep_domain`, `irreducibleSpace_tensor_of_relSepClosed_bot`, `part1`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 15 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 13 others belong to declarations left out.
