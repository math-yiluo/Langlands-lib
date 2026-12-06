# Ordering Čech subset indices and signs

Module `StacksFrontier.RingTheory.Cech.OrderedIndexing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be a subset of `Fin r` with p + 1 elements, listed in increasing order by `S.orderEmbOfFin h`. `Cech.card_filter_lt_orderEmbOfFin`: exactly j elements of S lie below its j-th smallest element. Hence `Cech.cechSign_orderEmbOfFin`: the Čech sign `cechSign S` at that element is (−1)ʲ. `Cech.orderEmbOfFin_erase`: listing S with its j-th smallest element removed is the listing of S composed with `j.succAbove`, the order embedding that skips position j. So the signed sum over the elements of a subset and the alternating sum over the positions of a strictly increasing tuple have the same signs and the same terms. The last result follows from the uniqueness of the increasing enumeration, `Finset.orderEmbOfFin_unique`.

The module docstring also announces the bijection between such subsets and strictly increasing tuples; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Cech/OrderedIndexing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Cech.orderedIndexEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
