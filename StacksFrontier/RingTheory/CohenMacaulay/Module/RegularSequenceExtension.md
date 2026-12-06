# Choosing dimension-dropping elements and lists

Module `StacksFrontier.RingTheory.CohenMacaulay.Module.RegularSequenceExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite nonzero Cohen–Macaulay module of positive support dimension e over a Noetherian local ring, `exists_mem_maximalIdeal_dimDrop` chooses a regular element of the maximal ideal whose quotient has support dimension e−1. Prime avoidance picks the element outside the associated primes and the minimal primes of the annihilator. The regular quotient stays Cohen–Macaulay, allowing iteration.

The theorem `cm_exists_dimDrop_list` produces, by induction on k, a list in the maximal ideal of length k, the support dimension of a finite nonzero Cohen–Macaulay module, whose simultaneous quotient has support dimension zero. It states only the list and the dimension, not regularity of the list.

`isMaximalCohenMacaulay_self_of_isField`: a local ring that is a field is a maximal Cohen–Macaulay module over itself.

The module docstrings announce the extension of a dimension-dropping family to a maximal regular sequence (Tag 00N6), an interface for Cohen–Macaulay modules, and invariance of Cohen–Macaulayness under restriction of scalars along a surjection; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00N3](https://stacks.math.columbia.edu/tag/00N3) | `IsCohenMacaulayModule` | the definition of a Cohen-Macaulay module |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/CohenMacaulay/Module/RegularSequenceExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 4 are kept. The 28 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 14 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
