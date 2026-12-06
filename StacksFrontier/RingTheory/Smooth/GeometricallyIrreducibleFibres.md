# Prime extension under smoothness and geometrically irreducible fibres

Module `StacksFrontier.RingTheory.Smooth.GeometricallyIrreducibleFibres`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a smooth algebra with geometrically irreducible structure morphism on spectra, `Ideal.isPrime_map_of_smooth_of_geometricallyIrreducible` shows that the extension of every prime of the base is prime. R and B lie in one universe. The proof base changes along R → R/r: the pulled-back morphism of spectra is smooth, hence open and geometrically reduced, so its source is irreducible and, Spec(R/r) having a single irreducible component, reduced. Thus B ⊗_R R/r, which is B/rB, is a domain.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05HX](https://stacks.math.columbia.edu/tag/05HX) | `Ideal.isPrime_map_of_smooth_of_geometricallyIrreducible` | the prime of the lower algebra |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Smooth/GeometricallyIrreducibleFibres.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
