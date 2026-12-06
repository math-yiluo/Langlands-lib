# Relative dimension under base change

Module `StacksFrontier.RingTheory.RelativeDimension.BaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Extending the base of a finite-type algebra preserves its relative dimension at every point lying over a given prime of the original algebra.

`Algebra.IsPushout.relativeDimensionAt_comap_eq`, proved as `Stacks.RelativeDimension.BaseChange.solution`, takes a commutative algebra square with `Algebra.IsPushout R S R' S'`, compatible scalar towers, and `Algebra.FiniteType R S`. At any prime 𝔮′ of S′, the relative dimension over R′ equals that of S over R at the contraction of 𝔮′ along S → S′.

The proof identifies the topological fibres with spectra of their fibre rings. If 𝔭′ and 𝔭 are the corresponding base primes, the new fibre ring is the base change of the old one along κ(𝔭) → κ(𝔭′), so `Algebra.IsPushout.localKrullDim_comap_eq` gives equality of the dimensions at the corresponding points.

The pointwise equation gives the tagged identity of sublevel sets for every natural bound. The base map R → R′ is arbitrary, and S′ can be any model of the pushout.

Stacks Project Tag 00QI for base change of relative dimension, Tag 00P4 for the fibre dimension input, and Tag 00QD for the definition.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00QI](https://stacks.math.columbia.edu/tag/00QI) | `relativeDimensionAt_comap_eq` | The source's equality of sublevel sets, for a bound `n ≥ 0`, is stated as the pointwise equality `dim_{𝔮'}(S'/R') = dim_{f(𝔮')}(S/R)` of relative dimensions, to which it is equivalent for all `n` at once; `S' = R' ⊗_R S` is the abstract `Algebra.IsPushout R S R' S'` and `f` is `PrimeSpectrum.comap (algebraMap S S')`. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/RelativeDimension/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
