# Formal smoothness for a topological ring map

Module `StacksFrontier.RingTheory.FormallySmooth.TopologicalRings.AdicCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file compares algebraic and topological formal smoothness for homomorphisms with adic target.

`IsFormallySmooth φ` is the conjunction of `Continuous φ` and `RingHom.FormallySmoothTop φ` for a map φ : R → S between linearly topologised rings. In the lifting predicate, compatible continuous maps R → A and S → A/J must lift to a continuous map S → A when A is discrete and J² = 0.

`isFormallySmooth_of_formallySmooth_and_isAdic_and_iff_discrete` has two parts. A continuous, algebraically formally smooth homomorphism with linearly topologised source and adic target satisfies `IsFormallySmooth`. For a map continuous from the m-adic topology on R to the n-adic topology on S, the predicate is equivalent to the one with R given the discrete topology and S still n-adic. The lemma `Stacks.FormallySmooth.TopologicalRings.formallySmoothTop_of_formallySmooth_of_isAdic` supplies the lifting property alone for topological rings with adic target.

In the first part an algebraic lift sends a power of n into the square-zero ideal and therefore kills the power with twice the exponent, giving continuity. In the second, adic continuity of φ and compatibility force the base map into the discrete test ring to kill a power of m, so a lifting problem for the discrete source also qualifies for the m-adic source.

The adic-target hypothesis is the existence of an ideal defining the topology. The linear topology hypotheses in `IsFormallySmooth` give neighbourhood bases at zero consisting of ideals.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07EB](https://stacks.math.columbia.edu/tag/07EB) | `IsFormallySmooth` |  |
| [07EC](https://stacks.math.columbia.edu/tag/07EC) | `isFormallySmooth_of_formallySmooth_and_isAdic_and_iff_discrete` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 19.3.1 | `IsFormallySmooth` | linearly topologized |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/FormallySmooth/TopologicalRings/AdicCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
