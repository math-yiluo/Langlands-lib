# Injective amplitude and injective dimension

Module `StacksFrontier.Algebra.Homology.InjectiveDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a chosen derived category D(C) of an abelian category C, `HasInjectiveAmplitude K a b` means that K is isomorphic in D(C) to the image of a cochain complex of injectives whose terms vanish outside the integer interval [a, b]. `HasFiniteInjectiveDimension K` asks that such an integer interval exist. These definitions require strict support of an injective representative, not merely cohomological vanishing of K; no enough-injectives hypothesis occurs in them.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A5S](https://stacks.math.columbia.edu/tag/0A5S) | `HasInjectiveAmplitude` | injective amplitude |
| [0A5S](https://stacks.math.columbia.edu/tag/0A5S) | `HasFiniteInjectiveDimension` | finite injective dimension |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 5.7 | `HasInjectiveAmplitude` | (i) definition |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/InjectiveDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
