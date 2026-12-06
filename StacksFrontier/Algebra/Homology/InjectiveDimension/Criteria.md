# Ext criteria for injective amplitude and dimension

Module `StacksFrontier.Algebra.Homology.InjectiveDimension.Criteria`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Work in the derived category of modules over a commutative ring R, assumed small in the module universe. The theorem `hasInjectiveAmplitude_iff_ext_vanishing_iff_quotient_vanishing` identifies injective amplitude [a, b] for K with the vanishing of Extⁱ(N, K) for all modules N placed in degree zero and all i < a or i > b. It is equivalent to test only N = R/J for all ideals J. An injective representative gives the forward vanishing by computing maps from a single complex. Conversely the quotient tests detect the cohomological bounds, and on a bounded-below injective resolution the upper vanishing and Baer's criterion make the relevant good truncation injective in its final degree.

`hasFiniteInjectiveDimension_of_bounded` gives two sufficient conditions: K is cohomologically bounded and every Hⁱ(K) has finite injective dimension; or K has a strictly bounded representative whose terms have finite injective dimension. A uniform bound exists on the finitely many relevant degrees. The respective truncation filtrations express K through extensions and retracts of shifts of those modules, and their Ext bounds give an injective amplitude bound. No uniform bound is assumed in either input.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A5T](https://stacks.math.columbia.edu/tag/0A5T) | `hasInjectiveAmplitude_iff_ext_vanishing_iff_quotient_vanishing` |  |
| [0A5V](https://stacks.math.columbia.edu/tag/0A5V) | `hasFiniteInjectiveDimension_of_bounded` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 17.2.1 | `hasInjectiveAmplitude_iff_ext_vanishing_iff_quotient_vanishing` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/InjectiveDimension/Criteria.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 20 are kept. The 5 left out are not needed by the results for which the extract is made: `StacksDraft.InjectiveDimension.eq_zero_of_isGE_of_hasInjectiveAmplitude`, `StacksDraft.InjectiveDimension.eq_zero_of_isGE_of_hasInjectiveAmplitude_shift`, `StacksDraft.InjectiveDimension.hasInjectiveAmplitude_shift`, `StacksDraft.InjectiveDimension.isGE_of_hasInjectiveAmplitude`, `StacksDraft.InjectiveDimension.isLE_of_hasInjectiveAmplitude`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
