# Delta-dimension of a Cartier divisor component

Module `StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.PrimeDivisorDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a `ChowSituation`, let X be integral and locally of finite type over the base. If an irreducible component of a closed subscheme of X has generic point of coheight one in X, its delta-dimension equals the delta-dimension of X minus one (`Stacks.Chow.deltaDimension_irreducibleComponent_of_coheight_eq_one`). Compute the component's dimension at its generic point, transport relative dimension along the closed immersion, and use the drop by one at coheight one. The equality is in extended integers.

For an effective Cartier divisor, the generic point of each component has ambient stalk of Krull dimension one, hence coheight one (`Stacks.Chow.deltaDimension_irreducibleComponent_isEffectiveCartierDivisor`, the Cartier component clause of Tag 02RK). The module docstring also announces the two equivalences of Tag 02RK between prime divisors, codimension one and delta-dimension; they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02RK](https://stacks.math.columbia.edu/tag/02RK) | `deltaDimension_irreducibleComponent_isEffectiveCartierDivisor` | cartier_component_delta_dimension |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/FlatPullback/PrimeDivisorDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Chow.codimension_one_iff_schemeDeltaDimension`, `Stacks.Chow.exists_primeDivisor_iff_codimension_one`, `Stacks.Chow.schemeDeltaDimension_subschemeι_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
