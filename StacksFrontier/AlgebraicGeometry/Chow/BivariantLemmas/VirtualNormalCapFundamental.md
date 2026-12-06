# Local dimension from constant delta-dimension of components

Module `StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalCapFundamental`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be locally of finite type over the base of a `ChowSituation` C, with structure morphism `sX`, and suppose the relative dimension d at the generic point of every irreducible component of X is the same integer n. For every point x, `coheight_eq_toNat_sub_relativeDimension` gives coheight `(n - d(x)).toNat`, and `ringKrullDim_stalk_eq_toNat_sub_relativeDimension` gives the same value for the Krull dimension of the stalk at x.

The proof uses that d is a dimension function on X and is at most n everywhere. Its codimension formula bounds the length of every chain of strict generalizations of x by the increase of d along it, hence by n − d(x). A component through x, with generic point of value n, supplies a chain of exactly that length, by the existence of extremal chains and sobriety. The stalk statement follows from the equality of the Krull dimension of a stalk with the coheight of the point.

The module docstring also announces the regular-sequence statement of Tag 0FEA; it is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 1.1.14 | `isDimensionFunctionForCatenary_dimensionFunction` | more general |
| EGA | I 2.1.5 | `isDimensionFunctionForCatenary_dimensionFunction` |  |
| SGA | 4 IV 4.2.1 | `isDimensionFunctionForCatenary_dimensionFunction` | partial |
| SGA | 4 VIII 7.9.3 | `isDimensionFunctionForCatenary_dimensionFunction` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/BivariantLemmas/VirtualNormalCapFundamental.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Chow.isRegular_of_isCohenMacaulayLocalRing_stalk`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
