# Relative and delta-dimension of schemes and closed subsets

Module `StacksFrontier.AlgebraicGeometry.Chow.Vocabulary`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`ChowSituation` bundles a locally Noetherian, universally catenary base scheme S with a dimension function `δ` on it. For any morphism `f : X ⟶ S` and dimension function δ on S, `relativeDimension δ f x` is δ(f x) + trdeg_{κ(f x)} κ(x), the transcendence degree converted to a natural number by `Cardinal.toNat`. For f locally of finite type over the base of a Chow situation, `deltaDimension` evaluates this at the generic point of an irreducible closed subset. `deltaDimension_eq_of_isGenericPoint` allows any generic point of the subset, and `deltaDimension_closure_singleton` gives the value `relativeDimension` at x for the closure of x.

`schemeDeltaDimension` is the supremum, in the extended integers `EInt`, of the delta-dimensions of the irreducible components of X (`schemeDeltaDimension_eq_iSup`); `schemeDeltaDimension_eq_genericPoint` reduces it to the generic point for irreducible X. For integral X whose delta-dimension is an integer n, `deltaDimension_closure_singleton_of_coheight_one` gives `n − 1` at the closure of a point of coheight one, assuming a dimension function on X with underlying function `relativeDimension`. Such a point is an immediate specialization of the generic point, so the dimension function drops by one. `specializes_fromSpecStalk`: the image in X of a point of the spectrum of the stalk at x specializes to x, by Mathlib's description of the image of that spectrum as the set of generizations of x.

The module docstring also announces the groups of cycles of a fixed delta-dimension and proper pushforward of cycles; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02QL](https://stacks.math.columbia.edu/tag/02QL) | `ChowSituation` |  |
| [02QP](https://stacks.math.columbia.edu/tag/02QP) | `deltaDimension` | irreducible closed subsets |
| [02QP](https://stacks.math.columbia.edu/tag/02QP) | `schemeDeltaDimension` | closed subschemes |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 2.4.2 | `specializes_fromSpecStalk` | partial |
| EGA | I 7.2.8 | `specializes_fromSpecStalk` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/Vocabulary.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 16 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
