# A ringed topos presented on a site

Module `StacksFrontier.CategoryTheory.Sites.Modules.RingedTopos`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The structure `AlgebraicGeometry.RingedTopos` records an underlying category `C` with morphisms in `v₁`, its Grothendieck topology `J` and a sheaf of commutative rings `O : Sheaf J CommRingCat.{w₁}`. The universe levels for objects, arrows and rings are independent. This is a ringed topos presented by a site.

The module docstring also announces the underlying topos of sheaves of sets and the functor forgetting the ring operations; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01D3](https://stacks.math.columbia.edu/tag/01D3) | `RingedTopos` | part (1): ringed topoi |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 Vbis 1.3.1 | `RingedTopos` | absolute case (D = pt) |
| SGA | 4 IV 11.1.1 | `RingedTopos` | ringed topos |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/RingedTopos.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedTopos.Topos`, `AlgebraicGeometry.RingedTopos.forgetRing`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
