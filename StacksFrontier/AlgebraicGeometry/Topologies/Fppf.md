# A size-bounded big fppf site and its slice

Module `StacksFrontier.AlgebraicGeometry.Topologies.Fppf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`BigFppfSite` packages a cardinal cutoff, prescribed small sets of schemes and supported coverings, an index bound, and a limit ordinal. The cutoff is an uncountable strong prelimit with uncountable cofinality. `Schemes` is the full subcategory of schemes of size strictly below the cutoff; `Contains` tests that strict inequality. `IsFppfCovering` tests the underlying family in the fppf precoverage of schemes, while `BigFppfSite.IsCovering` also imposes the index bound. The selected families' presieves form `BigFppfSite.precoverage`, which generates its topology. The site axioms and existence of combinatorially equivalent bounded representatives are fields of the chosen structure, not consequences proved here.

For a contained scheme S, `BigFppfOver` is the slice at the object S, with the sliced topology `BigFppfOver.topology`. Its functor to schemes `BigFppfOver.toScheme` forgets the arrow to S and then includes the size-bounded objects. The module docstring also announces standard fppf coverings, the big affine fppf site and results on the site axioms and residue fields, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [021R](https://stacks.math.columbia.edu/tag/021R) | `BigFppfSite` |  |
| [021S](https://stacks.math.columbia.edu/tag/021S) | `BigFppfOver` | part (1), category |
| [021R](https://stacks.math.columbia.edu/tag/021R) | `AlgebraicGeometry.SchemeBelow` |  |
| [021R](https://stacks.math.columbia.edu/tag/021R) | `AlgebraicGeometry.schemeBelowInclusion` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 0.10 | `BigFppfOver` | big fppf site |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/Fppf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 60 declarations of the source file 32 are kept. The 28 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
