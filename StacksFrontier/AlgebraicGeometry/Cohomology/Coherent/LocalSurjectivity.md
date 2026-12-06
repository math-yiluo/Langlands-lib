# From a stalk isomorphism to a neighbourhood isomorphism

Module `StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.LocalSurjectivity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on a topological space `X` and `φ : G ⟶ F` a morphism of `R`-modules, with `G` of finite type and `F` coherent. If `φ` is an isomorphism on the stalk at `x`, then `exists_isIso_over_of_stalk_isIso` gives an open neighbourhood `U` of `x` with `φ.over U` an isomorphism.

Injectivity on the stalk gives a neighbourhood on which the restriction is a monomorphism (`exists_isMono_over_of_stalk_injective`). Surjectivity on the stalk and finite type of `F` give local surjectivity near `x`, and hence an epimorphism after restriction to every smaller open; this goes through a ringed space with the same underlying space and a trivial structure sheaf. Monomorphisms also persist on smaller opens, so on the intersection of the two neighbourhoods the restriction is monic and epic, hence invertible.

The module docstring also announces an epimorphism on a neighbourhood from surjectivity on a stalk, and vanishing on a neighbourhood from vanishing of a stalk, as separate theorems; neither is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01Y3](https://stacks.math.columbia.edu/tag/01Y3) | `exists_isIso_over_of_stalk_isIso` | part (4) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 8.5.1 | `mono_over_of_le` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/LocalSurjectivity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_epi_over_of_stalk_surjective`, `AlgebraicGeometry.exists_isZero_over_of_stalk_isZero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
