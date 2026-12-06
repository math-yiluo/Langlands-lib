# Exact filtered colimits of quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.Properties.GabberResult.Grothendieck`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

By `quasicoherent_hasFilteredColimitsOfSize`, the full subcategory of quasi-coherent modules on a scheme `X : Scheme.{u}` has filtered colimits indexed by categories in universe `u`, computed in all `𝒪_X`-modules. For a filtered shape with colimits in the ambient and full subcategory categories, `quasicoherent_hasExactFilteredColimitsOfShape` proves exactness. The inclusion preserves the finite limits and filtered colimits involved: quasi-coherent modules are closed under kernels, finite products, and the relevant colimits. Exactness transfers from the ambient category.

`quasicoherentModules_isGrothendieckAbelian_of_hasSeparator` concludes that this is a Grothendieck abelian category provided it has a separator (a generator object). The file does not construct such an object.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 II 3.1 | `quasicoherent_hasExactFilteredColimitsOfShape` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/GabberResult/Grothendieck.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
