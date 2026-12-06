# An étale morphism is locally quasi-finite

Module `StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an étale morphism f : X → S, `locallyQuasiFinite_of_etale` gives the conjunction of local finite type and local quasi-finiteness. The étale condition supplies local finite type and implies unramifiedness pointwise; the unramified criterion gives local quasi-finiteness. Quasi-compactness is not assumed and no quasi-finiteness property is defined. The module docstring also announces flatness and finiteness of fibres, which the file does not contain.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03WS](https://stacks.math.columbia.edu/tag/03WS) | `locallyQuasiFinite_of_etale` |  |
| [03II](https://stacks.math.columbia.edu/tag/03II) | `locallyQuasiFinite_of_etale` | etale_locally_quasi_finite |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/Germs/EtaleQuasiFinite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.finite_preimage_singleton_of_etale_of_quasiCompact`, `AlgebraicGeometry.flat_and_generalizingMap_of_etale`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
