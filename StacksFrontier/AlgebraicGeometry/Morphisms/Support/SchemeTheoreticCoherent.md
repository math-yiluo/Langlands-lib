# Coherent descent to scheme-theoretic support

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Support.SchemeTheoreticCoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a locally Noetherian scheme a quasi-coherent module F of finite type is the direct image of a coherent module on its scheme-theoretic support (`exists_coherent_module_on_schemeTheoreticSupport`). The annihilator construction already gives a finite-type quasi-coherent descent. The closed subscheme is locally Noetherian, being locally of finite type over X, so there a finite-type quasi-coherent module is coherent. In fact any quasi-coherent module on the support whose direct image is F is coherent by the same argument (`module_on_schemeTheoreticSupport_isCoherent`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01Y5](https://stacks.math.columbia.edu/tag/01Y5) | `exists_coherent_module_on_schemeTheoreticSupport` | descent to a coherent module on the scheme-theoretic support |
| [01Y5](https://stacks.math.columbia.edu/tag/01Y5) | `SheafOfModules.isClosed_supp` | closedness of the support |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Support/SchemeTheoreticCoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
