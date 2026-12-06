# Quasi-coherence and restriction of scalars

Module `StacksFrontier.AlgebraicGeometry.QcohLimits.RestrictScalars`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a quasi-coherent algebra sheaf over the structure sheaf of a scheme S. `isQuasicoherent_restrictScalars_iff` proves that an A-module is quasi-coherent precisely when its restriction of scalars is quasi-coherent (Tag 0H88). In the reflection direction, on an affine open choose generators for the restricted module and for the kernel of the resulting free A-module map. Restriction of scalars preserves kernels, so that kernel is quasi-coherent downstairs as a kernel of quasi-coherent modules, and a family generating after restriction already generates over A. This gives the required local A-module presentation. The other direction uses preservation of quasi-coherence under restriction of scalars.

For affine f : X → S, `affinePushforward_isQuasicoherent` shows that direct image of a quasi-coherent module is quasi-coherent as a module over f_*𝒪_X. `affine_isQuasicoherent_restrictScalars_iff` specializes the criterion to that algebra. It is the scalar-restriction assertion of Tag 01SB, not the categorical equivalence.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0H88](https://stacks.math.columbia.edu/tag/0H88) | `isQuasicoherent_restrictScalars_iff` |  |
| [01SB](https://stacks.math.columbia.edu/tag/01SB) | `affine_isQuasicoherent_restrictScalars_iff` | quasi-coherence under scalar restriction |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 9.6.1 | `isQuasicoherent_restrictScalars_iff` |  |
| EGA | II 1.4.3 | `affine_isQuasicoherent_restrictScalars_iff` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QcohLimits/RestrictScalars.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
