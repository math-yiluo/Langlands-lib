# Coherence and finite type on locally Noetherian schemes

Module `StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a locally Noetherian scheme X, `isCoherent_iff_isQuasicoherent_and_isFiniteType` identifies coherence of an 𝒪_X-module F, in the sense of `SheafOfModules.IsCoherent`, with quasi-coherence and finite type ([Stacks, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ), (1) iff (2)). `isFiniteType_kernel_free` proves that the kernel of a map from a finite free module over any open U into the restriction to U of a quasi-coherent module is of finite type: the affine case `isFiniteType_kernel_free_isAffineOpen` of the imported file `CoherentOfFiniteType.Affine` extends to arbitrary opens by the affine basis criterion. The same affine case and the basis criterion `isCoherent_of_basis` of `CoherentOfFiniteType.Basis` give `isCoherent_of_isQuasicoherent_of_isFiniteType`, and in particular `isCoherent_unit` for 𝒪_X.

`isFiniteType_kernel_of_isQuasicoherent` only needs finite type of the source and quasi-coherence of the target. Choose local finite free surjections onto the source and use their induced epimorphisms on kernels. `isFiniteType_of_mono_of_isQuasicoherent` uses the kernel of the cokernel map for a quasi-coherent submodule of a quasi-coherent finite-type module. `isCoherent_of_mono_of_isQuasicoherent` and `isCoherent_of_epi_of_isQuasicoherent` give coherence of quasi-coherent submodules and quotients of a coherent module; the quotient inherits finite type from the epimorphism.

The module docstring also announces the equivalence with finite presentation, a version for the other coherence predicate of the library and the affine case of Tag 02O5; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01Y1](https://stacks.math.columbia.edu/tag/01Y1) | `isCoherent_of_mono_of_isQuasicoherent` | quasi_coherent_submodule |
| [01Y1](https://stacks.math.columbia.edu/tag/01Y1) | `isCoherent_of_epi_of_isQuasicoherent` | quasi_coherent_quotient |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 9.6.4 | `isCoherent_of_mono_of_isQuasicoherent` | submodule, B = O_X |
| EGA | I 9.6.4 | `isCoherent_of_epi_of_isQuasicoherent` | quotient, B = O_X |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentOfFiniteType.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 8 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_higherDirectImage_of_isAffineHom`, `Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_iff_isFinitePresentation`, `Stacks.AlgebraicGeometry.CoherentOfFiniteType.stacksIsCoherent_of_isQuasicoherent_of_isFiniteType`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
