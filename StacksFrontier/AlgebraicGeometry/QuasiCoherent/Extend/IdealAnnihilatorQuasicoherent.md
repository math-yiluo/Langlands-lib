# Quasi-coherence and stalks of the annihilator subsheaf

Module `StacksFrontier.AlgebraicGeometry.QuasiCoherent.Extend.IdealAnnihilatorQuasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `i : I ⟶ 𝒪_X` be a monomorphism with `I` quasi-coherent, and `F` an `𝒪_X`-module. `mem_annihilatorSubsheaf_iff_of_isAffine` computes the annihilator subsheaf on an affine open `U`: its sections over `U` are exactly the elements of `F(U)` killed by `I(U)`. The tests on smaller opens reduce to this because the sections of `I` over a principal open are, up to a unit, restrictions of sections over `U`, and principal opens form a basis.

If `I` is also of finite type and `F` is quasi-coherent, `annihilatorSubsheaf_isQuasicoherent` chooses finitely many generators of `I(U)` on each affine `U` and describes the restriction of the annihilator to `U` as the common kernel of the corresponding multiplication endomorphisms of `F|_U`, built as a finite tower of kernels, each quasi-coherent. `mem_range_stalk_annihilatorSubsheaf_iff` identifies the image of its stalk in `F_x` with the germs annihilated by the ideal: a germ `s` lies in the image exactly when, for every section `t` over an open `U ∋ x` with germ `s` and every `r ∈ I(U)`, the germ of `i(r) • t` vanishes. Conversely, finitely many generators on an affine neighbourhood allow one common shrinking on which a representative is annihilated. Finite type is used for this shrinking and for the kernel description.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01PO](https://stacks.math.columbia.edu/tag/01PO) | `mem_annihilatorSubsheaf_iff_of_isAffine` | part (2) |
| [01PO](https://stacks.math.columbia.edu/tag/01PO) | `annihilatorSubsheaf_isQuasicoherent` | part (1) |
| [01PO](https://stacks.math.columbia.edu/tag/01PO) | `mem_range_stalk_annihilatorSubsheaf_iff` | part (3) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiCoherent/Extend/IdealAnnihilatorQuasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 22 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.smulEndomorphism_app`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
