# Cokernels of quasi-coherent modules on affine schemes

Module `StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.Affine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The instance `AlgebraicGeometry.Scheme.Modules.stacks_isQuasicoherent_cokernel` says that the cokernel of a morphism f : M ⟶ N between quasi-coherent modules on an affine scheme X is quasi-coherent. Over Spec R, express both modules and the morphism by their global sections and associated sheaves. The associated-sheaf functor is a left adjoint, so it preserves the module cokernel. For a general affine scheme the conclusion is transported, by pullback, along its isomorphism with the spectrum of its global sections; pullback preserves cokernels and, along an isomorphism, quasi-coherence.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01IC](https://stacks.math.columbia.edu/tag/01IC) | `stacks_isQuasicoherent_cokernel` | cokernel |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 4.1.1 | `stacks_isQuasicoherent_cokernel` | affine, cokernel |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/Affine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_cokernel` is `AlgebraicGeometry.Scheme.Modules.stacks_isQuasicoherent_cokernel` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
