# Comparing the two constructions of the associated sheaf

Module `StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherentSheaves.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On Spec R the functor sending an R-module M to its associated sheaf agrees naturally with sheafification of the presheaf U ↦ O(U) ⊗_R M. The comparison `AlgebraicGeometry.tildeAssociatedSheafNatIso` follows from uniqueness of left adjoints to global sections with scalars restricted to R. It is bundled with its normalization: the global section coming from m maps to the section represented by 1 ⊗ m, read off the unit of the tensor-sheafification adjunction. The quasi-coherence of M̃ and the mapping property `AlgebraicGeometry.tilde.adjunction` that the module docstring mentions are Mathlib's, not declarations of this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01I7](https://stacks.math.columbia.edu/tag/01I7) | `tildeAssociatedSheafNatIso` | canonical functorial comparison |
| [01I7](https://stacks.math.columbia.edu/tag/01I7) | `AlgebraicGeometry.instIsQuasicoherentOpensCarrierCarrierCommRingCatSpecTilde` | quasi-coherence |
| [01I7](https://stacks.math.columbia.edu/tag/01I7) | `AlgebraicGeometry.tilde.adjunction` | mapping property |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 1.8.6 | `tildeAssociatedSheafNatIso` | u = id on Spec R |
| SGA | 6 0 2.5 | `AlgebraicGeometry.instIsQuasicoherentOpensCarrierCarrierCommRingCatSpecTilde` | partial |
| EGA | I 1.4.1 | `AlgebraicGeometry.instIsQuasicoherentOpensCarrierCarrierCommRingCatSpecTilde` | a ⇒ c for V = Spec A |
| EGA | I 4.1.1 | `AlgebraicGeometry.instIsQuasicoherentOpensCarrierCarrierCommRingCatSpecTilde` | affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherentSheaves/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
