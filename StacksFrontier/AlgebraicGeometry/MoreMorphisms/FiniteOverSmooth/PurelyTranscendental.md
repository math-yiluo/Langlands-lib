# Pure transcendence and relative algebraic closure

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.PurelyTranscendental`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The variables remain algebraically independent after passage from the polynomial ring to its field of fractions (`MvRatFunc.algebraicIndependent_algebraMap_X`). The base field is algebraically closed inside its rational function field, and therefore inside any purely transcendental extension (`IsAlgClosedIn.of_purelyTranscendental`, Tag 037I). The proof shows that a finite intermediate extension `L` of `MvRatFunc σ k` has degree 1: `MvRatFunc σ L` has the same degree over `MvRatFunc σ k` as `L` over `k`, and is isomorphic to `MvRatFunc σ k` as an algebra over it. Pure transcendence also transports along ring isomorphisms `k ≃+* k'` and `K ≃+* K'` which intertwine the algebra maps (`PurelyTranscendental.of_ringEquiv_square`, Tag 030E), by carrying a transcendence basis across the square.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/PurelyTranscendental.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
