# Vanishing of Tor₁ on modules annihilated by an ideal

Module `StacksFrontier.RingTheory.Flat.TorCriterion.Tor1Vanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file gives a change-of-rings argument for Tor₁ over a commutative ring R. It extends one vanishing hypothesis at R/I to all modules annihilated by I when M/IM is flat over R/I.

- `Tor1Vanishes R N M` means that the degree-one Tor object of (N, M) in `ModuleCat` is a zero object.
- `tor1_vanishes_of_smul_eq_bot` proves `Tor1Vanishes R N M` if I annihilates N, M/IM is flat over R/I, and `Tor1Vanishes R (R ⧸ I) M` holds.
- `tor1_vanishes_of_submodule` deduces vanishing on N from vanishing on both a submodule P and N/P. `tor1_vanishes_of_shortExact_rTensor_injective` deduces vanishing on N in a short exact sequence 0 → K → F → N → 0 if Tor₁ vanishes on (F, M) and the first map stays injective after tensoring with M.
- `quotTensorRIEquiv` identifies the scalar extension of M to R/I with M/IM by an R/I-linear isomorphism.

The main proof presents N as a quotient of a free R/I-module. Tor₁ vanishes on this free module by transfer to direct sums, and flatness of M/IM gives the required tensor injectivity of the kernel inclusion. The long exact sequence for a projective resolution of M supplies the connecting-map argument. The helper lemmas identify degree-zero homology with the ordinary tensor product and compare tensor injectivity over R and R/I.

The conclusion of `exists_free_presentation_of_smul_eq_bot` records the short exact sequence, vanishing on the middle term, and tensor injectivity of the first map. The proof supplies a middle term free over R/I.

The Tor convention resolves the second variable and uses one universe for R, M and N. The main theorem treats annihilation by I, the first step of the result for powers of I.

## References

Stacks Project, Tag 051C.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 6.1.1 | `mapShortCx_shortExact` | partial |
| EGA | III 6.1.1 | `mapShortCx_shortExact` | special case |
| SGA | 3 VIIB 0.3.7 | `mapShortCx_shortExact` | special case |
| SGA | 3 VIIB 0.3.8 | `mapShortCx_shortExact` | Forward implication |
| SGA | 7 VII 3.7.6 | `mapShortCx_shortExact` | partial |
| EGA | III 1.1.3 | `quotTensorRIEquiv` | (f) |
| SGA | 3 VIB 11.7 | `rTensor_subtype_restrictScalars_injective` | special case |
| SGA | 1 IV 5.2 | `tor1_vanishes_of_smul_eq_bot` | B = A/I: (ii) ⇒ (i) |
| SGA | 1 IV 5.3 | `tor1_vanishes_of_smul_eq_bot` | special case |
| SGA | 3 VIB 12.7 | `tor1_vanishes_of_smul_eq_bot` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/TorCriterion/Tor1Vanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 10 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
