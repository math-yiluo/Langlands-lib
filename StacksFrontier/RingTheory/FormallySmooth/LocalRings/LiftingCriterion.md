# Local lifting criterion for adic formal smoothness

Module `StacksFrontier.RingTheory.FormallySmooth.LocalRings.LiftingCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `φ : R →+* S` be a local homomorphism of local rings.

- `FormallySmoothAdic φ`: `φ` is formally smooth (`IsFormallySmooth`) for the maximal-ideal-adic topologies on `R` and `S`, tested against algebras in a universe given as the first universe parameter.
- `LiftsLocalSquareZero φ`: for every local ring `A` with nilpotent maximal ideal, every ideal `J` with `J ^ 2 = ⊥` and `A ⧸ J` local, and all local `f : R →+* A`, `gbar : S →+* A ⧸ J` with `gbar ∘ φ = (A → A ⧸ J) ∘ f` and bijective map of residue fields, there is a local `g : S →+* A` with `g ∘ φ = f` lifting `gbar`.
- `LiftsLocalSmallExtension φ`: the same, for `J` such that `A → A ⧸ J` is a small extension (`IsSmallExtension`).

`formallySmooth_adic_iff_lifts_local_squareZero` (Tag 0DYG): `FormallySmoothAdic φ ↔ LiftsLocalSquareZero φ`, and, if `S` is Noetherian, `FormallySmoothAdic φ ↔ LiftsLocalSmallExtension φ`. The first equivalence comes from the square-zero lifting results of `StacksFrontier.RingTheory.FormallySmooth.LocalRings.SquareZeroLifting`. For the second, given `J` with `𝔪_A ^ n * J = ⊥`, the lift is built by induction on `n`: first lift to `A ⧸ 𝔪_A * J`, then apply the induction hypothesis to `𝔪_A * J`. A square-zero kernel killed by `𝔪_A` is handled by restricting to the preimage of the image of `S`, which is Artinian because `S` is Noetherian, and applying `lift_of_smallExtensions_artinian_squareZero_annihilated`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0DYG](https://stacks.math.columbia.edu/tag/0DYG) | `formallySmooth_adic_iff_lifts_local_squareZero` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 22.1.4 | `formallySmooth_adic_iff_lifts_local_squareZero` |  |
| SGA | 1 III 2.2 | `formallySmooth_adic_iff_lifts_local_squareZero` | (iv ter) |
| SGA | 1 III 2.1 | `formallySmooth_adic_iff_lifts_local_squareZero` | (i) ⇔ (iv bis) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/FormallySmooth/LocalRings/LiftingCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
