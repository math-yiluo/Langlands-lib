# The power-torsion layers of an injective hull

Module `StacksFrontier.RingTheory.Dualizing.ResidueFieldHull.PowerTorsionFiltration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main definitions and results

- `Dualizing.kernelTorsion f hf E`: for a surjective ring map `f : R →+* S` and an `R`-module `E`, the submodule `E[ker f]` killed by `ker f`, as an `S`-module. A map `i : K → E` from an `S`-module `K` (restricted to `R`) factors through it by `Dualizing.kernelTorsionInclusion`, a monomorphism when `i` is (`Dualizing.mono_kernelTorsionInclusion`).
- `Dualizing.isInjectiveHull_kernelTorsion_of_surjective` (Tag 08Z2): if `i` is an injective hull over `R`, the factorization is an injective hull over `S`. Injectivity of `E[ker f]` over `S` comes from that of `E`; essentiality from the criterion that every nonzero element has a nonzero multiple in the image.
- `Dualizing.maximalIdealPowTorsion R E n`: the submodule `E[𝔪^(n+1)]` of a module over a local ring; index `n` stands for the exponent `n + 1`.
- `Dualizing.maximalIdealPowTorsion_isInjectiveHull` (Tag 08Z4): if `i : K → E` is an injective hull of a module `K ≅ κ`, the induced map `Dualizing.residueFieldToMaximalIdealPowTorsion` from `K` into `E[𝔪^(n+1)]` is an injective hull over `R/𝔪^(n+1)`; this is the previous result for `R → R/𝔪^(n+1)`.
- `Dualizing.iSup_maximalIdealPowTorsion_eq_top` (Tag 08Z4): if moreover `R` is Noetherian, these submodules exhaust `E`. The `𝔪`-primary component of `E` is injective and contains the image of `K`, so by essentiality it is all of `E`.
- `Dualizing.exists_injective_to_pi_injectiveHull` (Tag 08Z3): over a local ring, an `𝔪`-power-torsion module `M` whose socle `M[𝔪]` has finite dimension `n` over `κ` embeds into `Eⁿ`, for an injective hull `E` of `κ`. The socle `≅ κⁿ` embeds into `Eⁿ`; extend by injectivity, and the kernel of the extension has zero socle, hence is zero since it is power torsion.

The remaining public declarations are the auxiliary facts that `κ` and modules isomorphic to it are killed by `𝔪^(n+1)`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08Z2](https://stacks.math.columbia.edu/tag/08Z2) | `isInjectiveHull_kernelTorsion_of_surjective` |  |
| [08Z4](https://stacks.math.columbia.edu/tag/08Z4) | `maximalIdealPowTorsion_isInjectiveHull` | the submodules E_n |
| [08Z4](https://stacks.math.columbia.edu/tag/08Z4) | `iSup_maximalIdealPowTorsion_eq_top` | the union |
| [08Z3](https://stacks.math.columbia.edu/tag/08Z3) | `exists_injective_to_pi_injectiveHull` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/ResidueFieldHull/PowerTorsionFiltration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
