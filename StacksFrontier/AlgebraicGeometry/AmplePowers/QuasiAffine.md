# Quasi-affineness and ampleness of a family with nowhere-vanishing generators

Module `StacksFrontier.AlgebraicGeometry.AmplePowers.QuasiAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an `𝒪_X`-module `M`, `NonvanishingBasis M` is a structure: a global section `gen` whose nonvanishing locus is all of `X` and whose multiples `r • gen`, `r ∈ Γ(X, 𝒪_X)`, exhaust `Γ(M, ⊤)`; surjectivity, not injectivity, of `r ↦ r • gen` is required. `nonvanishingLocus_smul_gen` identifies the nonvanishing locus of `r • gen` with the basic open `D(r)`, and `exists_basicOpen_eq` applies this to every global section. `NonvanishingBasis.ofIso` transports the datum along an isomorphism `M ≅ N`.

For a family `pow : ℤ → X.Modules` with a `NonvanishingBasis` in every degree, `isQuasiAffine_iff_isAmpleForPowers` proves that `X` is quasi-affine if and only if `IsAmpleForPowers X pow`. A quasi-affine scheme has the affine basic opens of global functions as a basis, and these are nonvanishing loci of sections of degree one. Conversely the affine nonvanishing loci given by ampleness are basic opens of global functions that cover the quasi-compact `X`, which is Mathlib's criterion for quasi-affineness.

This is Tag 01QE only through the added hypothesis: nothing ties `pow` to the tensor powers of `𝒪_X`, and no `NonvanishingBasis` is constructed in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.1.2 | `isQuasiAffine_iff_isAmpleForPowers` | more general |
| EGA | II 6.6.13 | `isQuasiAffine_iff_isAmpleForPowers` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmplePowers/QuasiAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
