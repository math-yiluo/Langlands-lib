# Localization of quasi-coherent sections on basic opens

Module `StacksFrontier.AlgebraicGeometry.Scheme.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module `M` on a scheme `X`, an affine open `U` and `f ∈ Γ(X, U)`, the section restriction `Γ(M, U) → Γ(M, D(f))` exhibits its target as the localization at the powers of `f`. `restrictBasicOpenₗ` is the restriction as a `Γ(X, U)`-linear map, for any `Γ(X, U)`-module structure on `Γ(M, D(f))` compatible, as a scalar tower, with its `Γ(X, D(f))`-module structure. The localization statement is the private theorem `isLocalizedModule_basicOpen`.

Its proof goes through the private lemma `isLocalizedModule_basicOpen_of_hP1`, which assumes that the pullback of `M` along `IsAffineOpen.fromSpec` has invertible counit `fromTildeΓ`. It transports the affine section calculation back to the scheme by matching the functions defining the basic opens (`fromSpec_image_top_section_coherence`) and by semilinear comparisons of sections (`isLocalizedModule_powers_transport`). For a quasi-coherent `M` the pullback is quasi-coherent (`isQuasicoherent_pullback_fromSpec`), so the affine counit is invertible. The section-localization theorem is a private ingredient in the pushforward theorem of Tag 01LC. The file also keeps private helpers transporting presentations from an open subscheme back to the slice site, which this proof does not use.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 1.5.2 | `isLocalizedModule_powers_transport` | special case |
| EGA | III 1.2.2 | `isLocalizedModule_basicOpen` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/FunctorialityQuasiCoherent/Basic/BasicOpenLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 12 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
