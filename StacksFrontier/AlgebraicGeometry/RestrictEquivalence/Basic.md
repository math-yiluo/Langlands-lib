# Quasi-coherence of the pullback construction for an affine morphism

Module `StacksFrontier.AlgebraicGeometry.RestrictEquivalence.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be an affine morphism and `G` a quasi-coherent module over `f_* 𝒪_X`. `isQuasicoherent_pullbackModules` proves that the quasi-inverse construction `G ↦ f^*G ⊗_{f^*f_*𝒪_X} 𝒪_X` (`AffineQcohEquivalence.pullbackModules f`) gives a quasi-coherent `𝒪_X`-module. This is the hypothesis `hL` of the quasi-inverse in Tag 01SB, not the equivalence itself, which the file does not prove.

`presentationOfIsoSpec`: on an affine scheme `T ≅ Spec R`, given `β : 𝒪_T ⟶ B` with `B` quasi-coherent as an `𝒪_T`-module, a `B`-module that is quasi-coherent after restriction of scalars along `β` has a global presentation; generators and relations are transferred from presentations of the restrictions of scalars of the module and of the kernel. `isQuasicoherent_restrictOver` proves, for `α : 𝒪_S ⟶ A` with `A` quasi-coherent as an `𝒪_S`-module, that the restriction to an open `V` of an `A`-module quasi-coherent after restriction of scalars is a quasi-coherent `A|_V`-module, using `restrictOverIso`, which compares restriction in the direct-image spelling with Mathlib's restriction functor.

For the main result, cover `X` by the inverse images of the affine opens of `S`, which are affine; on each piece the restricted input has a presentation by `presentationOfIsoSpec`, so the construction for the restricted morphism is quasi-coherent. The restriction comparison identifies this with the restriction of the global construction, which therefore has a presentation on each piece of the cover.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 1.4.3 | `presentationOfIsoSpec` | direction |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RestrictEquivalence/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 8 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RestrictEquivalence.restrictOver_comp_restrictScalars`, `Stacks.AlgebraicGeometry.RestrictEquivalence.restrictOver_obj_unit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
