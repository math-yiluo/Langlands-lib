# Global sections after flat affine base change

Module `StacksFrontier.AlgebraicGeometry.FlatBaseChange.Affine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Take a cartesian square `IsPullback g' f' f g` with `g : Spec B ⟶ Spec A` flat, `f : X ⟶ Spec A` quasi-compact and quasi-separated, `g' : X' ⟶ X`, `f' : X' ⟶ Spec B`, and F a quasi-coherent 𝒪_X-module. `exists_linearEquiv_sections_pushforward_pullback` gives a linear isomorphism from `Γ(Spec B, ⊤) ⊗ Γ(f_* F, ⊤)`, the tensor product over `Γ(Spec A, ⊤)`, to `Γ(f'_* g'^* F, ⊤)`. It sends `b ⊗ a` to b times the pulled-back section, read in the direct image by `pushforwardPullbackSections`.

The library's base-change isomorphism for sections is transported through `baseModule_pushforward`, which identifies the scalar action on global sections by restriction along `appLE ⊤ ⊤` with the intrinsic one of the direct image (via `appLE_top_apply`); `exists_linearEquiv_tmul_congr` carries the pure-tensor formula across equal module structures. The result is in degree zero. The isomorphism `g^* f_* F ⟶ f'_* g'^* F` and the quasi-coherence results announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FlatBaseChange/Affine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 5 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
