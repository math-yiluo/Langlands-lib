# Global sections and flat affine base change

Module `StacksFrontier.AlgebraicGeometry.Descent.QuasiAffineFlatBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Y = X ×_S T be a Cartesian square of schemes with S and T affine, T ⟶ S flat, and X quasi-compact and quasi-separated. `stacks_isPushout_appTop_of_flat` proves that the square of global section rings is a pushout: Γ(Y, ⊤) = Γ(X, ⊤) ⊗_{Γ(S, ⊤)} Γ(T, ⊤). This is flat base change for π_*𝒪_X in degree zero over an affine base. The proof applies Mathlib's flat base-change comparison for sections, `isIso_pushoutSection_of_isQuasiSeparated_of_flat_right`, at the total opens and uses its pushout characterization. No affineness of X and no faithful flatness is required.

The module docstring also announces the affine hull Spec Γ(X, ⊤), a characterization of quasi-affine morphisms through it and its flat base change; none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.4.15 | `stacks_isPushout_appTop_of_flat` | q=0, F=O_X, affine base |
| SGA | 3 XV 4.7 | `stacks_isPushout_appTop_of_flat` | special case |
| SGA | 7 VII 1.3.8 | `stacks_isPushout_appTop_of_flat` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/QuasiAffineFlatBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 1 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.isPushout_appTop_of_flat` is `AlgebraicGeometry.stacks_isPushout_appTop_of_flat` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
