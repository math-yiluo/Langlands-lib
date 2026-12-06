# Base change of Proj

Module `StacksFrontier.AlgebraicGeometry.Blowup.ProjBaseChangeGlobal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `𝒜 : ℕ → Submodule R A` grade the commutative `R`-algebra `A` and let `S` be a commutative `R`-algebra, all in one universe. `isPullback_map_Spec` shows that `Proj (S ⊗[R] A)` is the fibre product of `Proj A` and `Spec S` over `Spec R`, for the base-change morphism `map` and the structure morphisms through the degree-zero parts. No flatness of `S` is needed.

For a graded ring map `f : 𝒜 →+*ᵍ ℬ` with `ℬ₊ ≤ 𝒜₊.map f` and `s` homogeneous of positive degree, `Proj.stacks_isPullback_awayι_map` shows that the chart `Spec (Away ℬ (f s))` is the fibre product of the chart `Spec (Away 𝒜 s)` with `Proj ℬ` over `Proj 𝒜`; `isPullback_awayι_map` is its base-change case. Transporting the cartesian chart square over the degree-zero parts of `Blowup.ProjChartSquare` along it (`isPullback_pullbackSnd_awayι`) and checking on the affine open cover of `Proj A` gives `isPullback_map_toSpecZero`, the square over `Spec (𝒜 0)`. Pasting it with the degree-zero square over `Spec R` gives `isPullback_map_Spec`.

By `isIso_map`, a graded ring map with a two-sided graded inverse induces an isomorphism of projective spectra. `isPullback_map_of_baseChange` (Tag 01N2 part (2)) transports the square to a graded map `f : 𝒜 →+*ᵍ ℬ` equal to `includeRight` followed by a graded isomorphism `e` from `S ⊗[R] 𝒜` to `ℬ`, given with its inverse and the irrelevant-ideal hypotheses; the structure morphism of `Proj ℬ` is written through `e`. The proof writes `Proj.map f` as `Proj.map e` followed by `map` (`map_eq_comp_of_baseChange`) and uses that `Proj.map e` is an isomorphism. When `Spec S ⟶ Spec R` is an open immersion, `isOpenImmersion_map_of_baseChange` makes `Proj ℬ ⟶ Proj 𝒜` an open immersion. `opensRange_eq_preimage_of_isPullback`: in a cartesian square whose bottom edge is an open immersion, the image of the left edge is the preimage of the image of the bottom edge. `projZeroRingHom'_comp_algebraMap` identifies `R → 𝒜 0` with the degree-zero projection of `R → A`.

The module docstring also lists the square with the structure morphism of `Proj A` written through the degree-zero projection, the open-immersion and image statements for `S ⊗[R] A` itself and the image statement for `ℬ`; they are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.8.10 | `isPullback_map_Spec` | fibre product square |
| EGA | II 2.8.9 | `isPullback_map_Spec` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ProjBaseChangeGlobal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 12 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.ProjBaseChange.isOpenImmersion_map`, `Stacks.ProjBaseChange.isPullback_map_Spec_projZeroRingHom`, `Stacks.ProjBaseChange.opensRange_map`, `Stacks.ProjBaseChange.opensRange_map_of_baseChange`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Proj.isPullback_awayι_map` is `AlgebraicGeometry.Proj.stacks_isPullback_awayι_map` here.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
