# The Segre morphism from tensor products of coordinate sections

Module `StacksFrontier.AlgebraicGeometry.Segre.Morphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file builds the Segre morphism `ℙⁿ_ℤ ×_{Spec ℤ} ℙᵐ_ℤ ⟶ ℙ^{nm+n+m}_ℤ` as the morphism to projective space (Tag 01NE) attached to an invertible module and global sections whose nonvanishing loci cover.

- `coordinateGrading n` is the total-degree grading of `ℤ[X₀, …, Xₙ]` (over `ULift ℤ`); its degree-one part generates it over degree zero (`adjoin_coordinateGrading_one_eq_top`), so `𝒪(1)` on `ℙⁿ_ℤ` is invertible (instance `isInvertible_projectiveSpaceAtUniverseTwistingSheaf_one`).
- `coordinateSection n i` is the global section of `𝒪(1)` given by `Xᵢ`. Its nonvanishing locus contains `D₊(Xᵢ)`, and the `D₊(Xᵢ)` cover (Tag 01NG), so these loci cover `ℙⁿ_ℤ` (`iSup_nonvanishingOpen_coordinateSection_eq_top`).
- `segreProduct n m` is the fibre product over the terminal scheme, with projections `segreFst`, `segreSnd`; `segreModule n m` is `pr₁^* 𝒪(1) ⊗ pr₂^* 𝒪(1)`, invertible as a tensor of pullbacks of invertible modules (`isInvertible_segreModule`).
- `segreSection n m i j` is `XᵢYⱼ`, the tensor of the pulled-back coordinate sections. Its nonvanishing locus is `pr₁⁻¹(ℙⁿ)_{Xᵢ} ⊓ pr₂⁻¹(ℙᵐ)_{Yⱼ}` (`nonvanishingOpen_segreSection`: the locus of a tensor is the intersection, and that of a pullback is the preimage, Tag 0H78), so these loci cover (`iSup_nonvanishingOpen_segreSection_eq_top`).
- `segreSections n m k` reindexes the sections by `Fin (nm+n+m+1)` through `Stacks.ProductFamilyTwist.segreIndexEquiv`, and they still cover (`iSup_nonvanishingChart_segreSections_eq_top`); `segreMorphism n m` is `morphismAtUniverse` of these data.
- `hasSegreMonoZSharp_of_mono`: if every `segreMorphism n m` is a monomorphism, then `HasSegreMonoZSharp` holds.

Nothing here proves that `segreMorphism` is a monomorphism or a closed immersion. The module docstring also announces the preimages of the target's standard opens under `segreMorphism` and a non-sharp variant of the last result; neither is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.3.1 | `segreModule` | partial |
| EGA | II 4.3.1 | `segreMorphism` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Segre/Morphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 19 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Segre.hasSegreMonoZ_of_mono`, `AlgebraicGeometry.Segre.segreMorphism_preimage_standardOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
