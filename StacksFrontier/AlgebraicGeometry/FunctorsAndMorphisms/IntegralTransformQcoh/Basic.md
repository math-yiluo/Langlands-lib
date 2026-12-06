# The underived integral transform and scalar action

Module `StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a commutative ring, X and Y schemes over Spec R (objects of `Over (Spec R)`) and K a module on the fibre product X ×_R Y, with projections pr₁ and pr₂. `integralTransformFormula R X Y K` is the functor from quasi-coherent 𝒪_X-modules to all 𝒪_Y-modules sending F to pr₂_*(K ⊗ pr₁^*F): pull back along the first projection, tensor with K on the left, push forward along the second. `integralTransformFormula_obj` and `integralTransformFormula_map` are its simp lemmas. The codomain is not restricted to quasi-coherent modules.

`baseRingToSections R X U` is the ring map from R to the sections of 𝒪_X over an open U, through Γ(Spec R) → Γ(X) and restriction. `baseScalar R X r` is the element of the centre of the category of 𝒪_X-modules that multiplies the sections over every open by the image of r. `baseRingToCenter` makes r ↦ `baseScalar R X r` a ring homomorphism to that centre, and `modulesLinear` is the resulting R-linear structure on 𝒪_X-modules. `baseRingToSections_apply`, `baseScalar_asHom_app_val_app_hom_apply` and `baseRingToCenter_apply` are the generated simp lemmas.

A private lemma shows that pushforward along a quasi-compact morphism preserves coproducts of any index type. Invertibility of the comparison map is tested on the affine opens U of the target, where evaluation at U and at the compact preimage f⁻¹U both preserve coproducts.

The four Mathlib results named in the tables, the source-space criteria for quasi-compactness and quasi-separatedness of a morphism and the stability of both properties under base change, are what makes the second projection X ×_R Y → Y quasi-compact and quasi-separated when X is; no declaration of this file applies them.

The integral transform on quasi-coherent modules, its comparison with the formula, and its additivity, R-linearity and preservation of direct sums, announced in the module docstring, are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FZB](https://stacks.math.columbia.edu/tag/0FZB) | `AlgebraicGeometry.quasiCompact_of_compactSpace` | quasi-compactness: source criterion |
| [0FZB](https://stacks.math.columbia.edu/tag/0FZB) | `AlgebraicGeometry.quasiCompact_isStableUnderBaseChange` | quasi-compactness: base change |
| [0FZB](https://stacks.math.columbia.edu/tag/0FZB) | `AlgebraicGeometry.QuasiSeparated.of_quasiSeparatedSpace` | quasi-separatedness: source criterion |
| [0FZB](https://stacks.math.columbia.edu/tag/0FZB) | `AlgebraicGeometry.quasiSeparated_isStableUnderBaseChange` | quasi-separatedness: base change |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIB 11.1 | `AlgebraicGeometry.quasiCompact_of_compactSpace` | special case |
| SGA | 3 VIB 12.9 | `AlgebraicGeometry.quasiCompact_of_compactSpace` | special case |
| SGA | 4 VI 1.14 | `AlgebraicGeometry.quasiCompact_of_compactSpace` | (i), special case |
| SGA | 4 VI 1.8 | `AlgebraicGeometry.quasiCompact_of_compactSpace` | (iv), special case |
| SGA | 4 VI 1.9.1 | `AlgebraicGeometry.quasiCompact_of_compactSpace` | (iv), special case |
| EGA | IV 1.2.4 | `AlgebraicGeometry.quasiCompact_of_compactSpace` | Case Z = Spec ℤ |
| SGA | 1 VIII 3.3 | `AlgebraicGeometry.quasiCompact_isStableUnderBaseChange` | quasi-compact clause |
| SGA | 4 VI 1.8 | `AlgebraicGeometry.quasiCompact_isStableUnderBaseChange` | (ii), special case |
| SGA | 4 VI 1.9.1 | `AlgebraicGeometry.quasiCompact_isStableUnderBaseChange` | (ii), special case |
| SGA | 4 VIII 5.1 | `AlgebraicGeometry.quasiCompact_isStableUnderBaseChange` | partial |
| SGA | 7 VII 1.3.8 | `AlgebraicGeometry.quasiCompact_isStableUnderBaseChange` | partial |
| EGA | I 6.3.4 | `AlgebraicGeometry.quasiCompact_isStableUnderBaseChange` | clause (iv) |
| EGA | I 6.6.4 | `AlgebraicGeometry.quasiCompact_isStableUnderBaseChange` |  |
| EGA | III 6.9.1 | `AlgebraicGeometry.quasiCompact_isStableUnderBaseChange` | partial |
| EGA | III 6.9.4 | `AlgebraicGeometry.quasiCompact_isStableUnderBaseChange` | more general |
| EGA | III 7.7.2 | `AlgebraicGeometry.quasiCompact_isStableUnderBaseChange` | quasi-compactness of f' |
| EGA | IV 1.1.2 | `AlgebraicGeometry.quasiCompact_isStableUnderBaseChange` |  |
| EGA | IV 2.3.7 | `AlgebraicGeometry.quasiCompact_isStableUnderBaseChange` | (i) |
| EGA | IV 2.6.4 | `AlgebraicGeometry.quasiCompact_isStableUnderBaseChange` | necessity in (v) |
| EGA | IV 1.2.2 | `AlgebraicGeometry.QuasiSeparated.of_quasiSeparatedSpace` | (v), special case |
| EGA | IV 1.2.3 | `AlgebraicGeometry.QuasiSeparated.of_quasiSeparatedSpace` |  |
| EGA | IV 1.2.6 | `AlgebraicGeometry.QuasiSeparated.of_quasiSeparatedSpace` | partial |
| SGA | 4 VI 1.8 | `AlgebraicGeometry.quasiSeparated_isStableUnderBaseChange` | (ii), special case |
| SGA | 4 VI 1.9.1 | `AlgebraicGeometry.quasiSeparated_isStableUnderBaseChange` | (ii), special case |
| SGA | 4 VIII 5.1 | `AlgebraicGeometry.quasiSeparated_isStableUnderBaseChange` | partial |
| SGA | 7 VII 1.3.8 | `AlgebraicGeometry.quasiSeparated_isStableUnderBaseChange` | partial |
| EGA | IV 1.2.2 | `AlgebraicGeometry.quasiSeparated_isStableUnderBaseChange` |  |
| EGA | IV 2.7.1 | `AlgebraicGeometry.quasiSeparated_isStableUnderBaseChange` | (ii) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FunctorsAndMorphisms/IntegralTransformQcoh/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 11 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 28 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
